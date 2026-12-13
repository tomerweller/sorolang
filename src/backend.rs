use crate::{Result, syntax::*};
use soroban_env_common::{meta, xdr::*};
use std::collections::BTreeMap;
use wasm_encoder::{Instruction as I, ValType::I64, *};

mod builtins;
mod calls;
mod constant;
mod data;
mod fixed;
mod spec;
pub use constant::constant_contract;
use spec::ty;

enum Op {
    Wasm(I<'static>),
    LocalCall(u32),
    Host(&'static str),
    Convert(Conversion),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Conversion {
    Widen,
    Narrow,
    WidenUnsigned,
    NarrowUnsigned,
    ToUnsigned,
    Arithmetic(char),
    Signed(char),
    Product,
    Record(usize),
    Key(u32),
}

struct Lower<'a> {
    contract: &'a Contract,
    func: &'a Func,
    locals: BTreeMap<String, (u32, String)>,
    slots: u32,
    ops: Vec<Op>,
    literals: &'a mut Vec<u8>,
    records: &'a BTreeMap<String, usize>,
    arithmetic: &'a BTreeMap<String, usize>,
    // A record projection is immutable. Cache the already validated value
    // only where its first evaluation dominates subsequent reads.
    fields: BTreeMap<(u32, String), (u32, usize)>,
    depth: usize,
}

fn expect(actual: &str, want: &str, at: usize) -> Result<()> {
    if actual != want {
        Err((at, format!("expected {want}, found {actual}")))
    } else {
        Ok(())
    }
}

impl Lower<'_> {
    fn host(&mut self, n: &'static str) {
        self.ops.push(Op::Host(n))
    }
    fn effect(&self, at: usize) -> Result<()> {
        if self.func.view {
            Err((at, "effect forbidden in view".into()))
        } else {
            Ok(())
        }
    }
    fn symbol(&mut self, s: &str, at: usize) -> Result<()> {
        if let Ok(sym) = soroban_env_common::Symbol::try_from_small_str(s) {
            let v: soroban_env_common::Val = sym.into();
            self.push(I::I64Const(v.get_payload() as i64));
        } else {
            if s.len() > 32 || !s.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric()) {
                return Err((at, "invalid symbol".into()));
            }
            self.literal(s, "symbol_new_from_linear_memory");
        }
        Ok(())
    }
    fn key(&mut self, name: &str, args: &[Expr], at: usize) -> Result<()> {
        let st = self
            .contract
            .storage
            .get(name)
            .ok_or((at, format!("unknown storage `{name}`")))?;
        if args.len() != st.indices.len() {
            return Err((at, "storage key arity mismatch".into()));
        }
        let arity = args.len() + 1;
        // Each site saves one two-byte push call per element. Amortize
        // the helper, import and scratch space across frequent key shapes.
        let bulk = (2..=32).contains(&arity)
            && self
                .arithmetic
                .get(&format!("key:{arity}"))
                .is_some_and(|&uses| uses >= 12 && uses * arity >= 32);
        let push_each = !bulk && (st.key.starts_with('#') || !args.is_empty());
        if push_each {
            self.host("vec_new")
        }
        self.symbol(st.key.trim_start_matches('#'), at)?;
        if push_each {
            self.host("vec_push_back");
        }
        for (arg, t) in args.iter().zip(&st.indices) {
            self.typed(arg, t)?;
            if push_each {
                self.host("vec_push_back");
            }
        }
        if bulk {
            self.ops.push(Op::Convert(Conversion::Key(arity as u32)));
        }
        Ok(())
    }
    fn push(&mut self, i: I<'static>) {
        match i {
            I::If(_) | I::Loop(_) | I::Block(_) => self.depth += 1,
            I::Else | I::End => {
                self.fields.retain(|_, (_, depth)| *depth < self.depth);
                if matches!(i, I::End) {
                    self.depth = self.depth.saturating_sub(1);
                }
            }
            _ => {}
        }
        self.ops.push(Op::Wasm(i))
    }
    fn seq<const N: usize>(&mut self, is: [I<'static>; N]) {
        for i in is {
            self.push(i)
        }
    }
    fn slot(&mut self) -> u32 {
        self.slots += 1;
        self.slots - 1
    }
    fn trap_if(&mut self) {
        self.seq([I::If(BlockType::Empty), I::Unreachable, I::End])
    }
    fn validate(&mut self, t: &str) {
        match t {
            _ if t.starts_with("Option<") => {
                let tmp = self.slot();
                self.seq([
                    I::LocalTee(tmp),
                    I::I64Const(2),
                    I::I64Ne,
                    I::If(BlockType::Empty),
                    I::LocalGet(tmp),
                ]);
                self.validate(&t[7..t.len() - 1]);
                self.push(I::End);
                return;
            }
            name if crate::ir::map_types(name).is_some() => self.tags(76, 76),
            "Bytes" => self.tags(72, 72),
            "Val" => {
                self.push(I::Drop);
                return;
            }
            "i32" => self.seq([I::I32WrapI64, I::I32Const(5), I::I32Ne]),
            "u64" => self.tags(6, 64),
            "Unit" => self.seq([I::I64Const(2), I::I64Ne]),
            "Pair" | "AddressAmount" => self.tags(75, 75),
            _ if t.starts_with("Tuple<") => self.tags(75, 75),
            _ if crate::ir::element(t).is_some() => self.tags(75, 75),
            _ if crate::ir::byte_length(t).is_some() => {
                self.host("bytes_len");
                self.seq([
                    I::I64Const(((crate::ir::byte_length(t).unwrap() as i64) << 32) | 4),
                    I::I64Ne,
                ])
            }
            "u32" => self.seq([I::I32WrapI64, I::I32Const(4), I::I32Ne]),
            "bool" => self.seq([I::I64Const(1), I::I64GtU]),
            "i128" => self.tags(11, 69),
            "u256" => self.tags(12, 70),
            "i256" => self.tags(13, 71),
            "i64" => self.tags(7, 65),
            "u128" => self.tags(10, 68),
            _ if self.contract.schemas.contains_key(t) => match &self.contract.schemas[t] {
                Schema::Numeric(cases) => {
                    let slot = self.slot();
                    self.push(I::LocalSet(slot));
                    for (i, (_, value)) in cases.iter().enumerate() {
                        self.seq([
                            I::LocalGet(slot),
                            I::I64Const(((*value as i64) << 32) | 4),
                            I::I64Ne,
                        ]);
                        if i > 0 {
                            self.push(I::I32And);
                        }
                    }
                }
                _ => self.tags(75, 75),
            },
            "MuxedAddress" => self.tags(77, 78),
            "OptionalId" => {
                let v = self.slot();
                self.seq([I::LocalTee(v), I::I64Const(2), I::I64Ne, I::LocalGet(v)]);
                self.tags(6, 64);
                self.push(I::I32And);
            }
            "void" => self.seq([I::I64Const(2), I::I64Ne]),
            "Address" => self.seq([I::I64Const(255), I::I64And, I::I64Const(77), I::I64Ne]),
            "Symbol" => self.tags(14, 74),
            "String" => self.tags(73, 73),
            _ if self.contract.enums.contains_key(t) => self.tags(75, 75),
            _ if self.contract.records.contains_key(t) => self.tags(76, 76),
            _ => unreachable!(),
        }
        self.trap_if()
    }
    fn typed(&mut self, e: &Expr, want: &str) -> Result<()> {
        let got = self.expr(e)?;
        expect(&got, want, e.at)
    }
    fn expr(&mut self, e: &Expr) -> Result<String> {
        let info = e.info.as_ref().expect("typed expression");
        let t = self.emit_expr(e)?;
        expect(&t, &info.ty, e.at)?;
        Ok(t)
    }
    fn emit_expr(&mut self, e: &Expr) -> Result<String> {
        use crate::ir::Kind;
        let info = e.info.as_ref().unwrap();
        match info.kind {
            Kind::Builtin | Kind::Fold => {
                self.builtin(e)?;
                return Ok(info.ty.clone());
            }
            Kind::Call | Kind::TryCall => return self.external(e),
            Kind::Checked if info.ty == "u128" => {
                for arg in &e.args {
                    self.typed(arg, "u128")?;
                    self.ops.push(Op::Convert(Conversion::WidenUnsigned));
                }
                self.host(match e.op.as_str() {
                    "+" => "u256_add",
                    "-" => "u256_sub",
                    "*" => "u256_mul",
                    "/" => "u256_div",
                    _ => unreachable!(),
                });
                self.ops.push(Op::Convert(Conversion::NarrowUnsigned));
                return Ok(info.ty.clone());
            }
            Kind::Checked if info.ty == "i128" => {
                self.wide(e)?;
                return Ok(info.ty.clone());
            }
            Kind::Checked if info.ty == "i32" => {
                // Sign-extend before arithmetic so MIN / -1 is checked just
                // like other results outside the representable i32 range.
                for arg in &e.args {
                    self.typed(arg, "i32")?;
                    self.seq([I::I64Const(32), I::I64ShrS]);
                }
                let result = self.slot();
                self.seq([
                    match e.op.as_str() {
                        "+" => I::I64Add,
                        "-" => I::I64Sub,
                        "*" => I::I64Mul,
                        "/" => I::I64DivS,
                        _ => unreachable!(),
                    },
                    I::LocalTee(result),
                    I::I32WrapI64,
                    I::I64ExtendI32S,
                    I::LocalGet(result),
                    I::I64Ne,
                ]);
                self.trap_if();
                self.seq([
                    I::LocalGet(result),
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(5),
                    I::I64Or,
                ]);
                return Ok(info.ty.clone());
            }
            Kind::Value
                if matches!(info.ty.as_str(), "i128" | "u128")
                    && e.op.ends_with(&info.ty)
                    && e.op.as_bytes()[0].is_ascii_digit() =>
            {
                let n = e.op[..e.op.len() - 4]
                    .replace('_', "")
                    .parse::<u128>()
                    .unwrap();
                let unsigned = info.ty == "u128";
                if n < (1 << if unsigned { 56 } else { 55 }) {
                    self.push(I::I64Const(
                        ((n as i64) << 8) | if unsigned { 10 } else { 11 },
                    ))
                } else {
                    self.seq([I::I64Const((n >> 64) as i64), I::I64Const(n as i64)]);
                    self.host(if unsigned {
                        "obj_from_u128_pieces"
                    } else {
                        "obj_from_i128_pieces"
                    })
                }
                return Ok(info.ty.clone());
            }
            _ => {}
        }
        if e.op == "self" {
            self.host("get_current_contract_address");
            return Ok("Address".into());
        }
        if e.op == "@tuple"
            || (matches!(info.kind, Kind::Construct)
                && matches!(self.contract.schemas.get(&info.ty), Some(Schema::Tuple(_))))
        {
            self.host("vec_new");
            for arg in &e.args {
                self.expr(arg)?;
                self.host("vec_push_back")
            }
            return Ok(info.ty.clone());
        }
        if matches!(e.op.as_str(), "@address" | "@muxed_id") {
            self.expr(&e.args[0])?;
            let v = self.slot();
            self.seq([
                I::LocalTee(v),
                I::I64Const(255),
                I::I64And,
                I::I64Const(78),
                I::I64Eq,
                I::If(BlockType::Result(I64)),
                I::LocalGet(v),
            ]);
            if e.op == "@address" {
                self.host("get_address_from_muxed_address");
                self.seq([I::Else, I::LocalGet(v)]);
            } else {
                self.host("get_id_from_muxed_address");
                self.seq([I::Else, I::I64Const(2)]);
            }
            self.push(I::End);
            return Ok(info.ty.clone());
        }
        if e.op == "ledger_sequence" {
            self.host("get_ledger_sequence");
            return Ok("u32".into());
        }
        if e.op == "max_live_until_ledger" {
            self.host("get_max_live_until_ledger");
            return Ok("u32".into());
        }
        let op = e.op.as_str();
        let a = &e.args;
        if let Some(t) = self.data_expr(e)? {
            return Ok(t);
        }
        if op == "??" || op.starts_with("require:") {
            let target = &a[0];
            let name = target.op.trim_start_matches('#');
            self.key(name, &target.args, target.at)?;
            let st = &self.contract.storage[name];
            let key = self.slot();
            self.seq([I::LocalTee(key), I::I64Const(st.class)]);
            self.host("has_contract_data");
            self.seq([
                I::I32WrapI64,
                I::If(BlockType::Result(I64)),
                I::LocalGet(key),
                I::I64Const(st.class),
            ]);
            self.host("get_contract_data");
            let value = self.slot();
            self.push(I::LocalTee(value));
            self.validate(&st.ty);
            self.seq([I::LocalGet(value), I::Else]);
            if op == "??" {
                self.typed(&a[1], &st.ty)?;
            } else {
                self.fail(&op[8..], e.at)?;
            }
            self.push(I::End);
            return Ok(st.ty.clone());
        }
        if op.starts_with('#') || self.contract.storage.contains_key(op) {
            return Err((e.at, "storage read needs a fallback (`??`)".into()));
        }
        if let Some(name) = op.strip_prefix('@') {
            if name == "__constructor" {
                return Err((e.at, "cannot call constructor".into()));
            }
            let (idx, f) = self
                .contract
                .functions
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == name)
                .ok_or((e.at, format!("unknown function `{name}`")))?;
            if self.func.view && !f.view {
                return Err((e.at, "view cannot call a non-view function".into()));
            }
            if a.len() != f.params.len() {
                return Err((e.at, "wrong argument count".into()));
            }
            for (arg, (_, t)) in a.iter().zip(&f.params) {
                self.typed(arg, t)?;
            }
            self.ops.push(Op::LocalCall(idx as u32));
            return Ok(f.output.clone());
        }
        if a.is_empty() {
            if op == "true" || op == "false" {
                self.push(I::I64Const((op == "true") as i64));
                return Ok("bool".into());
            }
            if op.as_bytes()[0].is_ascii_digit() {
                let v = op
                    .replace('_', "")
                    .parse::<u32>()
                    .map_err(|_| (e.at, "invalid u32 literal".into()))?;
                self.push(I::I64Const(((v as i64) << 32) | 4));
                return Ok("u32".into());
            }
            let (i, t) = self
                .locals
                .get(op)
                .cloned()
                .ok_or((e.at, format!("unknown value `{op}`")))?;
            self.push(I::LocalGet(i));
            return Ok(t);
        }
        if self.arithmetic.get(op).is_some_and(|count| *count > 1) {
            for arg in a {
                self.typed(arg, "u32")?;
            }
            self.ops.push(Op::Convert(Conversion::Arithmetic(
                op.chars().next().unwrap(),
            )));
        } else {
            for arg in a {
                self.typed(arg, "u32")?;
                self.seq([I::I64Const(32), I::I64ShrU]);
            }
            self.finish_arithmetic(op)?;
        }
        Ok("u32".into())
    }
    // Both operands are widened before arithmetic. Even MAX * MAX fits in u64.
    fn finish_arithmetic(&mut self, op: &str) -> Result<()> {
        self.push(match op {
            "+" => I::I64Add,
            "-" => I::I64Sub,
            "*" => I::I64Mul,
            "/" => I::I64DivU,
            _ => return Err((self.func.at, format!("unsupported operator `{op}`"))),
        });
        let tmp = self.slot();
        self.seq([I::LocalTee(tmp), I::I64Const(u32::MAX as i64), I::I64GtU]);
        self.trap_if();
        self.seq([
            I::LocalGet(tmp),
            I::I64Const(32),
            I::I64Shl,
            I::I64Const(4),
            I::I64Or,
        ]);
        Ok(())
    }
    fn lower(mut self) -> Result<(u32, Vec<Op>)> {
        let f = self.func;
        self.slots = f.params.len() as u32;
        for (idx, (n, t)) in f.params.iter().enumerate() {
            let i = idx as u32;
            self.locals.insert(n.clone(), (i, t.clone()));
            if f.public {
                self.push(I::LocalGet(i));
                self.validate(t);
            }
        }
        let mut done = false;
        let mut scopes = Vec::new();
        for s in &f.body {
            if done {
                return Err((s.at, "unreachable statement".into()));
            }
            match s.op.as_str() {
                "$if" => {
                    self.expr(&s.args[0])?;
                    self.seq([I::I32WrapI64, I::If(BlockType::Empty)]);
                    scopes.push(self.locals.clone());
                }
                "$else" => {
                    self.locals = scopes.last().unwrap().clone();
                    self.push(I::Else);
                }
                "$end" => {
                    self.locals = scopes.pop().unwrap();
                    self.push(I::End);
                }
                "do" => self.typed(&s.args[0], "void").map(|_| self.push(I::Drop))?,
                "check" | "extend" | "delete" | "emit" => self.data_stmt(s)?,
                "auth" => {
                    self.effect(s.at)?;
                    self.typed(&s.args[0], "Address")?;
                    if s.name == "scoped" {
                        self.host("vec_new");
                        for a in &s.args[1..] {
                            if !self.func.params.iter().any(|(n, _)| n == &a.op)
                                && !a.op.as_bytes()[0].is_ascii_digit()
                            {
                                return Err((
                                    a.at,
                                    "authorization scope requires inputs or literal numbers".into(),
                                ));
                            }
                            self.expr(a)?;
                            self.host("vec_push_back");
                        }
                        self.host("require_auth_for_args");
                    } else {
                        self.host("require_auth")
                    }
                    self.push(I::Drop);
                }
                "write" => {
                    self.effect(s.at)?;
                    let (value, args) = s.args.split_last().unwrap();
                    self.key(&s.name, args, s.at)?;
                    let st = &self.contract.storage[&s.name];
                    self.typed(value, &st.ty)?;
                    self.push(I::I64Const(st.class));
                    self.host("put_contract_data");
                    self.push(I::Drop);
                }
                "let" => {
                    let t = self.expr(&s.args[0])?;
                    let i = self.slot();
                    if self.locals.insert(s.name.clone(), (i, t)).is_some() {
                        return Err((s.at, "duplicate binding".into()));
                    }
                    self.push(I::LocalSet(i));
                }
                "return" => {
                    self.typed(&s.args[0], &f.output)?;
                    done = true;
                }
                _ => unreachable!(),
            }
        }
        if !done {
            if f.output != "void" {
                return Err((f.at, "missing return".into()));
            }
            self.push(I::I64Const(2));
        }
        self.push(I::End);
        Ok((self.slots - f.params.len() as u32, self.ops))
    }
}

pub fn emit(ir: &crate::ir::Typed, protocol: u32) -> Result<Vec<u8>> {
    let c = &ir.contract;
    fn count_ops(e: &Expr, counts: &mut BTreeMap<String, usize>) {
        if e.info
            .as_ref()
            .is_some_and(|i| i.kind == crate::ir::Kind::Read)
        {
            *counts
                .entry(format!("key:{}", e.args.len() + 1))
                .or_default() += 1;
        }
        if e.info
            .as_ref()
            .is_some_and(|i| matches!(i.kind, crate::ir::Kind::Checked) && i.ty == "u32")
        {
            *counts.entry(e.op.clone()).or_default() += 1;
        }
        if e.info.as_ref().is_some_and(|i| i.ty == "i128") {
            let key = match e.op.as_str() {
                "+" | "-" | "*" | "/" => Some(format!("i128{}", e.op)),
                "@mul_div" | "@mul_rem" => Some("product".into()),
                _ => None,
            };
            if let Some(key) = key {
                *counts.entry(key).or_default() += 1;
            }
        }
        if e.info
            .as_ref()
            .is_some_and(|i| i.kind == crate::ir::Kind::Construct)
        {
            *counts.entry(e.op.clone()).or_default() += 1;
        }
        for arg in &e.args {
            count_ops(arg, counts);
        }
    }
    let mut arithmetic = BTreeMap::new();
    for f in &c.functions {
        for stmt in &f.body {
            if matches!(stmt.op.as_str(), "write" | "extend" | "delete")
                && let Some(st) = c.storage.get(&stmt.name)
            {
                *arithmetic
                    .entry(format!("key:{}", st.indices.len() + 1))
                    .or_default() += 1;
            }
            for expr in &stmt.args {
                count_ops(expr, &mut arithmetic);
            }
        }
    }
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let mut specs = spec::definitions(c)?;
    let mut literals = vec![];
    // Byte folds often retain the same parser state for many iterations.
    // Keep the last constructed accumulator and its fields in WASM memory.
    let mut records = BTreeMap::new();
    fn byte_folds(e: &Expr, records: &mut BTreeMap<String, usize>) {
        if e.info
            .as_ref()
            .is_some_and(|i| i.kind == crate::ir::Kind::Fold)
            && e.args[0].info.as_ref().unwrap().ty == "Bytes"
        {
            records.insert(e.info.as_ref().unwrap().ty.clone(), 0);
        }
        for arg in &e.args {
            byte_folds(arg, records);
        }
    }
    for expr in c
        .functions
        .iter()
        .flat_map(|f| &f.body)
        .flat_map(|s| &s.args)
    {
        byte_folds(expr, &mut records);
    }
    records.retain(|name, offset| {
        if let Some(fields) = c.records.get(name)
            && (4..=32).contains(&fields.len())
            && arithmetic.get(&format!("@{name}")).is_some_and(|&n| n >= 3)
        {
            *offset = literals.len();
            literals.resize(*offset + (fields.len() + 1) * 8, 0xff);
            true
        } else {
            false
        }
    });
    for st in c.storage.values() {
        ty(c, &st.ty, st.at)?;
        for t in &st.indices {
            ty(c, t, st.at)?;
        }
    }
    let mut bodies = vec![];
    let mut imports = ImportSection::new();
    let mut ids = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    let mut signature = |arity| {
        *signatures.entry(arity).or_insert_with(|| {
            let index = types.len();
            types.ty().function(vec![I64; arity], [I64]);
            index
        })
    };
    let mut helpers = BTreeMap::new();
    for f in &c.functions {
        if f.public {
            specs.extend(spec::function(c, f)?);
        }
        let (slots, ops) = Lower {
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: &arithmetic,
            contract: c,
            func: f,
            locals: BTreeMap::new(),
            slots: 0,
            ops: vec![],
            literals: &mut literals,
        }
        .lower()?;
        for op in &ops {
            if let Op::Convert(kind) = op {
                if matches!(kind, Conversion::Signed(_) | Conversion::Product) {
                    for conversion in [Conversion::Widen, Conversion::Narrow] {
                        let idx = (c.functions.len() + helpers.len()) as u32;
                        helpers.entry(conversion).or_insert(idx);
                    }
                }
                let index = c.functions.len() + helpers.len();
                helpers.entry(*kind).or_insert(index as u32);
            }
        }
        bodies.push((f.params.len(), slots, ops));
    }
    let mut ordered = helpers.iter().collect::<Vec<_>>();
    ordered.sort_by_key(|(_, index)| **index);
    for (&kind, _) in ordered {
        let arity = match kind {
            Conversion::Arithmetic(_) | Conversion::Signed(_) => 2,
            Conversion::Product => 4,
            Conversion::Record(index) => c.records.values().nth(index).unwrap().len() as u32,
            Conversion::Key(n) => n,
            _ => 1,
        };
        let mut lower = Lower {
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: &arithmetic,
            contract: c,
            func: &c.functions[0],
            locals: BTreeMap::new(),
            slots: arity,
            ops: vec![],
            literals: &mut literals,
        };
        if let Conversion::Arithmetic(op) = kind {
            for index in 0..2 {
                lower.seq([I::LocalGet(index), I::I64Const(32), I::I64ShrU]);
            }
            lower.finish_arithmetic(&op.to_string())?;
        } else if matches!(kind, Conversion::Signed(_) | Conversion::Product) {
            lower.fixed(kind);
        } else if let Conversion::Key(n) = kind {
            let pos = lower.store_args(None, 0..n as usize);
            lower.seq([
                I::I64Const(((pos as i64) << 32) | 4),
                I::I64Const(((n as i64) << 32) | 4),
            ]);
            lower.host("vec_new_from_linear_memory");
        } else if let Conversion::Record(index) = kind {
            let (name, fields) = c.records.iter().nth(index).unwrap();
            lower.record(name, fields);
        } else {
            lower.push(I::LocalGet(0));
            lower.convert(kind);
        }
        lower.push(I::End);
        bodies.push((arity as usize, lower.slots - arity, lower.ops));
    }
    for (_, _, ops) in &bodies {
        for op in ops {
            if let Op::Host(n) = op {
                if !crate::abi::available(n, protocol) {
                    return Err((
                        0,
                        format!("host function {n} unavailable on protocol {protocol}"),
                    ));
                }
                let index = ids.len() as u32;
                ids.entry(*n).or_insert_with(|| {
                    let (module, name, arity) = crate::abi::import(n);
                    imports.import(module, name, EntityType::Function(signature(arity)));
                    index
                });
            }
        }
    }
    let base = ids.len() as u32;
    for (index, (arity, slots, ops)) in bodies.into_iter().enumerate() {
        if let Some(f) = c.functions.get(index).filter(|f| f.public) {
            exports.export(&f.name, ExportKind::Func, base + index as u32);
        }
        functions.function(signature(arity));
        let mut body = Function::new([(slots, I64)]);
        // Fold adjacent stack operations after lowering, so projection caching
        // can still recognize local.get even immediately after a binding.
        let mut instructions = ops
            .into_iter()
            .map(|op| match op {
                Op::Wasm(i) => i,
                Op::LocalCall(i) => I::Call(base + i),
                Op::Host(n) => I::Call(ids[n]),
                Op::Convert(kind) => I::Call(base + helpers[&kind]),
            })
            .peekable();
        while let Some(i) = instructions.next() {
            body.instruction(&match (i, instructions.peek()) {
                (I::LocalSet(a), Some(I::LocalGet(b))) if a == *b => {
                    instructions.next();
                    I::LocalTee(a)
                }
                (I::I64ExtendI32U, Some(I::I32WrapI64)) => {
                    instructions.next();
                    continue;
                }
                (I::I64ExtendI32U, Some(I::I64Eqz)) => {
                    instructions.next();
                    I::I32Eqz
                }
                (i, _) => i,
            });
        }
        code.function(&body);
    }
    module.section(&types).section(&imports).section(&functions);
    if !literals.is_empty() {
        let mut memory = MemorySection::new();
        memory.memory(MemoryType {
            minimum: literals.len().div_ceil(65536) as u64,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&memory);
        exports.export("memory", ExportKind::Memory, 0);
    }
    module.section(&exports).section(&code);
    if !literals.is_empty() {
        module.section(DataSection::new().active(0, &ConstExpr::i32_const(0), literals));
    }
    let metadata = ScEnvMetaEntry::ScEnvMetaKindInterfaceVersion(ScEnvMetaEntryInterfaceVersion {
        protocol,
        pre_release: 0,
    })
    .to_xdr(Limits::none())
    .map_err(|e| (0, e.to_string()))?;
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: metadata.into(),
    });
    module.section(&CustomSection {
        name: "contractspecv0".into(),
        data: specs.into(),
    });
    Ok(module.finish())
}
