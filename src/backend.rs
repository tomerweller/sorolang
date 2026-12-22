use crate::{Result, syntax::*};
use soroban_env_common::{meta, xdr::*};
use std::collections::BTreeMap;
use wasm_encoder::{Instruction as I, ValType::I64, *};

mod builtins;
mod calls;
mod constant;
mod data;
mod entry;
mod fixed;
mod integers;
mod native;
#[cfg(test)]
mod protocol_tests;
mod spec;
pub use constant::constant_contract;

enum Op {
    Wasm(I<'static>),
    LocalCall(u32),
    Host(&'static str),
    VecStart,
    VecPush,
    VecEnd(usize),
    Convert(Conversion),
    Scratch(usize),
    ScratchVal(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Conversion {
    Widen,
    Narrow,
    WidenUnsigned,
    NarrowUnsigned,
    ToUnsigned,
    Arithmetic(char),
    Word64(char, bool),
    Signed(char),
    NativeSigned,
    NativeUnsigned,
    StringToBytes,
    BytesToString,
    SymbolCmp,
    Product,
    Record(usize),
    Unpack(usize),
    Key(u32),
}

struct Lower<'a> {
    protocol: u32,
    contract: &'a Contract,
    validators: &'a mut Vec<String>,
    bulk_records: bool,
    func: &'a Func,
    locals: BTreeMap<String, u32>,
    slots: u32,
    ops: Vec<Op>,
    literals: &'a mut Vec<u8>,
    scratch: &'a mut usize,
    records: &'a BTreeMap<String, usize>,
    arithmetic: &'a BTreeMap<String, usize>,
    // A record projection is immutable. Cache the already validated value
    // only where its first evaluation dominates subsequent reads.
    fields: BTreeMap<(u32, String), (u32, usize)>,
    depth: usize,
}

impl Lower<'_> {
    fn fixed_vector(&mut self, args: &[Expr]) -> Result<()> {
        self.ops.push(Op::VecStart);
        for arg in args {
            self.expr(arg)?;
            self.ops.push(Op::VecPush);
        }
        self.ops.push(Op::VecEnd(args.len()));
        Ok(())
    }

    fn host(&mut self, n: &'static str) {
        self.ops.push(Op::Host(n))
    }
    fn symbol(&mut self, s: &str) {
        if let Ok(sym) = soroban_env_common::Symbol::try_from_small_str(s) {
            let v: soroban_env_common::Val = sym.into();
            self.push(I::I64Const(v.get_payload() as i64));
        } else {
            self.literal(s, "symbol_new_from_linear_memory");
        }
    }
    fn key(&mut self, name: &str, args: &[Expr]) -> Result<()> {
        let st = &self.contract.storage[name];
        if st.key.starts_with('!') {
            return self.expr(&args[0]);
        }
        if st.key == "@" {
            self.expr(&args[0])?;
            self.ops.push(Op::Convert(Conversion::Key(1)));
            return Ok(());
        }
        if let Some(text) = st.key.strip_prefix('"') {
            self.literal(text, "string_new_from_linear_memory");
            return Ok(());
        }
        if let Some(number) = st.key.strip_prefix(':') {
            let value = number.parse::<u32>().unwrap();
            self.push(I::I64Const(((value as i64) << 32) | 4));
            return Ok(());
        }
        let arity = args.len() + 1;
        let tuple = st.key.starts_with('#') || !args.is_empty();
        // One host allocation builds vector keys in a single call and gives
        // verifiers the complete key value. Incremental vec_push_back leaves
        // the key's digest unconstrained in Certora's Soroban model, even
        // though the live host accepts it.
        let bulk = tuple && (1..=32).contains(&arity);
        let push_each = tuple && !bulk;
        if push_each {
            self.host("vec_new")
        }
        self.symbol(st.key.trim_start_matches('#'));
        if push_each {
            self.host("vec_push_back");
        }
        for arg in args {
            self.expr(arg)?;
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
            "void" => self.seq([I::I64Const(2), I::I64Ne]),
            "Address" => self.tags(77, 77),
            "Symbol" => self.tags(14, 74),
            "String" => self.tags(73, 73),
            _ if self.contract.enums.contains_key(t) => self.tags(75, 75),
            _ if self.contract.records.contains_key(t) => self.tags(76, 76),
            _ => unreachable!(),
        }
        self.trap_if()
    }
    // Only a whole let initializer dominates the next statement. With no
    // scope boundary or intervening statement, these local loads still refer
    // to the same slots after binding the result.
    fn extends_read(&self, binding: &Stmt, next: &Stmt) -> bool {
        use crate::ir::{Kind, Op};
        let read = &binding.args[0];
        if next.op != "extend"
            || !matches!(read.kind(), Kind::Require | Kind::Builtin(Op::Optional))
        {
            return false;
        }
        let target = &read.args[0];
        let indices = &next.args[..next.args.len() - 2];
        !indices.is_empty()
            && target.op.trim_start_matches('#') == next.name
            && !self.contract.storage[&next.name].key.starts_with('!')
            && target.args.len() == indices.len()
            && target.args.iter().zip(indices).all(|(a, b)| {
                a.kind() == Kind::Value
                    && b.kind() == Kind::Value
                    && a.args.is_empty()
                    && b.args.is_empty()
                    && a.op == b.op
                    && a.op != binding.name
                    && self.locals.contains_key(&a.op)
            })
    }
    fn read_data(&mut self, e: &Expr, keep_key: bool) -> Result<u32> {
        use crate::ir::Kind;
        let target = &e.args[0];
        let name = target.op.trim_start_matches('#');
        self.key(name, &target.args)?;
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
        // Optional reads normally recycle the key slot for the value.
        let value = if !keep_key && e.kind() == Kind::Builtin(crate::ir::Op::Optional) {
            key
        } else {
            self.slot()
        };
        self.push(I::LocalTee(value));
        self.validate(&st.ty);
        self.seq([I::LocalGet(value), I::Else]);
        match e.kind() {
            Kind::Default => self.expr(&e.args[1])?,
            Kind::Require => self.fail(&e.op, e.at)?,
            Kind::Builtin(crate::ir::Op::Optional) => self.push(I::I64Const(2)),
            _ => unreachable!(),
        }
        self.push(I::End);
        Ok(key)
    }
    fn expr(&mut self, e: &Expr) -> Result<()> {
        use crate::ir::Kind;
        let info = e.info.as_ref().unwrap();
        match info.kind {
            Kind::Value
                if info.ty == "i32"
                    && (e.op.starts_with('-') || e.op.as_bytes()[0].is_ascii_digit()) =>
            {
                let v = e.op[..e.op.len() - 3].parse::<i32>().unwrap();
                self.push(I::I64Const(((v as i64) << 32) | 5));
                return Ok(());
            }
            Kind::Value
                if matches!(info.ty.as_str(), "u64" | "i64")
                    && (e.op.starts_with('-') || e.op.as_bytes()[0].is_ascii_digit()) =>
            {
                let digits = &e.op[..e.op.len() - 3];
                if info.ty == "u64" {
                    let n = digits.parse::<u64>().unwrap();
                    if n < (1u64 << 56) {
                        self.push(I::I64Const(((n as i64) << 8) | 6));
                    } else {
                        self.push(I::I64Const(n as i64));
                        self.host("obj_from_u64");
                    }
                } else {
                    let n = digits.parse::<i64>().unwrap();
                    if (-(1i64 << 55)..(1i64 << 55)).contains(&n) {
                        self.push(I::I64Const((n << 8) | 7));
                    } else {
                        self.push(I::I64Const(n));
                        self.host("obj_from_i64");
                    }
                }
                return Ok(());
            }
            Kind::Fail => return self.fail(&e.op[5..], e.at),
            Kind::Builtin(op) => {
                self.builtin(op, e)?;
                return Ok(());
            }
            Kind::Call | Kind::TryCall => return self.invoke(e, false),
            Kind::Value
                if matches!(info.ty.as_str(), "u256" | "i256")
                    && (e.op.starts_with('-') || e.op.as_bytes()[0].is_ascii_digit()) =>
            {
                self.literal256(&e.op, info.ty == "i256");
                return Ok(());
            }
            Kind::Checked if matches!(info.ty.as_str(), "u64" | "i64") => {
                self.expr(&e.args[0])?;
                self.expr(&e.args[1])?;
                self.ops.push(Op::Convert(Conversion::Word64(
                    e.op.as_bytes()[0] as char,
                    info.ty == "i64",
                )));
                return Ok(());
            }
            Kind::Checked if info.ty == "i256" => {
                self.expr(&e.args[0])?;
                self.expr(&e.args[1])?;
                self.signed256(&e.op);
                return Ok(());
            }
            Kind::Checked if matches!(info.ty.as_str(), "u128" | "u256") => {
                if info.ty == "u128" && self.arithmetic.contains_key("u128:native") {
                    for arg in &e.args {
                        self.expr(arg)?;
                    }
                    self.push(I::I64Const(e.op.as_bytes()[0] as i64));
                    self.ops.push(Op::Convert(Conversion::NativeUnsigned));
                    return Ok(());
                }
                if info.ty == "u128" && self.pack_unsigned(e)? {
                    return Ok(());
                }
                for arg in &e.args {
                    self.expr(arg)?;
                    if info.ty == "u128" {
                        self.ops.push(Op::Convert(Conversion::WidenUnsigned));
                    }
                }
                self.host(match e.op.as_str() {
                    "+" => "u256_add",
                    "-" => "u256_sub",
                    "*" => "u256_mul",
                    "/" => "u256_div",
                    "%" => "u256_rem_euclid",
                    _ => unreachable!(),
                });
                if info.ty == "u128" {
                    self.ops.push(Op::Convert(Conversion::NarrowUnsigned));
                }
                return Ok(());
            }
            Kind::Checked if info.ty == "i128" => {
                if self.arithmetic.contains_key("i128:native") {
                    for arg in &e.args {
                        self.expr(arg)?;
                    }
                    self.push(I::I64Const(e.op.as_bytes()[0] as i64));
                    self.ops.push(Op::Convert(Conversion::NativeSigned));
                    return Ok(());
                }
                self.wide(e)?;
                return Ok(());
            }
            Kind::Checked if info.ty == "i32" => {
                // Sign-extend before arithmetic so MIN / -1 is checked just
                // like other results outside the representable i32 range.
                for arg in &e.args {
                    self.expr(arg)?;
                    self.seq([I::I64Const(32), I::I64ShrS]);
                }
                let result = self.slot();
                self.seq([
                    match e.op.as_str() {
                        "+" => I::I64Add,
                        "-" => I::I64Sub,
                        "*" => I::I64Mul,
                        "/" => I::I64DivS,
                        "%" => I::I64RemS,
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
                return Ok(());
            }
            Kind::Value
                if matches!(info.ty.as_str(), "i128" | "u128")
                    && e.op.ends_with(info.ty.as_str())
                    && (e.op.starts_with('-') || e.op.as_bytes()[0].is_ascii_digit()) =>
            {
                let digits = &e.op[..e.op.len() - 4];
                if info.ty == "i128" {
                    let v = digits.parse::<i128>().unwrap();
                    if (-(1i128 << 55)..(1i128 << 55)).contains(&v) {
                        self.push(I::I64Const(((v as i64) << 8) | 11));
                    } else {
                        let n = v as u128;
                        self.seq([I::I64Const((n >> 64) as i64), I::I64Const(n as i64)]);
                        self.host("obj_from_i128_pieces");
                    }
                } else {
                    let n = digits.parse::<u128>().unwrap();
                    if n < (1u128 << 56) {
                        self.push(I::I64Const(((n as i64) << 8) | 10));
                    } else {
                        self.seq([I::I64Const((n >> 64) as i64), I::I64Const(n as i64)]);
                        self.host("obj_from_u128_pieces");
                    }
                }
                return Ok(());
            }
            _ => {}
        }
        if e.op == "tuple:"
            || (matches!(info.kind, Kind::Construct)
                && matches!(
                    self.contract.schemas.get(info.ty.as_str()),
                    Some(Schema::Tuple(_))
                ))
        {
            self.fixed_vector(&e.args)?;
            return Ok(());
        }
        let op = e.op.as_str();
        let a = &e.args;
        // A required read carries its failure target in `op`. A quoted
        // diagnostic is not a string literal at the read site.
        if matches!(info.kind, Kind::Default | Kind::Require) {
            self.read_data(e, false)?;
            return Ok(());
        }
        if self.data_expr(e)? {
            return Ok(());
        }
        if info.kind == Kind::LocalCall {
            let idx = self
                .contract
                .functions
                .iter()
                .position(|f| f.name == op[1..])
                .unwrap();
            for arg in a {
                self.expr(arg)?;
            }
            self.ops.push(Op::LocalCall(idx as u32));
            return Ok(());
        }
        if a.is_empty() {
            if op == "true" || op == "false" {
                self.push(I::I64Const((op == "true") as i64));
                return Ok(());
            }
            if op.as_bytes()[0].is_ascii_digit() {
                let v = op.parse::<u32>().unwrap();
                self.push(I::I64Const(((v as i64) << 32) | 4));
                return Ok(());
            }
            self.push(I::LocalGet(self.locals[op]));
            return Ok(());
        }
        if self.arithmetic.get(op).is_some_and(|count| *count > 1) {
            for arg in a {
                self.expr(arg)?;
            }
            self.ops.push(Op::Convert(Conversion::Arithmetic(
                op.chars().next().unwrap(),
            )));
        } else {
            for arg in a {
                self.expr(arg)?;
                self.seq([I::I64Const(32), I::I64ShrU]);
            }
            self.finish_arithmetic(op)?;
        }
        Ok(())
    }
    // Both operands are widened before arithmetic. Even MAX * MAX fits in u64.
    fn finish_arithmetic(&mut self, op: &str) -> Result<()> {
        self.push(match op {
            "+" => I::I64Add,
            "-" => I::I64Sub,
            "*" => I::I64Mul,
            "/" => I::I64DivU,
            "%" => I::I64RemU,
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
            self.locals.insert(n.clone(), i);
            if f.public {
                self.push(I::LocalGet(i));
                if self.bulk_records
                    && let Some(fields) = self.contract.records.get(t)
                {
                    self.validate(t);
                    self.unpack(fields, data::Unpack::Parameter(i));
                    self.push(I::Drop);
                } else {
                    self.validate_argument(t);
                }
            }
        }
        let mut scopes = Vec::new();
        let mut body = f.body.iter().peekable();
        while let Some(s) = body.next() {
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
                "do" | "discard" => self.expr(&s.args[0]).map(|_| self.push(I::Drop))?,
                "check" | "extend" | "delete" | "emit" => self.data_stmt(s, None)?,
                "auth" => {
                    self.expr(&s.args[0])?;
                    if s.name == "scoped" {
                        self.call_args(&s.args[1..])?;
                        self.host("require_auth_for_args");
                    } else {
                        self.host("require_auth")
                    }
                    self.push(I::Drop);
                }
                "write" => {
                    let (value, args) = s.args.split_last().unwrap();
                    self.key(&s.name, args)?;
                    let st = &self.contract.storage[&s.name];
                    self.expr(value)?;
                    self.push(I::I64Const(st.class));
                    self.host("put_contract_data");
                    self.push(I::Drop);
                }
                "let" => {
                    let key = if body.peek().is_some_and(|next| self.extends_read(s, next)) {
                        Some(self.read_data(&s.args[0], true)?)
                    } else {
                        self.expr(&s.args[0])?;
                        None
                    };
                    let i = self.slot();
                    self.locals.insert(s.name.clone(), i);
                    self.push(I::LocalSet(i));
                    if key.is_some() {
                        self.data_stmt(body.next().unwrap(), key)?;
                    }
                }
                "return" => {
                    self.expr(&s.args[0])?;
                    if !scopes.is_empty() {
                        self.push(I::Return);
                    }
                }
                _ => unreachable!(),
            }
        }
        if f.body.last().is_none_or(|s| s.op != "return") {
            // log_from_linear_memory already returns the canonical Void.
            if matches!(
                self.ops.as_slice(),
                [.., Op::Host("log_from_linear_memory"), Op::Wasm(I::Drop)]
            ) {
                self.ops.pop();
            } else {
                self.push(I::I64Const(2));
            }
        }
        self.push(I::End);
        let ops = join_results(self.ops, &mut self.slots);
        Ok((self.slots - f.params.len() as u32, ops))
    }
}

/// Materialize structured if results in fresh locals before the join. This is
/// ordinary stack lowering: neither arm nor its trapping behavior changes.
/// Certora 8.22.0 cannot translate the equivalent value-returning if form.
fn join_results(ops: Vec<Op>, slots: &mut u32) -> Vec<Op> {
    let mut out = Vec::with_capacity(ops.len());
    let mut frames: Vec<Option<(u32, bool)>> = vec![];
    let mut pool = vec![];
    let mut depth = 0usize;
    for op in ops {
        match op {
            Op::Wasm(I::If(BlockType::Result(ty))) => {
                if depth == pool.len() {
                    pool.push(*slots);
                    *slots += 1;
                }
                let local = pool[depth];
                depth += 1;
                // Function temporaries are i64; narrow i32 joins on reload.
                frames.push(Some((local, ty == ValType::I32)));
                out.push(Op::Wasm(I::If(BlockType::Empty)));
            }
            Op::Wasm(I::If(_)) | Op::Wasm(I::Block(_)) | Op::Wasm(I::Loop(_)) => {
                frames.push(None);
                out.push(op);
            }
            Op::Wasm(I::Else) => {
                if let Some(Some((local, narrow))) = frames.last()
                    && !matches!(
                        out.last(),
                        Some(Op::Wasm(I::Unreachable | I::Return | I::Br(_)))
                    )
                {
                    if *narrow {
                        out.push(Op::Wasm(I::I64ExtendI32U));
                    }
                    out.push(Op::Wasm(I::LocalSet(*local)));
                }
                out.push(op);
            }
            Op::Wasm(I::End) => {
                if let Some((local, narrow)) = frames.pop().flatten() {
                    depth -= 1;
                    if !matches!(
                        out.last(),
                        Some(Op::Wasm(I::Unreachable | I::Return | I::Br(_)))
                    ) {
                        if narrow {
                            out.push(Op::Wasm(I::I64ExtendI32U));
                        }
                        out.push(Op::Wasm(I::LocalSet(local)));
                    }
                    out.push(op);
                    out.push(Op::Wasm(I::LocalGet(local)));
                    if narrow {
                        out.push(Op::Wasm(I::I32WrapI64));
                    }
                } else {
                    out.push(op);
                }
            }
            _ => out.push(op),
        }
    }
    out
}

pub fn emit(ir: &crate::ir::Typed, protocol: u32) -> Result<Vec<u8>> {
    let c = &ir.contract;
    fn count_ops(
        e: &Expr,
        counts: &mut BTreeMap<String, usize>,
        records: &mut BTreeMap<String, usize>,
    ) {
        use crate::ir::Kind;
        if let Some(info) = &e.info {
            let key = match info.kind {
                Kind::Construct => Some(e.op.clone()),
                Kind::Builtin(crate::ir::Op::BufferedRange) => Some("range:buffer".into()),
                Kind::Call | Kind::TryCall if e.args.len() <= 2 => Some("call:short".into()),
                Kind::Checked if info.ty == "u32" => Some(e.op.clone()),
                Kind::Checked if info.ty == "i128" => Some(format!("i128{}", e.op)),
                Kind::Checked if info.ty == "u128" => Some(format!("u128{}", e.op)),
                Kind::Checked if info.ty == "i256" => Some("i128:wide".into()),
                Kind::Builtin(
                    crate::ir::Op::Sqrt | crate::ir::Op::AsI256 | crate::ir::Op::NarrowI128,
                ) => Some("i128:wide".into()),
                Kind::Builtin(crate::ir::Op::MulDiv | crate::ir::Op::MulRem) => {
                    Some("product".into())
                }
                Kind::Builtin(crate::ir::Op::Fold) if e.args[0].ty().as_str() == "Bytes" => {
                    records.insert(info.ty.to_string(), 0);
                    None
                }
                // An immediate result saves a second host call when the
                // next arithmetic operation unboxes it. Avoid growing
                // helpers in contracts with only isolated word operations.
                Kind::Checked
                    if info.ty == "u64" && e.args.iter().any(|arg| arg.kind() == Kind::Checked) =>
                {
                    Some("u64:chain".into())
                }
                _ => None,
            };
            if let Some(key) = key {
                *counts.entry(key).or_default() += 1;
            }
        }
        for arg in &e.args {
            count_ops(arg, counts, records);
        }
    }
    let mut arithmetic = BTreeMap::new();
    let mut records = BTreeMap::new();
    for f in &c.functions {
        for stmt in &f.body {
            for expr in &stmt.args {
                count_ops(expr, &mut arithmetic, &mut records);
            }
        }
    }
    // Add/sub alone need only carry, borrow and overflow checks. Only pay
    // for the full multiply/divide helper when all five operators use it.
    let [add, sub, mul, div, rem] =
        ["i128+", "i128-", "i128*", "i128/", "i128%"].map(|op| arithmetic.contains_key(op));
    if !arithmetic.contains_key("i128:wide")
        && !arithmetic.contains_key("product")
        && (((add || sub) && !(mul || div || rem)) || (add && sub && mul && div && rem))
    {
        arithmetic.insert("i128:native".into(), 1);
    }
    if !["u128*", "u128/", "u128%"]
        .iter()
        .any(|op| arithmetic.contains_key(*op))
    {
        arithmetic.insert("u128:native".into(), 1);
    }
    // Contracts with a local record arena already use linear memory. When
    // they also unpack public records, use the same scratch area for record
    // construction and retain validated fields for direct projections.
    // This can eliminate map_new, map_put and long-symbol imports, whose
    // instantiation costs apply even to calls that never touch a record.
    let bulk_records = !c.local_records.is_empty()
        && c.functions
            .iter()
            .any(|f| f.public && f.params.iter().any(|(_, t)| c.records.contains_key(t)));
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let mut specs = spec::definitions(c)?;
    let mut literals = vec![];
    let mut scratch = 0usize;
    // Byte folds often retain the same parser state for many iterations.
    // Keep the last constructed accumulator and its fields in WASM memory.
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
    let mut validators = Vec::new();
    for f in &c.functions {
        if f.public {
            specs.extend(spec::function(c, f)?);
        }
        let (slots, ops) = Lower {
            protocol,
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: &arithmetic,
            contract: c,
            validators: &mut validators,
            bulk_records,
            func: f,
            locals: BTreeMap::new(),
            slots: 0,
            ops: vec![],
            literals: &mut literals,
            scratch: &mut scratch,
        }
        .lower()?;
        bodies.push((f.params.len(), slots, ops));
    }
    // Each validator may enqueue further types. Emit each shape once, even
    // when several entry points share a deeply nested record.
    while let Some(ty) = validators.get(bodies.len() - c.functions.len()).cloned() {
        let mut lower = Lower {
            protocol,
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: &arithmetic,
            contract: c,
            validators: &mut validators,
            bulk_records,
            func: &c.functions[0],
            locals: BTreeMap::new(),
            slots: 1,
            ops: vec![],
            literals: &mut literals,
            scratch: &mut scratch,
        };
        lower.argument_body(&ty);
        bodies.push((1, lower.slots - 1, lower.ops));
    }
    // Only switch when every vector can reuse an existing key helper and
    // neither incremental import is needed. Nested arguments finish before
    // the helper writes scratch memory.
    let ops = || bodies.iter().flat_map(|b| &b.2);
    let keys: std::collections::BTreeSet<_> = ops()
        .filter_map(|op| match op {
            Op::Convert(Conversion::Key(n)) => Some(*n as usize),
            _ => None,
        })
        .collect();
    let reuse = ops().all(|op| match op {
        Op::VecEnd(n) => keys.contains(n),
        Op::Host("vec_new" | "vec_push_back") => false,
        _ => true,
    });
    for (_, _, ops) in &mut bodies {
        ops.retain_mut(|op| {
            *op = match *op {
                Op::VecStart | Op::VecPush if reuse => return false,
                Op::VecStart => Op::Host("vec_new"),
                Op::VecPush => Op::Host("vec_push_back"),
                Op::VecEnd(n) if reuse => Op::Convert(Conversion::Key(n as u32)),
                Op::VecEnd(_) => return false,
                _ => return true,
            };
            true
        });
    }
    let mut helpers = BTreeMap::new();
    for (_, _, ops) in &bodies {
        for op in ops {
            if let Op::Convert(kind) = op {
                if matches!(kind, Conversion::Signed(_) | Conversion::Product) {
                    for conversion in [Conversion::Widen, Conversion::Narrow] {
                        let idx = (bodies.len() + helpers.len()) as u32;
                        helpers.entry(conversion).or_insert(idx);
                    }
                }
                let index = bodies.len() + helpers.len();
                helpers.entry(*kind).or_insert(index as u32);
            }
        }
    }
    let mut ordered = helpers.iter().collect::<Vec<_>>();
    ordered.sort_by_key(|(_, index)| **index);
    for (&kind, _) in ordered {
        let arity = match kind {
            Conversion::Arithmetic(_)
            | Conversion::Signed(_)
            | Conversion::Word64(..)
            | Conversion::SymbolCmp => 2,
            Conversion::Product => 4,
            Conversion::NativeSigned | Conversion::NativeUnsigned => 3,
            Conversion::Record(index) => c.records.values().nth(index).unwrap().len() as u32,
            Conversion::Key(n) => n,
            _ => 1,
        };
        let mut lower = Lower {
            protocol,
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: &arithmetic,
            contract: c,
            validators: &mut validators,
            bulk_records,
            func: &c.functions[0],
            locals: BTreeMap::new(),
            slots: arity,
            ops: vec![],
            literals: &mut literals,
            scratch: &mut scratch,
        };
        if let Conversion::Arithmetic(op) = kind {
            for index in 0..2 {
                lower.seq([I::LocalGet(index), I::I64Const(32), I::I64ShrU]);
            }
            lower.finish_arithmetic(&op.to_string())?;
        } else if kind == Conversion::NativeSigned {
            lower.native_signed();
        } else if kind == Conversion::NativeUnsigned {
            lower.native_unsigned();
        } else if matches!(kind, Conversion::StringToBytes | Conversion::BytesToString) {
            lower.copy_buffer(kind);
        } else if let Conversion::Word64(op, signed) = kind {
            lower.word64(op, signed);
        } else if kind == Conversion::SymbolCmp {
            lower.symbol_cmp();
        } else if matches!(kind, Conversion::Signed(_) | Conversion::Product) {
            lower.fixed(kind);
        } else if let Conversion::Key(n) = kind {
            lower.store_args(None, 0..n as usize);
            lower.ops.push(Op::ScratchVal(0));
            lower.push(I::I64Const(((n as i64) << 32) | 4));
            lower.host("vec_new_from_linear_memory");
        } else if let Conversion::Unpack(index) = kind {
            let fields = c.records.values().nth(index).unwrap();
            lower.unpack(fields, data::Unpack::Explicit);
        } else if let Conversion::Record(index) = kind {
            let (name, fields) = c.records.iter().nth(index).unwrap();
            lower.record(name, fields);
        } else {
            lower.push(I::LocalGet(0));
            lower.convert(kind);
        }
        lower.push(I::End);
        let ops = join_results(std::mem::take(&mut lower.ops), &mut lower.slots);
        bodies.push((arity as usize, lower.slots - arity, ops));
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
    let scratch_base = literals.len().next_multiple_of(8);
    let memory_bytes = scratch_base + scratch;
    for (index, (arity, slots, ops)) in bodies.into_iter().enumerate() {
        if let Some(f) = c.functions.get(index).filter(|f| f.public) {
            exports.export(&f.name, ExportKind::Func, base + index as u32);
        }
        functions.function(signature(arity));
        // A buffer starting immediately after its message can have the same
        // tagged address as the preceding length. Reuse that wide constant
        // with tee/get (four bytes) once the final scratch layout is known.
        let temp = arity as u32 + slots;
        let address = ((scratch_base as i64) << 32) | 4;
        let reuse = scratch_base > 0 && temp < 128 && ops.windows(2).any(|pair| {
            matches!(pair, [Op::Wasm(I::I64Const(n)), Op::ScratchVal(0)] if *n == address)
        });
        let slots = slots + u32::from(reuse);
        let mut body = if slots == 0 {
            Function::new([])
        } else {
            Function::new([(slots, I64)])
        };
        // Fold adjacent stack operations after lowering, so projection caching
        // can still recognize local.get even immediately after a binding.
        let mut instructions = ops
            .into_iter()
            .map(|op| match op {
                Op::Wasm(i) => i,
                Op::LocalCall(i) => I::Call(base + i),
                Op::VecStart | Op::VecPush | Op::VecEnd(_) => unreachable!(),
                Op::Host(n) => I::Call(ids[n]),
                Op::Convert(kind) => I::Call(base + helpers[&kind]),
                Op::Scratch(off) => I::I32Const((scratch_base + off) as i32),
                Op::ScratchVal(off) => I::I64Const((((scratch_base + off) as i64) << 32) | 4),
            })
            .peekable();
        while let Some(i) = instructions.next() {
            if reuse
                && matches!((&i, instructions.peek()),
                (I::I64Const(a), Some(I::I64Const(b))) if *a == address && a == b)
            {
                instructions.next();
                body.instruction(&i);
                body.instruction(&I::LocalTee(temp));
                body.instruction(&I::LocalGet(temp));
                continue;
            }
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
    if c.sdk_linker {
        // soroban-sdk 20.5.0 __link_sections: a local () -> () linker
        // anchor, not a Soroban entry point (which would return i64).
        exports.export("_", ExportKind::Func, base + functions.len());
        functions.function(types.len());
        types.ty().function([], []);
        code.function(Function::new([]).instruction(&I::End));
    }
    module.section(&types).section(&imports).section(&functions);
    let arena = !c.local_records.is_empty() || arithmetic.contains_key("range:buffer");
    if arena || memory_bytes > 0 {
        let mut memory = MemorySection::new();
        memory.memory(MemoryType {
            minimum: memory_bytes.div_ceil(65536).max(1) as u64,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&memory);
        exports.export("memory", ExportKind::Memory, 0);
    }
    if arena {
        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(memory_bytes.next_multiple_of(8) as i32),
        );
        module.section(&globals);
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
