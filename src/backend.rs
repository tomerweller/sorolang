use crate::{
    Result,
    ir::{Shape, Type},
    syntax::*,
};
use soroban_env_common::{meta, xdr::*};
use std::collections::BTreeMap;
use wasm_encoder::{Instruction as I, ValType::I64, *};

mod builtins;
mod calls;
mod constant;
mod data;
mod entry;
mod facts;
mod fixed;
mod integers;
mod native;
mod optimize;
mod outline;
#[cfg(test)]
mod protocol_tests;
mod spec;
pub use constant::constant_contract;

#[derive(Clone)]
enum Op {
    Wasm(I<'static>),
    LocalCall(u32),
    Host(&'static str),
    Convert(Conversion),
    /// The address an aggregate argument is stored to, below its value.
    Place(Conversion, usize),
    /// The first address past all static memory.
    End,
    /// Leave through a shared failing tail. Only exists during optimization.
    Exit(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Conversion {
    Widen,
    Narrow,
    WidenUnsigned,
    NarrowUnsigned,
    ToUnsigned,
    /// A u128 as i128, or trap.
    ToSigned,
    Word64(char, bool),
    NativeSigned,
    /// One checked operation, signed or not, on 128-bit values.
    Native(u8, bool),
    /// Division or remainder, chosen by a third argument.
    Divide(bool),
    StringToBytes,
    BytesToString,
    SymbolCmp,
    Product,
    Record(usize),
    UnpackRaw(usize),
    Key(u32),
}

/// Static linear memory: a scratch buffer at address zero, then longer-lived
/// buffers, then literals. Low scratch addresses keep pointer constants
/// short, and only literals occupy the module.
#[derive(Clone, Copy, Default, PartialEq)]
struct Memory {
    scratch: usize,
    buffers: usize,
    /// Start of the literals for this pass.
    literals: usize,
    /// A host call needs a valid address even without static contents.
    required: bool,
}

struct Lower<'a> {
    protocol: u32,
    contract: &'a Contract,
    validators: &'a mut Vec<Type>,
    /// Build host aggregates from linear memory. The module has some anyway.
    bulk: bool,
    bulk_records: bool,
    func: &'a Func,
    locals: BTreeMap<String, u32>,
    slots: u32,
    ops: Vec<Op>,
    literals: &'a mut Vec<u8>,
    memory: &'a mut Memory,
    records: &'a BTreeMap<String, usize>,
    arithmetic: &'a BTreeMap<String, usize>,
    /// Reachable from a loop body: prefer speed to size.
    hot: bool,
    choices: Choices,
    // A record projection is immutable. Cache the already validated value
    // only where its first evaluation dominates subsequent reads.
    fields: BTreeMap<(u32, String), (u32, usize)>,
    depth: usize,
}

impl Lower<'_> {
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
        let tag = match &st.key {
            StorageKey::Bare(_) => return self.expr(&args[0]),
            StorageKey::WrappedAddress => {
                return self.aggregate(Conversion::Key(1), |lower, _| lower.expr(&args[0]));
            }
            StorageKey::String(text) => {
                self.literal(text, "string_new_from_linear_memory");
                return Ok(());
            }
            StorageKey::U32(value) => {
                self.push(I::I64Const((i64::from(*value) << 32) | 4));
                return Ok(());
            }
            StorageKey::ImplicitSymbol(s) | StorageKey::Symbol(s) => {
                self.symbol(s);
                return Ok(());
            }
            StorageKey::Singleton(tag) | StorageKey::Tagged(tag) => tag,
        };
        let arity = args.len() + 1;
        // One host allocation builds vector keys in a single call and gives
        // verifiers the complete key value. Incremental vec_push_back leaves
        // the key's digest unconstrained in Certora's Soroban model, even
        // though the live host accepts it.
        let item = |lower: &mut Self, i: usize| {
            if i > 0 {
                return lower.expr(&args[i - 1]);
            }
            lower.symbol(tag);
            Ok(())
        };
        match arity {
            1..=32 => self.aggregate(Conversion::Key(arity as u32), item),
            _ => self.vector(arity, item),
        }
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
    fn validate(&mut self, ty: &Type) {
        let t = ty.as_str();
        match t {
            _ if let Shape::Optional(inner) = &ty.shape => {
                let tmp = self.slot();
                self.seq([
                    I::LocalTee(tmp),
                    I::I64Const(2),
                    I::I64Ne,
                    I::If(BlockType::Empty),
                    I::LocalGet(tmp),
                ]);
                self.validate(inner);
                self.push(I::End);
                return;
            }
            _ if matches!(ty.shape, Shape::Map(..)) => self.tags(76, 76),
            "Bytes" => self.tags(72, 72),
            "Val" => {
                self.push(I::Drop);
                return;
            }
            "i32" => self.seq([I::I32WrapI64, I::I32Const(5), I::I32Ne]),
            "u64" => self.tags(6, 64),
            "Unit" => self.seq([I::I64Const(2), I::I64Ne]),
            _ if matches!(ty.shape, Shape::Tuple(_) | Shape::Vector(_)) => self.tags(75, 75),
            _ if let Shape::Fixed(n) = ty.shape => {
                self.host("bytes_len");
                self.seq([I::I64Const(((n as i64) << 32) | 4), I::I64Ne])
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
    fn extends_read(&self, binding: &str, read: &Expr, name: &str, indices: &[Expr]) -> bool {
        use crate::ir::{Kind, Op};
        if !matches!(read.kind(), Kind::Require | Kind::Builtin(Op::Optional)) {
            return false;
        }
        let target = &read.args[0];
        !indices.is_empty()
            && target.op.trim_start_matches('#') == name
            && !matches!(self.contract.storage[name].key, StorageKey::Bare(_))
            && target.args.len() == indices.len()
            && target.args.iter().zip(indices).all(|(a, b)| {
                a.kind() == Kind::Value
                    && b.kind() == Kind::Value
                    && a.args.is_empty()
                    && b.args.is_empty()
                    && a.op == b.op
                    && a.op != binding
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
        self.seq([I::LocalTee(key), I::I64Const(st.class as i64)]);
        self.host("has_contract_data");
        self.seq([
            I::I32WrapI64,
            I::If(BlockType::Result(I64)),
            I::LocalGet(key),
            I::I64Const(st.class as i64),
        ]);
        self.host("get_contract_data");
        // Optional reads normally recycle the key slot for the value.
        let value = if !keep_key && e.kind() == Kind::Builtin(crate::ir::Op::Optional) {
            key
        } else {
            self.slot()
        };
        self.push(I::LocalTee(value));
        self.validate_argument(&st.ty);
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
                if info.ty == "u128" && self.pack_unsigned(e)? {
                    return Ok(());
                }
                if info.ty == "u128" {
                    return self.wide_op(e, false);
                }
                for arg in &e.args {
                    self.expr(arg)?;
                }
                self.host(match e.op.as_str() {
                    "+" => "u256_add",
                    "-" => "u256_sub",
                    "*" => "u256_mul",
                    "/" => "u256_div",
                    "%" => "u256_rem_euclid",
                    _ => unreachable!(),
                });
                return Ok(());
            }
            Kind::Checked if info.ty == "i128" => {
                return self.wide_op(e, true);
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
            return self.vector_of(&e.args);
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
        self.tagged32(op, a)
    }
    /// Checked u32 arithmetic on Vals: the value is in the high word and the
    /// low word is the tag 4, so most operations need no unpacking.
    fn tagged32(&mut self, op: &str, a: &[Expr]) -> Result<()> {
        let literal = |e: &Expr| {
            (e.kind() == crate::ir::Kind::Value)
                .then(|| e.op.parse::<u32>().ok())
                .flatten()
        };
        self.expr(&a[0])?;
        match (op, literal(&a[1])) {
            // A zero divisor must trap; the checked path does.
            ("%", Some(n)) if n.is_power_of_two() => {
                self.seq([I::I64Const((i64::from(n) - 1) << 32 | 4), I::I64And]);
                return Ok(());
            }
            ("/", Some(n)) if n.is_power_of_two() => {
                self.seq([I::I64Const(32 + i64::from(n.trailing_zeros())), I::I64ShrU]);
                self.seq([I::I64Const(32), I::I64Shl, I::I64Const(4), I::I64Or]);
                return Ok(());
            }
            ("*", _) => {
                self.seq([I::I64Const(32), I::I64ShrU]);
                self.expr(&a[1])?;
                self.seq([I::I64Const(32), I::I64ShrU]);
                self.finish_product();
                return Ok(());
            }
            _ => {}
        }
        let left = matches!(op, "+" | "-").then(|| {
            let slot = self.slot();
            self.push(I::LocalTee(slot));
            slot
        });
        // Clear the right operand's tag: y ^ 4 is exactly its value << 32.
        match literal(&a[1]) {
            Some(n) => self.push(I::I64Const(i64::from(n) << 32)),
            None => {
                self.expr(&a[1])?;
                self.seq([I::I64Const(4), I::I64Xor]);
            }
        }
        match op {
            // x = u * 2^32 + 4 keeps its tag modulo a multiple of 2^32.
            "%" => self.push(I::I64RemU),
            "/" => self.seq([
                I::I64DivU,
                I::I64Const(32),
                I::I64Shl,
                I::I64Const(4),
                I::I64Or,
            ]),
            "+" | "-" => {
                let result = self.slot();
                let (operate, wrapped) = if op == "+" {
                    (I::I64Add, I::I64LtU)
                } else {
                    (I::I64Sub, I::I64GtU)
                };
                self.seq([
                    operate,
                    I::LocalTee(result),
                    I::LocalGet(left.unwrap()),
                    wrapped,
                ]);
                self.trap_if();
                self.push(I::LocalGet(result));
            }
            _ => return Err((self.func.at, format!("unsupported operator `{op}`"))),
        }
        Ok(())
    }

    /// A checked 128-bit operation. In code that a loop can reach, try the
    /// immediate case before paying for a call.
    fn wide_op(&mut self, e: &Expr, signed: bool) -> Result<()> {
        let op = e.op.as_bytes()[0];
        for arg in &e.args {
            self.expr(arg)?;
        }
        // One helper per operation is faster but larger than a shared one.
        // Without wide arithmetic in a loop, only share.
        let shared = signed && !self.arithmetic.contains_key("wide:hot");
        // Quotient and remainder come from the same long division.
        let both = [b'/', b'%'].iter().all(|&op| {
            let key = format!("{}{}", if signed { "i128" } else { "u128" }, op as char);
            self.arithmetic.contains_key(&key)
        });
        let call = |lower: &mut Self| {
            if shared {
                lower.push(I::I64Const(op.into()));
                lower.ops.push(Op::Convert(Conversion::NativeSigned));
            } else if both && matches!(op, b'/' | b'%') {
                lower.push(I::I64Const(op.into()));
                lower.ops.push(Op::Convert(Conversion::Divide(signed)));
            } else {
                lower.ops.push(Op::Convert(Conversion::Native(op, signed)));
            }
        };
        if !self.hot {
            call(self);
            return Ok(());
        }
        // A small constant needs only one operand tested. Skip a product's
        // zero and a zero divisor, which must fail as before.
        if let Some(Op::Wasm(I::I64Const(v))) = self.ops.last()
            && v & 255 == if signed { 11 } else { 10 }
            && *v >> 8 > 0
        {
            let (v, x, r) = (*v, self.slot(), self.slot());
            self.ops.pop();
            self.push(I::LocalSet(x));
            self.fast_constant(op, signed, x, v >> 8, r);
            self.seq([I::Else, I::LocalGet(x), I::I64Const(v)]);
            call(self);
            self.push(I::End);
            return Ok(());
        }
        // Testing two variable operands in place takes about 35 bytes. The
        // helper makes the same test after its call.
        call(self);
        Ok(())
    }

    // Both operands are widened first. Even MAX * MAX fits in u64.
    fn finish_product(&mut self) {
        self.push(I::I64Mul);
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
    }
    fn block(&mut self, body: &[Stmt], nested: bool) -> Result<()> {
        use StmtKind::*;
        let mut body = body.iter().peekable();
        while let Some(s) = body.next() {
            match &s.kind {
                If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    self.expr(condition)?;
                    self.seq([I::I32WrapI64, I::If(BlockType::Empty)]);
                    let locals = self.locals.clone();
                    self.block(then_body, true)?;
                    if let Some(otherwise) = else_body {
                        self.locals.clone_from(&locals);
                        self.push(I::Else);
                        self.block(otherwise, true)?;
                    }
                    self.locals = locals;
                    self.push(I::End);
                }
                Do(value) | Discard(value) => {
                    self.expr(value)?;
                    self.push(I::Drop);
                }
                Check { condition, error } => {
                    self.expr(condition)?;
                    self.seq([I::I64Eqz, I::If(BlockType::Empty)]);
                    self.fail(error, s.at)?;
                    self.push(I::End);
                }
                Emit { args, .. } => {
                    let (payload, topics) = args.split_last().unwrap();
                    self.vector_of(topics)?;
                    self.expr(payload)?;
                    self.host("contract_event");
                    self.push(I::Drop);
                }
                Delete { name, keys } => {
                    self.key(name, keys)?;
                    self.push(I::I64Const(self.contract.storage[name].class as i64));
                    self.host("del_contract_data");
                    self.push(I::Drop);
                }
                Extend { name, keys, ttl } => self.extend(name, keys, ttl, None)?,
                Auth { principal, scope } => {
                    self.expr(principal)?;
                    if let Some(args) = scope {
                        self.vector_of(args)?;
                        self.host("require_auth_for_args");
                    } else {
                        self.host("require_auth")
                    }
                    self.push(I::Drop);
                }
                Write { name, keys, value } => {
                    self.key(name, keys)?;
                    let st = &self.contract.storage[name];
                    self.expr(value)?;
                    self.push(I::I64Const(st.class as i64));
                    self.host("put_contract_data");
                    self.push(I::Drop);
                }
                Let { name, value, .. } => {
                    let renewal = match body.peek().map(|next| &next.kind) {
                        Some(Extend {
                            name: slot,
                            keys,
                            ttl,
                        }) if self.extends_read(name, value, slot, keys) => {
                            Some((slot, keys, ttl, self.read_data(value, true)?))
                        }
                        _ => {
                            self.expr(value)?;
                            None
                        }
                    };
                    let i = self.slot();
                    self.locals.insert(name.clone(), i);
                    self.push(I::LocalSet(i));
                    if let Some((slot, keys, ttl, key)) = renewal {
                        self.extend(slot, keys, ttl, Some(key))?;
                        body.next();
                    }
                }
                Return(value) => {
                    self.expr(value)?;
                    if nested {
                        self.push(I::Return);
                    }
                }
            }
        }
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
                    && let Some(fields) = self.contract.records.get(t.as_str())
                {
                    self.validate(t);
                    self.unpack(fields, data::Unpack::Parameter(i));
                    self.push(I::Drop);
                } else {
                    self.validate_argument(t);
                }
            }
        }
        self.block(&f.body, false)?;
        if !matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_))) {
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

/// Functions that a loop can execute, directly or through calls. A shared
/// helper costs 67 fuel per use, which only pays outside them.
fn hot_functions(c: &Contract) -> std::collections::BTreeSet<&str> {
    fn visit<'a>(e: &'a Expr, looped: &mut Vec<&'a str>, called: &mut Vec<&'a str>) {
        use crate::ir::{Kind, Op as B};
        match e.kind() {
            Kind::Builtin(B::Fold | B::Repeat | B::RepeatWhile | B::BufferedRange) => {
                looped.extend(e.args[2..].iter().map(|a| a.op.as_str()));
                e.args[..2].iter().for_each(|a| visit(a, looped, called));
                return;
            }
            Kind::LocalCall => called.push(&e.op[1..]),
            _ => {}
        }
        for a in &e.args {
            if a.info.is_some() {
                visit(a, looped, called);
            }
        }
    }
    let mut hot = std::collections::BTreeSet::new();
    let mut calls = BTreeMap::new();
    let mut pending = vec![];
    for f in &c.functions {
        let mut called = vec![];
        for e in f.expressions() {
            if e.info.is_some() {
                visit(e, &mut pending, &mut called);
            }
        }
        calls.insert(f.name.as_str(), called);
    }
    while let Some(name) = pending.pop() {
        let name = name.trim_start_matches('@');
        if hot.insert(name) {
            pending.extend(calls.get(name).into_iter().flatten());
        }
    }
    hot
}

/// Internal functions that proof rules call directly: policy predicates and
/// the methods they guard. Each keeps a function of its own, first in the
/// module and in this order.
pub(crate) fn pinned(c: &Contract) -> Vec<usize> {
    let mut names = std::collections::BTreeSet::new();
    for (method, chain) in &c.boundaries {
        for guard in chain.iter().filter_map(|(_, rule)| rule.as_ref()) {
            let e = &guard.condition;
            let predicate = if e.op == "!" { &e.args[0] } else { e };
            names.insert(method.as_str());
            names.insert(predicate.op.trim_start_matches('@'));
        }
    }
    let functions = c.functions.iter().enumerate();
    functions
        .filter(|(_, f)| !f.public && names.contains(f.name.as_str()))
        .map(|(i, _)| i)
        .collect()
}

/// Whether a loop can reach signed 128-bit arithmetic.
fn hot_arithmetic(c: &Contract, hot: &std::collections::BTreeSet<&str>) -> bool {
    fn wide(e: &Expr) -> bool {
        e.info
            .as_ref()
            .is_some_and(|i| i.kind == crate::ir::Kind::Checked && i.ty == "i128")
            || e.args.iter().any(wide)
    }
    let looped = c.functions.iter().filter(|f| hot.contains(f.name.as_str()));
    looped.flat_map(Func::expressions).any(wide)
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

/// Compile a checked contract to a deployable module.
///
/// Filling a buffer takes one host call where a growing vector or map takes
/// one per element, and one import instead of two. A module without memory
/// would have to pay for a page first, so it builds aggregates in steps.
///
/// Some primitives have equivalent lowerings that need different imports.
/// Which is cheaper depends on the rest of the module, so compile both and
/// keep the one the host charges less to instantiate.
pub fn emit(ir: &crate::ir::Typed, protocol: u32) -> Result<Vec<u8>> {
    let declared = &ir.contract;
    let mut choices = Choices {
        narrow: false,
        bulk_records: !declared.local_records.is_empty(),
    };
    let (mut best, mut cost) = settle(declared, protocol, choices, u64::MAX)?.unwrap();
    let mut contract = declared;
    let mut inferred = declared.clone();
    inferred.local_records = crate::ir::infer_local(declared);
    if inferred.local_records != declared.local_records {
        // Reading and building local records is far cheaper too, so only
        // reject them when they bring in memory or imports.
        if let Some((module, other)) = settle(&inferred, protocol, choices, cost)? {
            (best, cost, contract) = (module, other, &inferred);
        }
    }
    let toggles: [fn(&mut Choices); 2] = [|c| c.bulk_records ^= true, |c| c.narrow = true];
    for toggle in toggles {
        let mut next = choices;
        toggle(&mut next);
        if let Some((module, other)) = settle(contract, protocol, next, cost - 1)? {
            (best, cost, choices) = (module, other, next);
        }
    }
    Ok(best)
}

#[derive(Clone, Copy)]
struct Choices {
    /// Check that a u256 fits u128 with a comparison instead of its limbs.
    narrow: bool,
    /// Unpack record parameters at entry and reuse their fields.
    bulk_records: bool,
}

/// Build aggregates in linear memory or in steps, whichever is cheaper.
/// None if both cost more than `limit`.
fn settle(
    c: &Contract,
    protocol: u32,
    choices: Choices,
    limit: u64,
) -> Result<Option<(Vec<u8>, u64)>> {
    let bulk = arrange(c, protocol, choices, true, limit)?;
    // Prefer bulk when they cost the same.
    let limit = bulk.as_ref().map_or(limit, |b| b.1 - 1);
    Ok(arrange(c, protocol, choices, false, limit)?.or(bulk))
}

/// Repeat emission until the memory layout it assumes is the one it needs.
fn arrange(
    c: &Contract,
    protocol: u32,
    choices: Choices,
    bulk: bool,
    limit: u64,
) -> Result<Option<(Vec<u8>, u64)>> {
    let mut layout = Memory::default();
    loop {
        // Addresses depend on how much scratch lowering needs. Its size only
        // depends on the program, so the second pass at each setting agrees.
        match emit_module(c, protocol, bulk, choices, layout, limit)? {
            Emitted::Module(module, cost) => return Ok(Some((module, cost))),
            Emitted::TooCostly => return Ok(None),
            Emitted::Needs(memory) => layout = memory,
        }
    }
}

enum Emitted {
    Module(Vec<u8>, u64),
    /// Costs more than the limit.
    TooCostly,
    /// Assumed the wrong layout; needs this one.
    Needs(Memory),
}

/// Emit with the memory layout found by an earlier pass.
fn emit_module(
    c: &Contract,
    protocol: u32,
    bulk: bool,
    choices: Choices,
    layout: Memory,
    limit: u64,
) -> Result<Emitted> {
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
                Kind::Checked if matches!(info.ty.as_str(), "i128" | "u128") => {
                    Some(format!("{}{}", info.ty, e.op))
                }
                Kind::Builtin(crate::ir::Op::MulDiv | crate::ir::Op::MulRem) => {
                    Some("product".into())
                }
                Kind::Builtin(crate::ir::Op::Fold) if e.args[0].ty().as_str() == "Bytes" => {
                    records.insert(info.ty.to_string(), 0);
                    None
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
        for expr in f.expressions() {
            count_ops(expr, &mut arithmetic, &mut records);
        }
    }
    let hot = hot_functions(c);
    if hot_arithmetic(c, &hot) {
        arithmetic.insert("wide:hot".into(), 1);
    }
    // Contracts with a local record arena already use linear memory. When
    // they also unpack public records, use the same scratch area for record
    // construction and retain validated fields for direct projections.
    // This can eliminate map_new, map_put and long-symbol imports, whose
    // instantiation costs apply even to calls that never touch a record.
    let bulk_records = choices.bulk_records
        && c.functions.iter().any(|f| {
            f.public
                && f.params
                    .iter()
                    .any(|(_, t)| c.records.contains_key(t.as_str()))
        });
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
    let mut specs = spec::definitions(c)?;
    let mut literals = vec![0; layout.literals];
    let mut memory = Memory {
        scratch: 0,
        buffers: layout.scratch,
        ..layout
    };
    // Byte folds often retain the same parser state for many iterations.
    // Keep the last constructed accumulator and its fields in WASM memory.
    records.retain(|name, offset| {
        if let Some(fields) = c.records.get(name)
            && (4..=32).contains(&fields.len())
            && arithmetic.get(&format!("@{name}")).is_some_and(|&n| n >= 3)
        {
            // A map handle is never zero, so the cache starts out empty.
            *offset = memory.buffers.next_multiple_of(8);
            memory.buffers = *offset + (fields.len() + 1) * 8;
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
            hot: hot.contains(f.name.as_str()),
            choices,
            contract: c,
            validators: &mut validators,
            bulk,
            bulk_records,
            func: f,
            locals: BTreeMap::new(),
            slots: 0,
            ops: vec![],
            literals: &mut literals,
            memory: &mut memory,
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
            hot: true,
            choices,
            contract: c,
            validators: &mut validators,
            bulk,
            bulk_records,
            func: &c.functions[0],
            locals: BTreeMap::new(),
            slots: 1,
            ops: vec![],
            literals: &mut literals,
            memory: &mut memory,
        };
        lower.argument_body(&ty);
        bodies.push((1, lower.slots - 1, lower.ops));
    }
    let mut uses = BTreeMap::<Conversion, usize>::new();
    let mut ordered = vec![];
    for op in bodies.iter().flat_map(|(_, _, ops)| ops) {
        if let Op::Convert(kind) = op {
            let count = uses.entry(*kind).or_default();
            *count += 1;
            if *count == 1 {
                ordered.push(*kind);
            }
        }
    }
    let placed = |kind| match kind {
        Conversion::Key(_) => true,
        Conversion::Record(index) => {
            let (name, _) = c.records.iter().nth(index).unwrap();
            !c.local_records.contains(name)
        }
        _ => false,
    };
    // An aggregate built in one place stores its values there.
    let single = |kind| placed(kind) && uses[&kind] == 1;
    let mut finish = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    for kind in ordered {
        // A helper sees only the operations it implements.
        let visible = match kind {
            Conversion::Native(op, signed) => Some((vec![op], signed)),
            Conversion::Divide(signed) => Some((vec![b'/', b'%'], signed)),
            _ => None,
        }
        .map(|(ops, signed)| {
            let mut only = arithmetic.clone();
            only.retain(|k, _| !k.starts_with("i128"));
            for op in ops {
                let key = format!("i128{}", op as char);
                let uses = arithmetic.get(&key).copied().filter(|_| signed);
                only.insert(key, uses.unwrap_or(1));
            }
            only.insert("single".into(), 1);
            if !signed {
                only.insert("unsigned".into(), 1);
            }
            only
        });
        let arity = match kind {
            Conversion::Word64(..) | Conversion::SymbolCmp | Conversion::Native(..) => 2,
            Conversion::Product => 4,
            Conversion::NativeSigned | Conversion::Divide(_) => 3,
            Conversion::Record(index) => c.records.values().nth(index).unwrap().len() as u32,
            Conversion::Key(n) => n,
            _ => 1,
        };
        let mut lower = Lower {
            protocol,
            records: &records,
            fields: BTreeMap::new(),
            depth: 0,
            arithmetic: visible.as_ref().unwrap_or(&arithmetic),
            hot: true,
            choices,
            contract: c,
            validators: &mut validators,
            bulk,
            bulk_records,
            func: &c.functions[0],
            locals: BTreeMap::new(),
            slots: arity,
            ops: vec![],
            literals: &mut literals,
            memory: &mut memory,
        };
        if single(kind) {
            for _ in 0..arity {
                lower.push(I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }));
            }
            lower.aggregate_call(kind);
            debug_assert_eq!(lower.slots, arity);
            finish.insert(kind, lower.ops);
            continue;
        }
        helpers.insert(kind, bodies.len() as u32);
        if let Conversion::Native(op, signed) = kind {
            lower.native_op(op, signed);
        } else if let Conversion::Divide(signed) = kind {
            lower.native_divide(signed);
        } else if kind == Conversion::NativeSigned {
            lower.native_signed();
        } else if matches!(kind, Conversion::StringToBytes | Conversion::BytesToString) {
            lower.copy_buffer(kind);
        } else if let Conversion::Word64(op, signed) = kind {
            lower.word64(op, signed);
        } else if kind == Conversion::SymbolCmp {
            lower.symbol_cmp();
        } else if kind == Conversion::Product {
            lower.fixed();
        } else if let Conversion::Key(n) = kind {
            debug_assert!(n <= 32);
            lower.aggregate_body(kind);
        } else if let Conversion::Record(index) = kind {
            let (name, fields) = c.records.iter().nth(index).unwrap();
            if c.local_records.contains(name) {
                lower.record(name, fields);
            } else {
                lower.aggregate_body(kind);
            }
        } else if let Conversion::UnpackRaw(index) = kind {
            let fields = c.records.values().nth(index).unwrap();
            lower.unpack(fields, data::Unpack::Raw);
        } else {
            lower.push(I::LocalGet(0));
            lower.convert(kind);
        }
        lower.push(I::End);
        let ops = join_results(std::mem::take(&mut lower.ops), &mut lower.slots);
        bodies.push((arity as usize, lower.slots - arity, ops));
    }
    // A helper pass can add literals after every address is assigned.
    let data = literals.split_off(layout.literals);
    let memory_bytes = layout.literals + data.len();
    memory.buffers -= layout.scratch;
    memory.literals = memory.scratch + memory.buffers.next_multiple_of(8);
    if (memory.scratch, memory.literals) != (layout.scratch, layout.literals) {
        return Ok(Emitted::Needs(memory));
    }
    let mut program = optimize::Program {
        literals: layout.literals,
        pinned: pinned(c),
        exports: c
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.public)
            .map(|(i, f)| (f.name.clone(), i))
            .collect(),
        bodies: bodies
            .into_iter()
            .enumerate()
            .map(|(i, (arity, slots, ops))| {
                let mut body = optimize::Body {
                    arity: arity as u32,
                    slots: arity as u32 + slots,
                    ops: vec![],
                    // Validators run on entry and storage reads, so their
                    // checks stay inline instead of paying a shared call.
                    cold: match c.functions.get(i) {
                        Some(f) => !hot.contains(f.name.as_str()),
                        None => false,
                    },
                };
                for op in ops {
                    match op {
                        Op::Place(kind, address) if finish.contains_key(&kind) => {
                            body.ops.push(Op::Wasm(I::I32Const(address as i32)));
                        }
                        Op::Place(..) => {}
                        Op::Convert(kind) => match helpers.get(&kind) {
                            Some(&index) => body.ops.push(Op::LocalCall(index)),
                            None => body.ops.extend(finish[&kind].iter().cloned()),
                        },
                        op => body.ops.push(op),
                    }
                }
                body
            })
            .collect(),
    };
    program.simplify();
    let hosts = program.hosts();
    let has_data = !data.is_empty();
    let arena = !c.local_records.is_empty() || arithmetic.contains_key("range:buffer");
    // The host resolves the memory even for an empty range.
    memory.required |= arena
        || has_data
        || memory.literals > 0
        || hosts.iter().any(|n| n.ends_with("linear_memory"));
    // What the host charges for every invocation, whatever it runs, and an
    // estimate of about 1,000 for each host call an average export makes.
    let linker = usize::from(c.sdk_linker);
    let exported = program.exports.len() + linker + usize::from(memory.required);
    let mut fixed = 6_476 * hosts.len() + 2_321 * exported;
    if memory.required {
        fixed += 8_626 + 180 * usize::from(has_data);
    }
    let cost = |calls: u64, bodies: usize| 1_000 * calls + (fixed + 59 * (bodies + linker)) as u64;
    // Compacting takes most of the time and only adds functions.
    if cost(program.fewest_calls(), program.bodies.len()) > limit {
        return Ok(Emitted::TooCostly);
    }
    program.compact();
    let cost = cost(program.typical_calls(), program.bodies.len());
    if cost > limit {
        return Ok(Emitted::TooCostly);
    }
    for body in &program.bodies {
        for op in &body.ops {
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
    for (name, index) in &program.exports {
        exports.export(name, ExportKind::Func, base + *index as u32);
    }
    for body in program.bodies {
        let (arity, slots, ops) = (body.arity, body.slots - body.arity, body.ops);
        functions.function(signature(arity as usize));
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
                Op::Host(n) => I::Call(ids[n]),
                Op::End => I::I32Const(memory_bytes as i32),
                Op::Convert(_) | Op::Place(..) | Op::Exit(_) => {
                    unreachable!("resolved by optimization")
                }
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
    if c.sdk_linker {
        // soroban-sdk 20.5.0 __link_sections: a local () -> () linker
        // anchor, not a Soroban entry point (which would return i64).
        exports.export("_", ExportKind::Func, base + functions.len());
        functions.function(types.len());
        types.ty().function([], []);
        code.function(Function::new([]).instruction(&I::End));
    }
    module.section(&types).section(&imports).section(&functions);
    if memory.required {
        let mut section = MemorySection::new();
        section.memory(MemoryType {
            minimum: memory_bytes.div_ceil(65536).max(1) as u64,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        module.section(&section);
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
    if has_data {
        let start = ConstExpr::i32_const(layout.literals as i32);
        module.section(DataSection::new().active(0, &start, data));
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
    Ok(Emitted::Module(module.finish(), cost))
}
