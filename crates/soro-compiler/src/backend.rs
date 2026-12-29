use crate::{
    Result,
    ir::{
        Arithmetic, Comparison, Contract, Expr, Failure, Func, FuncId, Label, Literal, LocalId,
        Logic, Stmt, StorageRef, Type,
    },
    syntax::*,
};
use soroban_env_common::{meta, xdr::*};
use std::collections::{BTreeMap, BTreeSet};
use wasm_encoder::{Instruction as I, ValType::I64, *};

mod builtins;
mod calls;
mod constant;
mod data;
mod entry;
mod facts;
mod fixed;
mod integers;
pub(crate) use integers::immediate;
mod native;
mod optimize;
mod outline;
mod spec;
pub use constant::constant_contract;

#[derive(Clone)]
enum Op {
    Wasm(I<'static>),
    LocalCall(u32),
    Host(&'static str),
    /// Raise Object/ArithDomain using an import chosen for the whole module.
    ArithDomain,
    Convert(Conversion),
    /// The address an aggregate argument is stored to, below its value.
    Place(Conversion, usize),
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
    Word64(Arithmetic, bool),
    NativeSigned,
    /// One checked operation, signed or not, on 128-bit values.
    Native(Arithmetic, bool),
    /// Division or remainder, chosen by a third argument.
    Divide(bool),
    SymbolCmp,
    Product,
    Record(usize),
    Key(u32),
}

const WASM_PAGE_BYTES: usize = 64 * 1024;

fn word_at(offset: usize) -> MemArg {
    MemArg {
        offset: offset as u64,
        align: 3,
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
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
}

#[derive(Default)]
struct Literals {
    data: Vec<u8>,
    binaries: Vec<(crate::ir::Op, std::ops::Range<usize>)>,
}

#[derive(Default)]
struct Operations {
    signed: Vec<Arithmetic>,
    unsigned: Vec<Arithmetic>,
    signed_in_loop: bool,
    narrow_unsigned: bool,
}

impl Arithmetic {
    fn wasm(self, signed: bool) -> I<'static> {
        match (self, signed) {
            (Self::Add, _) => I::I64Add,
            (Self::Sub, _) => I::I64Sub,
            (Self::Mul, _) => I::I64Mul,
            (Self::Div, true) => I::I64DivS,
            (Self::Div, false) => I::I64DivU,
            (Self::Rem, true) => I::I64RemS,
            (Self::Rem, false) => I::I64RemU,
        }
    }
}

/// Fields initialized on every path to this point. None means no path continues.
type Fields = Option<BTreeSet<u32>>;

struct Lower<'a> {
    contract: &'a Contract,
    exact_records: &'a BTreeSet<String>,
    validators: &'a mut Vec<Type>,
    /// Build host aggregates from linear memory. The module has some anyway.
    bulk: bool,
    locals: BTreeMap<LocalId, u32>,
    slots: u32,
    ops: Vec<Op>,
    literals: &'a mut Literals,
    memory: &'a mut Memory,
    records: &'a BTreeMap<String, usize>,
    record_defs: &'a [(&'a String, &'a Vec<(String, Type)>)],
    arithmetic: &'a Operations,
    /// Reachable from a loop body: prefer speed to size.
    hot: bool,
    choices: Choices,
    // Give each immutable projection a stable slot, including across arms of
    // an if. A slot can be read only after initialization on every live path.
    fields: BTreeMap<(u32, String), u32>,
    initialized: Vec<Fields>,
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
    fn key(&mut self, st: &Storage, args: &[Expr]) -> Result<()> {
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
            I::If(_) | I::Loop(_) | I::Block(_) => self.initialized.push(Some(BTreeSet::new())),
            I::Else => *self.fields_here() = Some(BTreeSet::new()),
            I::Return | I::Unreachable => *self.fields_here() = None,
            I::End => {
                self.initialized.pop();
            }
            _ => {}
        }
        self.ops.push(Op::Wasm(i))
    }
    fn fields_here(&mut self) -> &mut Fields {
        self.initialized.last_mut().unwrap()
    }
    // An explicit unpack makes a missing optional field readable as void.
    // Preserve that guarantee only where all continuing arms provide it.
    fn join_arm(&mut self, common: &mut Fields) {
        if let Some(fields) = self.fields_here().take() {
            if let Some(known) = common {
                known.retain(|slot| fields.contains(slot));
            } else {
                *common = Some(fields);
            }
        }
    }
    fn resume(&mut self, common: Fields, result: &Type) {
        match (self.fields_here(), common) {
            // Only void arms can perform an unpack. Saving ordinary projections
            // across a value expression adds a local.tee on paths that may
            // never use it, including hot checkpoint updates.
            (Some(known), Some(fields)) if *result == Type::Void => known.extend(fields),
            (Some(_), Some(_)) => (),
            (scope, _) => *scope = None,
        }
    }
    fn branch(
        &mut self,
        condition: &Expr,
        result: Option<&Type>,
        has_else: bool,
        mut arm: impl FnMut(&mut Self, bool) -> Result<()>,
    ) -> Result<()> {
        use crate::ir::Kind;
        self.expr(condition)?;
        let ty = result.map_or(BlockType::Empty, |_| BlockType::Result(I64));
        self.seq([I::I32WrapI64, I::If(ty)]);
        let mut common = None;
        arm(self, true)?;
        if condition.kind != Kind::Literal(Literal::Bool(false)) {
            self.join_arm(&mut common);
        }
        if has_else {
            self.push(I::Else);
            arm(self, false)?;
            if condition.kind != Kind::Literal(Literal::Bool(true)) {
                self.join_arm(&mut common);
            }
        } else if condition.kind != Kind::Literal(Literal::Bool(true)) {
            // The implicit else continues without initializing any fields.
            common = Some(BTreeSet::new());
        }
        self.push(I::End);
        self.resume(common, result.unwrap_or(&Type::Void));
        Ok(())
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
        match ty {
            Type::Optional(inner) => {
                let tmp = self.slot();
                self.seq([
                    I::LocalTee(tmp),
                    I::I64Const(2),
                    I::I64Ne,
                    I::If(BlockType::Empty),
                    I::LocalGet(tmp),
                ]);
                self.validate_argument(inner);
                self.push(I::End);
                return;
            }
            Type::Map(..) => self.tags(76, 76),
            Type::Bytes => self.tags(72, 72),
            Type::Val => {
                self.push(I::Drop);
                return;
            }
            Type::I32 => self.seq([I::I32WrapI64, I::I32Const(5), I::I32Ne]),
            Type::U64 => self.tags(6, 64),
            Type::Unit | Type::Void => self.seq([I::I64Const(2), I::I64Ne]),
            Type::Tuple(_) | Type::Vector(_) => self.tags(75, 75),
            Type::Fixed(n) => {
                self.host("bytes_len");
                self.seq([I::I64Const(((*n as i64) << 32) | 4), I::I64Ne])
            }
            Type::U32 => self.seq([I::I32WrapI64, I::I32Const(4), I::I32Ne]),
            Type::Bool => self.seq([I::I64Const(1), I::I64GtU]),
            Type::I128 => self.tags(11, 69),
            Type::U256 => self.tags(12, 70),
            Type::I256 => self.tags(13, 71),
            Type::I64 => self.tags(7, 65),
            Type::U128 => self.tags(10, 68),
            Type::Named(name) => match self.contract.schemas.get(name) {
                Some(Schema::Numeric(cases)) => {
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
                Some(_) => self.tags(75, 75),
                None if self.contract.enums.contains_key(name) => self.tags(75, 75),
                None if self.contract.records.contains_key(name) => self.tags(76, 76),
                None => unreachable!("unknown checked type"),
            },
            Type::MuxedAddress => self.tags(77, 78),
            Type::Address => self.tags(77, 77),
            Type::Symbol => self.tags(14, 74),
            Type::String => self.tags(73, 73),
        }
        self.trap_if()
    }
    // Only a whole let initializer dominates the next statement. With no
    // scope boundary or intervening statement, these local loads still refer
    // to the same slots after binding the result.
    fn extends_read(&self, read: &Expr, entry: &StorageRef, indices: &[Expr]) -> bool {
        use crate::ir::{Kind, Op};
        if !matches!(read.kind, Kind::Require(_) | Kind::Builtin(Op::Optional)) {
            return false;
        }
        let target = &read.args[0];
        matches!(&target.kind, Kind::Read { slot, .. } if std::sync::Arc::ptr_eq(slot, &entry.slot))
            && !indices.is_empty()
            && !matches!(entry.slot.key, StorageKey::Bare(_))
            && target.args.len() == indices.len()
            && target
                .args
                .iter()
                .zip(indices)
                .all(|(a, b)| matches!(a.kind, Kind::Local(_)) && a.kind == b.kind)
    }
    fn read_data(&mut self, e: &Expr, keep_key: bool) -> Result<u32> {
        use crate::ir::Kind;
        let target = &e.args[0];
        let (_, st) = target.storage();
        self.key(st, &target.args)?;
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
        let value = if !keep_key && e.kind == Kind::Builtin(crate::ir::Op::Optional) {
            key
        } else {
            self.slot()
        };
        self.push(I::LocalTee(value));
        self.validate_argument(&st.ty);
        self.seq([I::LocalGet(value), I::Else]);
        match e.kind {
            Kind::Default => self.expr(&e.args[1])?,
            Kind::Require(ref failure) => self.fail(failure)?,
            Kind::Builtin(crate::ir::Op::Optional) => self.push(I::I64Const(2)),
            _ => unreachable!(),
        }
        self.push(I::End);
        Ok(key)
    }
    fn expr(&mut self, e: &Expr) -> Result<()> {
        use crate::ir::Kind;
        match e.kind {
            Kind::Literal(ref value) => self.constant(value),
            Kind::Fail(ref failure) => return self.fail(failure),
            Kind::Builtin(op) => {
                self.builtin(op, e)?;
                return Ok(());
            }
            Kind::Call(_) | Kind::TryCall(_) => return self.invoke(e, false),
            Kind::Local(id) => {
                self.push(I::LocalGet(self.locals[&id]));
                return Ok(());
            }
            Kind::LocalCall(id) => {
                for arg in &e.args {
                    self.expr(arg)?;
                }
                self.ops.push(Op::LocalCall(id.0 as u32));
                return Ok(());
            }
            Kind::Bytes(ref bytes) => self.byte_literal(crate::ir::Op::Hex, bytes),
            Kind::Callback(_) | Kind::Arm { .. } | Kind::Read { .. } => {
                unreachable!("non-value operand")
            }
            Kind::Checked(op) if matches!(e.ty, Type::U64 | Type::I64) => {
                self.expr(&e.args[0])?;
                self.expr(&e.args[1])?;
                self.ops
                    .push(Op::Convert(Conversion::Word64(op, e.ty == Type::I64)));
                return Ok(());
            }
            Kind::Checked(op) if e.ty == Type::I256 => {
                self.expr(&e.args[0])?;
                self.expr(&e.args[1])?;
                self.signed256(op);
                return Ok(());
            }
            Kind::Checked(op) if matches!(e.ty, Type::U128 | Type::U256) => {
                if e.ty == Type::U128 && self.pack_unsigned(e)? {
                    return Ok(());
                }
                if e.ty == Type::U128 {
                    return self.wide_op(e, op, false);
                }
                for arg in &e.args {
                    self.expr(arg)?;
                }
                self.host(match op {
                    Arithmetic::Add => "u256_add",
                    Arithmetic::Sub => "u256_sub",
                    Arithmetic::Mul => "u256_mul",
                    Arithmetic::Div => "u256_div",
                    Arithmetic::Rem => "u256_rem_euclid",
                });
                return Ok(());
            }
            Kind::Checked(op) if e.ty == Type::I128 => {
                return self.wide_op(e, op, true);
            }
            Kind::Checked(op) if e.ty == Type::I32 => {
                // Sign-extend before arithmetic so MIN / -1 is checked just
                // like other results outside the representable i32 range.
                for arg in &e.args {
                    self.expr(arg)?;
                    self.seq([I::I64Const(32), I::I64ShrS]);
                }
                let result = self.slot();
                self.seq([
                    op.wasm(true),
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
            Kind::Checked(op) => return self.tagged32(op, &e.args),
            Kind::Default | Kind::Require(_) => {
                self.read_data(e, false)?;
            }
            _ => return self.data_expr(e),
        }
        Ok(())
    }
    /// Checked u32 arithmetic on Vals: the value is in the high word and the
    /// low word is the tag 4, so most operations need no unpacking.
    fn tagged32(&mut self, op: Arithmetic, a: &[Expr]) -> Result<()> {
        self.expr(&a[0])?;
        match (op, a[1].u32_literal()) {
            // A zero divisor must trap; the checked path does.
            (Arithmetic::Rem, Some(n)) if n.is_power_of_two() => {
                self.seq([I::I64Const((i64::from(n) - 1) << 32 | 4), I::I64And]);
                return Ok(());
            }
            (Arithmetic::Div, Some(n)) if n.is_power_of_two() => {
                self.seq([I::I64Const(32 + i64::from(n.trailing_zeros())), I::I64ShrU]);
                self.seq([I::I64Const(32), I::I64Shl, I::I64Const(4), I::I64Or]);
                return Ok(());
            }
            (Arithmetic::Mul, _) => {
                self.seq([I::I64Const(32), I::I64ShrU]);
                self.expr(&a[1])?;
                self.seq([I::I64Const(32), I::I64ShrU]);
                self.finish_product();
                return Ok(());
            }
            _ => {}
        }
        let left = matches!(op, Arithmetic::Add | Arithmetic::Sub).then(|| {
            let slot = self.slot();
            self.push(I::LocalTee(slot));
            slot
        });
        // Clear the right operand's tag: y ^ 4 is exactly its value << 32.
        match a[1].u32_literal() {
            Some(n) => self.push(I::I64Const(i64::from(n) << 32)),
            None => {
                self.expr(&a[1])?;
                self.seq([I::I64Const(4), I::I64Xor]);
            }
        }
        match op {
            // x = u * 2^32 + 4 keeps its tag modulo a multiple of 2^32.
            Arithmetic::Rem => self.push(I::I64RemU),
            Arithmetic::Div => self.seq([
                I::I64DivU,
                I::I64Const(32),
                I::I64Shl,
                I::I64Const(4),
                I::I64Or,
            ]),
            Arithmetic::Add | Arithmetic::Sub => {
                let result = self.slot();
                let (operate, wrapped) = if op == Arithmetic::Add {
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
            Arithmetic::Mul => unreachable!("handled above"),
        }
        Ok(())
    }

    /// A checked 128-bit operation. In code that a loop can reach, try the
    /// immediate case before paying for a call.
    fn wide_op(&mut self, e: &Expr, op: Arithmetic, signed: bool) -> Result<()> {
        for arg in &e.args {
            self.expr(arg)?;
        }
        // Outside loops share the signed limb code. Even in loops, quotient
        // and remainder come from the same long division.
        let ops = if signed {
            &self.arithmetic.signed
        } else {
            &self.arithmetic.unsigned
        };
        let helper = if signed && !self.arithmetic.signed_in_loop && ops.len() > 1 {
            Conversion::NativeSigned
        } else if matches!(op, Arithmetic::Div | Arithmetic::Rem)
            && ops.contains(&Arithmetic::Div)
            && ops.contains(&Arithmetic::Rem)
        {
            Conversion::Divide(signed)
        } else {
            Conversion::Native(op, signed)
        };
        let call = |lower: &mut Self| {
            if !matches!(helper, Conversion::Native(..)) {
                lower.push(I::I64Const(op as i64));
            }
            lower.ops.push(Op::Convert(helper));
        };
        // A small constant needs only one operand tested. Skip a product's
        // zero and a zero divisor, which must fail as before.
        if self.hot
            && let Some(Op::Wasm(I::I64Const(v))) = self.ops.last()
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
        use crate::ir::Kind;
        use StmtKind::*;
        // A read can leave its key for the immediately following renewal.
        // Still lower both statements so a failing TTL ends the branch.
        let mut renewal_key = None;
        let mut body = body.iter().peekable();
        while let Some(s) = body.next() {
            match &s.kind {
                If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    self.branch(condition, None, else_body.is_some(), |this, yes| {
                        let locals = this.locals.clone();
                        this.block(
                            if yes {
                                then_body
                            } else {
                                else_body.as_ref().unwrap()
                            },
                            true,
                        )?;
                        this.locals = locals;
                        Ok(())
                    })?;
                }
                Do(value) | Discard(value) => {
                    self.expr(value)?;
                    self.push(I::Drop);
                }
                Check { condition, error } => {
                    self.expr(condition)?;
                    self.seq([I::I64Eqz, I::If(BlockType::Empty)]);
                    self.fail(error)?;
                    self.push(I::End);
                    if condition.kind == Kind::Literal(Literal::Bool(false)) {
                        *self.fields_here() = None;
                    }
                }
                Emit { args, .. } => {
                    let (payload, topics) = args.split_last().unwrap();
                    self.vector_of(topics)?;
                    self.expr(payload)?;
                    self.host("contract_event");
                    self.push(I::Drop);
                }
                Delete { target, keys } => {
                    self.key(&target.slot, keys)?;
                    self.push(I::I64Const(target.slot.class as i64));
                    self.host("del_contract_data");
                    self.push(I::Drop);
                }
                Extend { target, keys, ttl } => self.extend(
                    target.as_ref().map(|t| t.slot.as_ref()),
                    keys,
                    ttl,
                    renewal_key.take(),
                )?,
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
                Write {
                    target,
                    keys,
                    value,
                } => {
                    let st = &target.slot;
                    self.key(st, keys)?;
                    self.expr(value)?;
                    self.push(I::I64Const(st.class as i64));
                    self.host("put_contract_data");
                    self.push(I::Drop);
                }
                Let { value, .. } => {
                    if let Some(Extend {
                        target: Some(slot),
                        keys,
                        ..
                    }) = body.peek().map(|next| &next.kind)
                        && self.extends_read(value, slot, keys)
                    {
                        renewal_key = Some(self.read_data(value, true)?);
                    } else {
                        self.expr(value)?;
                    }
                    let i = self.slot();
                    self.locals.insert(LocalId(self.locals.len()), i);
                    self.push(I::LocalSet(i));
                    self.cache_read(value, i);
                }
                Return(value) => {
                    self.expr(value)?;
                    if nested {
                        self.push(I::Return);
                    }
                    return Ok(());
                }
            }
        }
        Ok(())
    }
    fn function(&mut self, f: &Func) -> Result<()> {
        for (idx, (_, t)) in f.params.iter().enumerate() {
            let i = idx as u32;
            self.locals.insert(LocalId(idx), i);
            if f.public {
                self.push(I::LocalGet(i));
                if self.choices.bulk_records && self.contract.record(t).is_some() {
                    self.validate(t);
                    self.unpack(t, data::Unpack::Parameter(i));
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
        Ok(())
    }

    fn finish(mut self, arity: u32) -> optimize::Body {
        self.push(I::End);
        optimize::Body {
            arity,
            ops: join_results(self.ops, &mut self.slots),
            slots: self.slots,
            cold: !self.hot,
        }
    }
}

/// Functions that a loop can execute, directly or through calls. A shared
/// helper costs 67 fuel per use, which only pays outside them.
fn hot_functions(c: &Contract) -> BTreeSet<FuncId> {
    fn visit(e: &Expr, looped: &mut Vec<FuncId>, called: &mut Vec<FuncId>) {
        match e.kind {
            crate::ir::Kind::Callback(id) => looped.push(id),
            crate::ir::Kind::LocalCall(id) => called.push(id),
            _ => {}
        }
        for a in &e.args {
            visit(a, looped, called);
        }
    }
    let mut hot = BTreeSet::new();
    let mut calls = vec![];
    let mut pending = vec![];
    for f in &c.functions {
        let mut called = vec![];
        for e in f.expressions() {
            visit(e, &mut pending, &mut called);
        }
        calls.push(called);
    }
    while let Some(id) = pending.pop() {
        if hot.insert(id) {
            pending.extend(&calls[id.0]);
        }
    }
    hot
}

/// Internal functions that proof rules call directly: policy predicates and
/// the methods they guard. Each keeps a function of its own, first in the
/// module and in this order.
pub(crate) fn pinned(c: &Contract) -> Vec<usize> {
    let mut ids = BTreeSet::new();
    for guard in c
        .boundaries
        .values()
        .flatten()
        .filter_map(|(_, rule)| rule.as_ref())
    {
        ids.extend([guard.method.0, guard.predicate.0]);
    }
    ids.into_iter()
        .filter(|&i| !c.functions[i].public)
        .collect()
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
pub fn emit(ir: &crate::ir::Typed) -> Result<Vec<u8>> {
    let declared = &ir.contract;
    let (plan, inferred) = plan(declared)?;
    let mut choices = Choices {
        narrow: false,
        bulk_records: plan.record_params && !declared.local_records.is_empty(),
        cache_reads: false,
    };
    let (mut best, mut cost) = settle(declared, &plan, choices, u64::MAX)?.unwrap();
    let mut contract = declared;
    // Reading and building local records is far cheaper too, so only
    // reject them when they bring in memory or imports.
    if let Some(trial) = &inferred
        && let Some((module, other)) = settle(trial, &plan, choices, cost)?
    {
        (best, cost, contract) = (module, other, trial);
    }
    if plan.record_params {
        choices.bulk_records ^= true;
        if let Some((module, other)) = settle(contract, &plan, choices, cost.saturating_sub(1))? {
            (best, cost) = (module, other);
        } else {
            choices.bulk_records ^= true;
        }
    }
    if plan.arithmetic.narrow_unsigned {
        choices.narrow = true;
        // Only bulk lowering uses the alternate unsigned conversion.
        if let Some((module, _)) = arrange(contract, &plan, choices, true, cost.saturating_sub(1))?
        {
            best = module;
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
    /// Reuse host writes to scratch only outside the prover's supported modules.
    cache_reads: bool,
}

/// Build aggregates in linear memory or in steps, whichever is cheaper. Try
/// both at once, since emission takes most of the compile time.
/// None if both cost more than `limit`.
fn settle(
    c: &Contract,
    plan: &Plan,
    choices: Choices,
    limit: u64,
) -> Result<Option<(Vec<u8>, u64)>> {
    let (bulk, steps) = std::thread::scope(|scope| {
        let steps = scope.spawn(|| arrange(c, plan, choices, false, limit));
        let bulk = arrange(c, plan, choices, true, limit);
        (bulk, steps.join().unwrap())
    });
    Ok(match (bulk?, steps) {
        (Some(bulk), Ok(Some(steps))) if steps.1 < bulk.1 => Some(steps),
        // Prefer bulk when they cost the same or only it compiles.
        (Some(bulk), _) => Some(bulk),
        (None, steps) => steps?,
    })
}

/// Repeat emission until the memory layout it assumes is the one it needs.
fn arrange(
    c: &Contract,
    plan: &Plan,
    mut choices: Choices,
    bulk: bool,
    mut limit: u64,
) -> Result<Option<(Vec<u8>, u64)>> {
    let mut layout = Memory::default();
    let mut best = None;
    loop {
        // Addresses depend on how much scratch lowering needs. Its size only
        // depends on the program, so the second pass at each setting agrees.
        match emit_module(c, plan, bulk, choices, layout, limit)? {
            Emitted::Module(module, cost, blocked) => {
                // Retain the existing release cost search for vector-search
                // contracts independently of the installed verification model.
                if choices.cache_reads && !blocked {
                    return Ok(best);
                }
                best = Some((module, cost));
                if choices.cache_reads
                    || !blocked
                    || !c.storage.values().any(|s| c.record(&s.ty).is_some())
                {
                    return Ok(best);
                }
                choices.cache_reads = true;
                limit = cost.saturating_sub(1);
            }
            Emitted::TooCostly => return Ok(best),
            Emitted::Needs(memory) => layout = memory,
        }
    }
}

enum Emitted {
    Module(Vec<u8>, u64, bool),
    /// Costs more than the limit.
    TooCostly,
    /// Assumed the wrong layout; needs this one.
    Needs(Memory),
}

/// Shared by all memory layouts and local-record choices for a contract.
struct Plan {
    specs: Vec<u8>,
    arithmetic: Operations,
    hot: BTreeSet<FuncId>,
    record_params: bool,
    exact_records: BTreeSet<String>,
    records: BTreeMap<String, usize>,
}

fn plan(c: &Contract) -> Result<(Plan, Option<Contract>)> {
    fn collect<'a>(
        e: &'a Expr,
        hot: bool,
        ops: &mut Operations,
        constructors: &mut BTreeMap<&'a str, usize>,
        records: &mut BTreeMap<String, usize>,
        identities: &mut Vec<&'a Type>,
    ) {
        use crate::ir::{Kind, Op as B};
        match e.kind {
            Kind::Compare(_) | Kind::Builtin(B::In) => identities.push(&e.args[0].ty),
            Kind::Builtin(B::IndexOf | B::Put | B::Erase | B::LookupOr) => {
                identities.push(&e.args[1].ty)
            }
            Kind::Construct if let Type::Named(name) = &e.ty => {
                *constructors.entry(name).or_default() += 1;
            }
            Kind::Builtin(crate::ir::Op::NarrowU128) => ops.narrow_unsigned = true,
            Kind::Checked(op) if matches!(e.ty, Type::I128 | Type::U128) => {
                let wide = if e.ty.is_signed() {
                    ops.signed_in_loop |= hot;
                    &mut ops.signed
                } else {
                    &mut ops.unsigned
                };
                if !wide.contains(&op) {
                    wide.push(op);
                }
            }
            Kind::Builtin(crate::ir::Op::Fold)
                if e.args[0].ty == Type::Bytes
                    && let Type::Named(name) = &e.ty =>
            {
                records.insert(name.clone(), 0);
            }
            _ => {}
        }
        for arg in &e.args {
            collect(arg, hot, ops, constructors, records, identities);
        }
    }
    let mut arithmetic = Operations::default();
    let mut constructors = BTreeMap::new();
    let mut records = BTreeMap::new();
    let mut specs = spec::definitions(c)?;
    let mut record_params = false;
    let mut identities: Vec<_> = c.storage.values().flat_map(|s| &s.indices).collect();
    let hot = hot_functions(c);
    for (index, f) in c.functions.iter().enumerate() {
        if f.public {
            specs.extend(spec::function(c, f)?);
            record_params |= f.params.iter().any(|(_, t)| c.record(t).is_some());
        }
        let looped = hot.contains(&FuncId(index));
        for expr in f.expressions() {
            collect(
                expr,
                looped,
                &mut arithmetic,
                &mut constructors,
                &mut records,
                &mut identities,
            );
        }
    }
    records.retain(|name, _| {
        c.records
            .get(name)
            .is_some_and(|fields| (4..=32).contains(&fields.len()))
            && constructors.get(name.as_str()).is_some_and(|&n| n >= 3)
    });
    // Host comparison and key lookup observe the entire encoded value.
    // Propagate that requirement through named types, including recursive
    // schemas. Every validation path must agree about the same record.
    let mut exact_records = BTreeSet::new();
    while let Some(ty) = identities.pop() {
        identities.extend(ty.children());
        if let Some(name) = ty.name()
            && exact_records.insert(name.to_owned())
        {
            if let Some(fields) = c.record(ty) {
                identities.extend(fields.iter().map(|(_, t)| t));
            } else if let Some(schema) = c.schema(ty) {
                identities.extend(schema.types());
            }
        }
    }
    let plan = Plan {
        exact_records,
        specs,
        arithmetic,
        hot,
        record_params,
        records,
    };
    let inferred = crate::ir::infer_local(c, |name| constructors.contains_key(name));
    Ok((plan, inferred))
}

#[test]
fn local_record_alternative_requires_a_constructed_local() {
    let inferred = |method: &str| {
        let src = format!(
            "contract C {{
            struct Inner {{ n: u32 }}
            struct Outer {{ inner: Inner }}
            struct Unused {{ x: u32 }}
            {method}
        }}"
        );
        let source = crate::syntax::parse(&src, std::path::Path::new(".")).unwrap();
        let ir = crate::ir::check(source).unwrap();
        plan(&ir.contract).unwrap().1
    };
    assert!(inferred("pub fn noop() {}").is_none());
    assert!(inferred("pub fn wire() -> Inner { return Inner(n: 3) }").is_none());
    let trial = inferred("pub fn number() -> u32 { return Inner(n: 3).n }").unwrap();
    assert!(trial.local_records.contains("Inner"));
    assert!(trial.local_records.contains("Outer"));
}

/// Emit with the memory layout found by an earlier pass.
fn emit_module(
    c: &Contract,
    plan: &Plan,
    bulk: bool,
    choices: Choices,
    layout: Memory,
    limit: u64,
) -> Result<Emitted> {
    let arithmetic = &plan.arithmetic;
    let mut literals = Literals::default();
    let mut memory = Memory {
        scratch: 0,
        buffers: layout.scratch,
        ..layout
    };
    // Byte folds often retain the same parser state for many iterations.
    // Keep the last constructed accumulator and its fields in WASM memory.
    let mut records = plan.records.clone();
    // Keep literal offsets stable across lowering choices. A map handle
    // is never zero, so each cache starts out empty.
    for (name, offset) in &mut records {
        *offset = memory.buffers.next_multiple_of(8);
        memory.buffers = *offset + (c.records[name].len() + 1) * 8;
    }
    let record_defs: Vec<(&String, &Vec<(String, Type)>)> = c.records.iter().collect();
    let mut bodies = vec![];
    let mut validators = Vec::new();
    // Each body borrows the same module buffers but starts with fresh locals.
    macro_rules! lower {
        ($arity:expr, $hot:expr) => {
            Lower {
                contract: c,
                exact_records: &plan.exact_records,
                validators: &mut validators,
                bulk,
                locals: BTreeMap::new(),
                slots: $arity,
                ops: vec![],
                literals: &mut literals,
                memory: &mut memory,
                records: &records,
                record_defs: &record_defs,
                arithmetic,
                hot: $hot,
                choices,
                fields: BTreeMap::new(),
                initialized: vec![Some(BTreeSet::new())],
            }
        };
    }
    for (index, f) in c.functions.iter().enumerate() {
        let arity = f.params.len() as u32;
        let mut lower = lower!(arity, plan.hot.contains(&FuncId(index)));
        lower.function(f)?;
        bodies.push(lower.finish(arity));
    }
    // Each validator may enqueue further types. Emit each shape once, even
    // when several entry points share a deeply nested record. Validators
    // run on every entry and storage read, so keep their checks inline.
    while let Some(ty) = validators.get(bodies.len() - c.functions.len()).cloned() {
        let mut lower = lower!(1, true);
        lower.argument_body(&ty);
        bodies.push(lower.finish(1));
    }
    let mut uses = BTreeMap::<Conversion, usize>::new();
    let mut ordered = vec![];
    for op in bodies.iter().flat_map(|body| &body.ops) {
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
            let (name, _) = record_defs[index];
            !c.local_records.contains(name)
        }
        _ => false,
    };
    // An aggregate built in one place stores its values there.
    let single = |kind| placed(kind) && uses[&kind] == 1;
    let mut finish = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    for kind in ordered {
        let arity = match kind {
            Conversion::Word64(..) | Conversion::SymbolCmp | Conversion::Native(..) => 2,
            Conversion::Product => 4,
            Conversion::NativeSigned | Conversion::Divide(_) => 3,
            Conversion::Record(index) => record_defs[index].1.len() as u32,
            Conversion::Key(n) => n,
            _ => 1,
        };
        let mut lower = lower!(arity, true);
        if single(kind) {
            for _ in 0..arity {
                lower.push(I::I64Store(word_at(0)));
            }
            lower.aggregate_call(kind);
            debug_assert_eq!(lower.slots, arity);
            finish.insert(kind, lower.ops);
            continue;
        }
        helpers.insert(kind, bodies.len() as u32);
        match kind {
            Conversion::Native(op, signed) => lower.native_op(&[op], signed),
            Conversion::Divide(signed) => {
                lower.native_op(&[Arithmetic::Div, Arithmetic::Rem], signed)
            }
            Conversion::NativeSigned => lower.native_signed(&arithmetic.signed),
            Conversion::Word64(op, signed) => lower.word64(op, signed),
            Conversion::SymbolCmp => lower.symbol_cmp(),
            Conversion::Product => lower.fixed(),
            Conversion::Record(index) if !placed(kind) => {
                let (name, fields) = record_defs[index];
                lower.record(name, fields);
            }
            Conversion::Key(_) | Conversion::Record(_) => {
                debug_assert!(arity <= 32);
                lower.aggregate_body(kind);
            }
            _ => lower.convert(kind),
        }
        bodies.push(lower.finish(arity));
    }
    memory.buffers -= layout.scratch;
    memory.literals = memory.scratch + memory.buffers.next_multiple_of(8);
    if (memory.scratch, memory.literals) != (layout.scratch, layout.literals) {
        return Ok(Emitted::Needs(memory));
    }
    let mut resolved = vec![];
    for body in &mut bodies {
        for op in body.ops.drain(..) {
            match op {
                Op::Place(kind, address) if finish.contains_key(&kind) => {
                    resolved.push(Op::Wasm(I::I32Const(address as i32)));
                }
                Op::Place(..) => {}
                Op::Convert(kind) => match helpers.get(&kind) {
                    Some(&index) => resolved.push(Op::LocalCall(index)),
                    None => resolved.extend(finish[&kind].iter().cloned()),
                },
                op => resolved.push(op),
            }
        }
        std::mem::swap(&mut body.ops, &mut resolved);
    }
    let mut program = optimize::Program {
        bodies,
        literals: layout.literals,
        pinned: pinned(c),
        exports: c
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.public)
            .map(|(i, f)| (f.name.clone(), i))
            .collect(),
    };
    program.simplify(arithmetic);
    let hosts = program.hosts();
    let has_data = !literals.data.is_empty();
    let memory_bytes = layout.literals + literals.data.len();
    // Only surviving allocations use the arena cursor. A declaration alone
    // must not add mutable state to a contract or its proof harness.
    let arena = program
        .bodies
        .iter()
        .flat_map(|b| &b.ops)
        .any(|op| matches!(op, Op::Wasm(I::GlobalGet(0) | I::GlobalSet(0))));
    // The host resolves the memory even for an empty range.
    let needs_memory =
        arena || memory_bytes > 0 || hosts.iter().any(|n| n.ends_with("linear_memory"));
    // What the host charges for every invocation, whatever it runs, and an
    // estimate of about 1,000 for each host call an average export makes.
    let linker = usize::from(c.sdk_linker);
    let exported = program.exports.len() + linker + usize::from(needs_memory);
    let mut fixed = 6_476 * hosts.len() + 2_321 * exported;
    if needs_memory {
        fixed += 8_626 + 180 * usize::from(has_data);
    }
    let cost = |calls: u64, bodies: usize| {
        calls
            .saturating_mul(1_000)
            .saturating_add((fixed + 59 * (bodies + linker)) as u64)
    };
    // Compacting takes most of the time and only adds functions.
    if cost(program.fewest_calls(), program.bodies.len()) > limit {
        return Ok(Emitted::TooCostly);
    }
    program.compact();
    let cost = cost(program.typical_calls(), program.bodies.len());
    if cost > limit {
        return Ok(Emitted::TooCostly);
    }
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut functions = FunctionSection::new();
    let mut exports = ExportSection::new();
    let mut code = CodeSection::new();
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
    for body in &program.bodies {
        for op in &body.ops {
            if let Op::Host(n) = op {
                let index = ids.len() as u32;
                if let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(*n) {
                    let (module, name, arity) = crate::abi::import(n).ok_or_else(|| {
                        (
                            0,
                            format!(
                                "host function {n} unavailable on protocol {}",
                                crate::PROTOCOL
                            ),
                        )
                    })?;
                    imports.import(module, name, EntityType::Function(signature(arity)));
                    entry.insert(index);
                }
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
        for op in ops {
            body.instruction(&match op {
                Op::Wasm(i) => i,
                Op::LocalCall(i) => I::Call(base + i),
                Op::Host(n) => I::Call(ids[n]),
                Op::ArithDomain | Op::Convert(_) | Op::Place(..) | Op::Exit(_) => {
                    unreachable!("resolved by optimization")
                }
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
    if needs_memory {
        let mut section = MemorySection::new();
        section.memory(MemoryType {
            minimum: memory_bytes.div_ceil(WASM_PAGE_BYTES).max(1) as u64,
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
        module.section(DataSection::new().active(0, &start, literals.data));
    }
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: meta::XDR.as_slice().into(),
    });
    module.section(&CustomSection {
        name: "contractspecv0".into(),
        data: plan.specs.as_slice().into(),
    });
    let blocked = ids.contains_key("vec_first_index_of");
    Ok(Emitted::Module(module.finish(), cost, blocked))
}
