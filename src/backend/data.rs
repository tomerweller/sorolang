use super::*;

pub(super) enum Unpack {
    Validator,
    Raw,
    Parameter(u32),
}

fn voidable(ty: &Type) -> bool {
    matches!(ty.as_str(), "Unit" | "Val") || matches!(ty.shape, Shape::Optional(_))
}
fn omits_void(name: &str, fields: &[(String, Type)]) -> bool {
    name.starts_with("$event_") && fields.iter().any(|(_, t)| voidable(t))
}

/// A condition on local values: at most one comparison, no host call, no trap.
fn cheap(e: &Expr) -> bool {
    use crate::ir::Kind;
    match e.kind {
        Kind::Literal | Kind::Local(_) => true,
        Kind::Compare(_) => {
            matches!(e.args[0].ty.as_str(), "u32" | "i32" | "bool")
                && e.args.iter().all(Expr::is_atom)
        }
        Kind::Logic(Logic::Not) => cheap(&e.args[0]),
        _ => false,
    }
}

impl Lower<'_> {
    /// Zero-initialized memory that outlives a single host call.
    pub(super) fn buffer(&mut self, size: usize) -> usize {
        let start = self.memory.buffers.next_multiple_of(8);
        self.memory.buffers = start + size;
        start
    }
    /// The shared buffer at address zero. Contents never survive a call.
    pub(super) fn scratch(&mut self, words: usize) {
        self.memory.scratch = self.memory.scratch.max(words * 8);
    }
    fn word(&mut self, address: usize, store: bool) {
        let place = MemArg {
            offset: address as u64,
            align: 3,
            target: MemArgTarget::Memory(0),
            ordering: None,
        };
        self.push(if store {
            I::I64Store(place)
        } else {
            I::I64Load(place)
        });
    }
    /// Where the host reads each argument of an aggregate, in source order.
    /// Records need sorted keys; vectors keep their order.
    fn places(&self, kind: Conversion) -> Vec<usize> {
        match kind {
            Conversion::Key(n) => (0..n as usize).map(|i| i * 8).collect(),
            Conversion::Record(index) => {
                let (name, fields) = self.contract.records.iter().nth(index).unwrap();
                let base = self.records.get(name).map_or(0, |cache| cache + 8);
                fields
                    .iter()
                    .map(|(f, _)| base + 8 * fields.iter().filter(|(g, _)| g < f).count())
                    .collect()
            }
            _ => unreachable!(),
        }
    }
    /// Build a host aggregate from expressions, evaluated in source order.
    ///
    /// Each value waits on the operand stack above its address, so a nested
    /// aggregate or call can use the same buffer. The stores all happen last.
    /// A shape that repeats moves them to a shared function instead, which
    /// discards the addresses; see `emit_module`.
    pub(super) fn aggregate(
        &mut self,
        kind: Conversion,
        mut item: impl FnMut(&mut Self, usize) -> Result<()>,
    ) -> Result<()> {
        for (i, address) in self.places(kind).into_iter().enumerate() {
            self.ops.push(Op::Place(kind, address));
            item(self, i)?;
        }
        self.ops.push(Op::Convert(kind));
        Ok(())
    }
    /// The shared form of an aggregate, with its values as parameters.
    pub(super) fn aggregate_body(&mut self, kind: Conversion) {
        for (i, address) in self.places(kind).into_iter().enumerate() {
            self.seq([I::I32Const(address as i32), I::LocalGet(i as u32)]);
            self.word(0, true);
        }
        self.aggregate_call(kind);
    }
    pub(super) fn aggregate_call(&mut self, kind: Conversion) {
        match kind {
            Conversion::Key(n) => {
                self.scratch(n as usize);
                self.seq([builtins::val(0), builtins::val(n as usize)]);
                self.host("vec_new_from_linear_memory");
            }
            Conversion::Record(index) => {
                let (name, fields) = self.contract.records.iter().nth(index).unwrap();
                self.record(name, fields);
            }
            _ => unreachable!(),
        }
    }
    // Static bytes, shared with any earlier literal that contains them.
    pub(super) fn intern(&mut self, data: &[u8]) -> usize {
        if data.is_empty() {
            return 0;
        }
        let start = self.memory.literals;
        self.literals[start..]
            .windows(data.len())
            .position(|v| v == data)
            .map(|i| start + i)
            .unwrap_or_else(|| {
                self.literals.extend_from_slice(data);
                self.literals.len() - data.len()
            })
    }
    // The host reads map keys as (address, length) pairs in symbol order.
    fn key_table(&mut self, sorted: &[&(String, Type)]) -> I<'static> {
        let mut table = Vec::new();
        for (name, _) in sorted {
            let offset = self.intern(name.as_bytes());
            table.extend_from_slice(&(offset as u32).to_le_bytes());
            table.extend_from_slice(&(name.len() as u32).to_le_bytes());
        }
        builtins::val(self.intern(&table))
    }
    /// Build a host vector from values pushed by `item`, evaluated in order.
    pub(super) fn vector(
        &mut self,
        n: usize,
        mut item: impl FnMut(&mut Self, usize) -> Result<()>,
    ) -> Result<()> {
        if self.bulk && n <= 32 {
            return self.aggregate(Conversion::Key(n as u32), item);
        }
        self.host("vec_new");
        for i in 0..n {
            item(self, i)?;
            self.host("vec_push_back");
        }
        Ok(())
    }
    fn variant(&mut self, name: &str, payload: &[Expr]) -> Result<()> {
        self.vector(1 + payload.len(), |lower, i| {
            if i > 0 {
                return lower.expr(&payload[i - 1]);
            }
            lower.symbol(name);
            Ok(())
        })?;
        Ok(())
    }
    pub(super) fn vector_of(&mut self, items: &[Expr]) -> Result<()> {
        self.vector(items.len(), |lower, i| lower.expr(&items[i]))
    }
    pub(super) fn unpack(&mut self, fields: &[(String, Type)], mode: Unpack) {
        let mut sorted = fields.iter().collect::<Vec<_>>();
        sorted.sort();
        let keys = self.key_table(&sorted);
        self.scratch(fields.len());
        self.push(I::LocalGet(match mode {
            Unpack::Parameter(i) => i,
            _ => 0,
        }));
        self.seq([keys, builtins::val(0)]);
        self.push(I::I64Const(((fields.len() as i64) << 32) | 4));
        self.host(if self.protocol >= 28 {
            "sparse_map_unpack_to_linear_memory"
        } else {
            "map_unpack_to_linear_memory"
        });
        if matches!(mode, Unpack::Raw) {
            return;
        }
        // Nested validators share scratch memory. Read all siblings
        // onto the WASM stack before calling any of them.
        for i in (0..sorted.len()).rev() {
            self.scratch_field(i);
        }
        for (field, ty) in sorted {
            // A sparse missing key is void. A direct projection must
            // still perform map_get when void is a valid field value.
            if let Unpack::Parameter(source) = mode
                && !voidable(ty)
            {
                let saved = self.slot();
                self.push(I::LocalTee(saved));
                self.fields
                    .insert((source, field.clone()), (saved, self.depth));
            }
            self.validate_argument(ty);
        }
    }
    pub(super) fn scratch_field(&mut self, i: usize) {
        self.push(I::I32Const(0));
        self.word(i * 8, false);
    }
    // Build large records in one host call instead of copying a growing
    // immutable map for every field.
    pub(super) fn record(&mut self, name: &str, fields: &[(String, Type)]) {
        if self.contract.local_records.contains(name) {
            // Immutable allocations live until this invocation returns. The
            // next-free pointer starts after all static memory. One page
            // suffices for any single constructor (<=32 fields). If memory
            // cannot grow, the stores below trap, so the pointer never wraps.
            let size = (fields.len() * 8) as i32;
            self.seq([
                I::GlobalGet(0),
                I::I64ExtendI32U,
                I::GlobalGet(0),
                I::I32Const(size),
                I::I32Add,
                I::GlobalSet(0),
            ]);
            self.seq([
                I::GlobalGet(0),
                I::I32Const(1),
                I::I32Sub,
                I::I32Const(16),
                I::I32ShrU,
                I::MemorySize(0),
                I::I32GeU,
                I::If(BlockType::Empty),
                I::I32Const(1),
                I::MemoryGrow(0),
                I::Drop,
                I::End,
            ]);
            for i in 0..fields.len() {
                self.seq([
                    I::GlobalGet(0),
                    I::I32Const(size),
                    I::I32Sub,
                    I::LocalGet(i as u32),
                    I::I64Store(MemArg {
                        offset: (i * 8) as u64,
                        align: 3,
                        target: MemArgTarget::Memory(0),
                        ordering: None,
                    }),
                ]);
            }
            return;
        }
        let cache = self.records.get(name).copied();
        let mut sorted = fields.iter().enumerate().collect::<Vec<_>>();
        sorted.sort_by_key(|(_, (name, _))| name);
        let keys = self.key_table(&sorted.iter().map(|(_, f)| *f).collect::<Vec<_>>());
        self.scratch(fields.len());
        // An omitted field that sorts last only shortens the map. Branch, so
        // that proofs see a constant length on each path.
        let last = sorted.len() - 1;
        if omits_void(name, fields)
            && cache.is_none()
            && sorted[..last].iter().all(|(_, (_, t))| !voidable(t))
        {
            self.scratch_field(last);
            self.seq([I::I64Const(2), I::I64Eq, I::If(BlockType::Result(I64))]);
            for (length, end) in [(last, I::Else), (last + 1, I::End)] {
                self.seq([keys.clone(), builtins::val(0), builtins::val(length)]);
                self.host("map_new_from_linear_memory");
                self.push(end);
            }
            return;
        }
        self.seq([keys, builtins::val(cache.map_or(0, |pos| pos + 8))]);
        self.push(I::I64Const(((fields.len() as i64) << 32) | 4));
        // SDK event maps omit void values. Every other record keeps them.
        self.host(if omits_void(name, fields) {
            "sparse_map_new_from_linear_memory"
        } else {
            "map_new_from_linear_memory"
        });
        if let Some(pos) = cache {
            let map = self.slot();
            self.seq([
                I::LocalSet(map),
                I::I32Const(pos as i32),
                I::LocalGet(map),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
                I::LocalGet(map),
            ]);
        }
    }
    // obj_cmp requires at least one host object. Small values compare inline.
    pub(super) fn compare(&mut self, ty: &Type, op: Comparison) {
        let t = ty.as_str();
        let signed = match op {
            Comparison::Eq => I::I64Eq,
            Comparison::Ne => I::I64Ne,
            Comparison::Lt => I::I64LtS,
            Comparison::Gt => I::I64GtS,
            Comparison::Le => I::I64LeS,
            Comparison::Ge => I::I64GeS,
        };
        if t == "i32" {
            self.push(signed);
            return;
        }
        if matches!(t, "u32" | "bool" | "Unit")
            || matches!(self.contract.schemas.get(t), Some(Schema::Numeric(_)))
        {
            self.push(match op {
                Comparison::Lt => I::I64LtU,
                Comparison::Gt => I::I64GtU,
                Comparison::Le => I::I64LeU,
                Comparison::Ge => I::I64GeU,
                _ => signed,
            });
            return;
        }
        let mixed = matches!(ty.shape, Shape::Optional(_))
            || matches!(
                t,
                "Val" | "Symbol" | "i128" | "i64" | "u128" | "u64" | "u256" | "i256"
            );
        // `obj_cmp` returns -1, 0 or 1. Adding it to the right operand gives a
        // word that relates to it as the values do, so one comparison serves
        // both cases without a join. No Val is close enough to wrap.
        let ordered = !matches!(op, Comparison::Eq | Comparison::Ne);
        let numeric = matches!(t, "i128" | "i64" | "u128" | "u64" | "u256" | "i256");
        if mixed && (numeric || !ordered) {
            let l = self.slot();
            let rhs = if let Some(Op::Wasm(I::I64Const(n))) = self.ops.last()
                && n & 64 == 0
            {
                let value = I::I64Const(*n);
                self.ops.pop();
                self.push(I::LocalTee(l));
                value
            } else {
                let r = self.slot();
                self.seq([I::LocalSet(r), I::LocalTee(l), I::LocalGet(r), I::I64Or]);
                I::LocalGet(r)
            };
            self.seq([
                I::I64Const(64),
                I::I64And,
                I::I32WrapI64,
                I::If(BlockType::Empty),
                I::LocalGet(l),
                rhs.clone(),
            ]);
            self.host(if t == "i128" {
                "obj_cmp:i128"
            } else {
                "obj_cmp"
            });
            self.seq([
                rhs.clone(),
                I::I64Add,
                I::LocalSet(l),
                I::End,
                I::LocalGet(l),
                rhs,
                match (t, op) {
                    ("u64" | "u128" | "u256", Comparison::Lt) => I::I64LtU,
                    ("u64" | "u128" | "u256", Comparison::Gt) => I::I64GtU,
                    ("u64" | "u128" | "u256", Comparison::Le) => I::I64LeU,
                    ("u64" | "u128" | "u256", Comparison::Ge) => I::I64GeU,
                    _ => signed,
                },
            ]);
            return;
        }
        // Only ordering two symbols is left. Small ones need their own order.
        if mixed {
            debug_assert_eq!(t, "Symbol");
            let (l, r) = (self.slot(), self.slot());
            self.seq([
                I::LocalSet(r),
                I::LocalTee(l),
                I::LocalGet(r),
                I::I64Or,
                I::I64Const(64),
                I::I64And,
                I::I64Eqz,
                I::If(BlockType::Result(ValType::I32)),
                I::LocalGet(l),
                I::LocalGet(r),
            ]);
            self.ops.push(Op::Convert(Conversion::SymbolCmp));
            self.seq([
                I::I64Const(0),
                signed.clone(),
                I::Else,
                I::LocalGet(l),
                I::LocalGet(r),
            ]);
        }
        self.host("obj_cmp");
        self.seq([I::I64Const(0), signed]);
        if mixed {
            self.push(I::End)
        }
    }
    // Compare two SymbolSmall values in ASCII lexicographical order, matching
    // Soroban's Symbol::cmp and obj_cmp.
    pub(super) fn symbol_cmp(&mut self) {
        let (cl, cr) = (self.slot(), self.slot());
        self.seq([
            I::LocalGet(0),
            I::LocalGet(1),
            I::I64Eq,
            I::If(BlockType::Result(I64)),
            I::I64Const(0),
            I::Else,
        ]);
        for slot in [0, 1] {
            self.seq([
                I::LocalGet(slot),
                I::I64Const(8),
                I::I64ShrU,
                I::LocalTee(slot),
                I::I64Const(0),
                I::I64Ne,
                I::If(BlockType::Empty),
                I::Loop(BlockType::Empty),
                I::LocalGet(slot),
                I::I64Const(63i64 << 48),
                I::I64And,
                I::I64Eqz,
                I::If(BlockType::Empty),
                I::LocalGet(slot),
                I::I64Const(6),
                I::I64Shl,
                I::LocalSet(slot),
                I::Br(1),
                I::End,
                I::End,
                I::End,
            ]);
        }
        self.seq([
            I::Block(BlockType::Result(I64)),
            I::Loop(BlockType::Empty),
            I::LocalGet(0),
            I::I64Const(48),
            I::I64ShrU,
            I::I64Const(63),
            I::I64And,
            I::LocalTee(cl),
            I::LocalGet(1),
            I::I64Const(48),
            I::I64ShrU,
            I::I64Const(63),
            I::I64And,
            I::LocalTee(cr),
            I::I64Ne,
            I::If(BlockType::Empty),
            I::I64Const(-1),
            I::I64Const(1),
        ]);
        // SymbolSmall codes: 0=end, 1='_', 2..11='0'..'9', 12..37='A'..'Z', 38..63='a'..'z'.
        // Map to ASCII rank: 0 -> 0, 2..37 -> c, 1 -> 38, 38..63 -> c + 1.
        for c in [cl, cr] {
            self.seq([
                I::I64Const(38),
                I::LocalGet(c),
                I::I64Const(1),
                I::I64Add,
                I::LocalGet(c),
                I::LocalGet(c),
                I::I64Const(38),
                I::I64GeU,
                I::Select,
                I::LocalGet(c),
                I::I64Const(1),
                I::I64Eq,
                I::Select,
            ]);
        }
        self.seq([
            I::I64LtU,
            I::Select,
            I::Br(2),
            I::End,
            I::LocalGet(0),
            I::I64Const(6),
            I::I64Shl,
            I::LocalSet(0),
            I::LocalGet(1),
            I::I64Const(6),
            I::I64Shl,
            I::LocalSet(1),
            I::Br(0),
            I::End,
            I::Unreachable,
            I::End,
            I::End,
        ]);
    }
    pub(super) fn diagnostic(&mut self, text: &str, value: Option<&Expr>) -> Result<()> {
        if let Some(arg) = value {
            // Only the address is live during evaluation. Nested calls can
            // reuse scratch until we store the final value for the host.
            self.scratch(1);
            self.push(I::I32Const(0));
            self.expr(arg)?;
            self.word(0, true);
            self.literal_args(text);
            self.seq([builtins::val(0), builtins::val(1)]);
        } else {
            self.literal_args(text);
            self.seq([I::I64Const(4), I::I64Const(4)]);
        }
        self.host("log_from_linear_memory");
        Ok(())
    }
    pub(super) fn literal(&mut self, text: &str, host: &'static str) {
        self.literal_args(text);
        self.host(host)
    }
    fn literal_args(&mut self, text: &str) {
        // Even an empty buffer needs an address inside linear memory.
        self.memory.required |= text.is_empty();
        let offset = self.intern(text.as_bytes());
        for n in [offset, text.len()] {
            self.push(I::I64Const(((n as i64) << 32) | 4))
        }
    }
    /// Leave nonzero unless a Val's tag is `a` or `b`. Every valid tag is
    /// below 79. A type's immediate and object tags differ by d, and
    /// `(tag - a) % d` is zero at exactly those two.
    pub(super) fn tags(&mut self, a: i64, b: i64) {
        self.seq([I::I64Const(255), I::I64And, I::I64Const(a)]);
        match b - a {
            0 => self.push(I::I64Ne),
            1 => self.seq([I::I64Sub, I::I64Const(1), I::I64GtU]),
            d => {
                debug_assert!(
                    (0..79)
                        .all(|t: i64| ((t - a) as u64).is_multiple_of(d as u64)
                            == (t == a || t == b))
                );
                self.seq([I::I64Sub, I::I64Const(d), I::I64RemU, I::I32WrapI64]);
            }
        }
    }
    pub(super) fn fail(&mut self, name: &str, at: usize) -> Result<()> {
        if name.starts_with('"') {
            self.diagnostic(&name[1..name.len() - 1], None)?;
            self.seq([I::Drop, I::Unreachable]);
            return Ok(());
        }
        if name == "trap" {
            self.push(I::Unreachable);
            return Ok(());
        }
        let code = self
            .contract
            .errors
            .get(name)
            .ok_or((at, format!("unknown error `{name}`")))?;
        let v: soroban_env_common::Val =
            soroban_env_common::Error::from_contract_error(*code).into();
        self.push(I::I64Const(v.get_payload() as i64));
        self.host("fail_with_error");
        self.push(I::Unreachable);
        Ok(())
    }
    pub(super) fn extend(
        &mut self,
        storage: Option<&Storage>,
        args: &[Expr],
        [target, threshold]: &[Expr; 2],
        key: Option<u32>,
    ) -> Result<()> {
        use crate::ir::Kind;
        let host = if let Some(st) = storage {
            if let Some(slot) = key {
                self.push(I::LocalGet(slot));
            } else {
                self.key(st, args)?;
            }
            self.push(I::I64Const(st.class as i64));
            "extend_contract_data_ttl"
        } else {
            "extend_current_contract_instance_and_code_ttl"
        };
        // The host takes threshold first. A literal or local can be
        // loaded out of order; otherwise preserve source evaluation.
        let same_field = matches!(target.kind, Kind::Field(_))
            && target.kind == threshold.kind
            && matches!((&target.args[..], &threshold.args[..]), ([a], [b])
                        if matches!(a.kind, Kind::Local(_)) && a.kind == b.kind);
        if target.is_atom() || threshold.is_atom() || same_field {
            self.expr(threshold)?;
            self.expr(target)?;
        } else {
            let slot = self.slot();
            self.expr(target)?;
            self.push(I::LocalSet(slot));
            self.expr(threshold)?;
            self.push(I::LocalGet(slot));
        }
        self.host(host);
        self.push(I::Drop);
        Ok(())
    }
    pub(super) fn data_expr(&mut self, e: &Expr) -> Result<()> {
        let a = &e.args;
        let op = e.op.as_str();
        use crate::ir::Kind;
        match e.kind {
            Kind::Literal if e.ty == "Symbol" => {
                self.symbol(&op[1..op.len() - 1]);
            }
            Kind::Literal if e.ty == "String" => {
                self.literal(&op[1..op.len() - 1], "string_new_from_linear_memory");
            }
            Kind::Logic(Logic::Not) => {
                self.expr(&a[0])?;
                self.seq([I::I64Eqz, I::I64ExtendI32U]);
            }
            // Both operands are 0 or 1. Evaluating a cheap second one costs
            // less than branching around it, and nothing can observe it.
            Kind::Logic(Logic::And | Logic::Or) if cheap(&a[1]) => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.push(if e.kind == Kind::Logic(Logic::And) {
                    I::I64And
                } else {
                    I::I64Or
                });
            }
            Kind::Branch | Kind::Logic(_) => {
                self.expr(&a[0])?;
                self.seq([I::I32WrapI64, I::If(BlockType::Result(I64))]);
                if e.kind == Kind::Logic(Logic::Or) {
                    self.push(I::I64Const(1));
                } else {
                    self.expr(&a[1])?
                };
                self.push(I::Else);
                if e.kind == Kind::Logic(Logic::And) {
                    self.push(I::I64Const(0))
                } else {
                    self.expr(a.last().unwrap())?
                }
                self.push(I::End);
                return Ok(());
            }
            Kind::Compare(op) => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.compare(&a[0].ty, op);
                self.push(I::I64ExtendI32U);
            }
            Kind::Match => {
                // A nonescaping receipt needs neither a host vector nor symbol allocation.
                let direct = matches!(a[0].kind, crate::ir::Kind::TryCall(_))
                    && a[0].ty.as_str() == "Outcome";
                let t = a[0].ty.as_str();
                if direct {
                    self.invoke(&a[0], true)?
                } else {
                    self.expr(&a[0])?
                };
                let variants = self.contract.variants(&a[0].ty).unwrap();
                let tag = self.slot();
                let union = if let Some(Schema::Union(cases)) = self.contract.schemas.get(t) {
                    let value = self.slot();
                    self.push(I::LocalTee(value));
                    Some((value, cases))
                } else {
                    None
                };
                let optional = matches!(a[0].ty.shape, Shape::Optional(_));
                let numeric = if let Some(Schema::Numeric(cases)) = self.contract.schemas.get(t) {
                    Some(cases)
                } else {
                    None
                };
                if !direct && !optional && numeric.is_none() {
                    if union.is_none() {
                        let value = self.slot();
                        self.push(I::LocalTee(value));
                        self.host("vec_len");
                        self.seq([I::I64Const((1 << 32) | 4), I::I64Ne]);
                        self.trap_if();
                        self.push(I::LocalGet(value));
                    }
                    self.push(I::I64Const(4));
                    self.host("vec_get");
                }
                self.push(I::LocalSet(tag));
                for arm in &a[1..] {
                    self.push(I::LocalGet(tag));
                    if optional {
                        self.seq([
                            I::I64Const(2),
                            if arm.op == "Some" { I::I64Ne } else { I::I64Eq },
                        ]);
                        if let Some(Kind::Binding(id)) = arm.args.get(1).map(|b| &b.kind) {
                            self.locals.insert(*id, tag);
                        }
                    } else if let Some(cases) = numeric {
                        let number = cases.iter().find(|(name, _)| *name == arm.op).unwrap().1;
                        self.seq([I::I64Const(((number as i64) << 32) | 4), I::I64Eq]);
                    } else if direct {
                        let index = variants.iter().position(|name| name == &arm.op).unwrap();
                        self.seq([I::I64Const(index as i64), I::I64Eq]);
                    } else {
                        self.symbol(&arm.op);
                        self.compare(&"Symbol".into(), Comparison::Eq);
                    }
                    self.push(I::If(BlockType::Result(I64)));
                    // A matching symbol alone must not select a privileged
                    // branch if the encoded case has the wrong payload.
                    if let Some((value, cases)) = union {
                        let (_, fields) = cases.iter().find(|(n, _)| n == &arm.op).unwrap();
                        self.push(I::LocalGet(value));
                        self.host("vec_len");
                        self.seq([I::I64Const(((1 + fields.len() as i64) << 32) | 4), I::I64Ne]);
                        self.trap_if();
                        for (i, field) in fields.iter().enumerate() {
                            self.seq([I::LocalGet(value), I::I64Const(((1 + i as i64) << 32) | 4)]);
                            self.host("vec_get");
                            if let Some(Kind::Binding(id)) = arm.args.get(i + 1).map(|b| &b.kind) {
                                let slot = self.slot();
                                self.push(I::LocalTee(slot));
                                self.locals.insert(*id, slot);
                            }
                            self.validate_argument(field);
                        }
                    }
                    self.expr(&arm.args[0])?;
                    for binding in &arm.args[1..] {
                        let Kind::Binding(id) = binding.kind else {
                            unreachable!()
                        };
                        self.locals.remove(&id);
                    }
                    self.push(I::Else);
                }
                self.push(I::Unreachable);
                for _ in &a[1..] {
                    self.push(I::End)
                }
                return Ok(());
            }
            Kind::Variant => {
                let field = &op[1..];
                let base = &a[0];
                if let Some(Schema::Union(_)) = self.contract.schemas.get(base.ty.as_str()) {
                    return self.variant(field, &a[1..]);
                }
                if let Some(Schema::Numeric(variants)) = self.contract.schemas.get(base.ty.as_str())
                {
                    let (_, value) = variants.iter().find(|(n, _)| n == field).unwrap();
                    self.push(I::I64Const((i64::from(*value) << 32) | 4));
                    return Ok(());
                }
                return self.variant(field, &[]);
            }
            Kind::Field(index) => {
                let base = &a[0];
                self.expr(base)?;
                let record = base.ty.as_str();
                let field = self.contract.records[record][index].0.as_str();
                if self.contract.local_records.contains(record) {
                    self.seq([
                        I::I32WrapI64,
                        I::I64Load(MemArg {
                            offset: (index * 8) as u64,
                            align: 3,
                            target: MemArgTarget::Memory(0),
                            ordering: None,
                        }),
                    ]);
                    return Ok(());
                }
                let source = match self.ops.last() {
                    Some(Op::Wasm(I::LocalGet(index)))
                        if self.locals.values().any(|i| i == index)
                            || self.fields.values().any(|(i, _)| i == index) =>
                    {
                        Some((*index, field.to_owned()))
                    }
                    _ => None,
                };
                if let Some(key) = &source
                    && let Some(&(cached, _)) = self.fields.get(key)
                {
                    self.ops.pop();
                    self.push(I::LocalGet(cached));
                    return Ok(());
                }
                let cache = self.records.get(record).copied();
                if let Some(pos) = cache {
                    let map = self.slot();
                    let index = self.contract.records[record]
                        .iter()
                        .filter(|(f, _)| f.as_str() < field)
                        .count();
                    let load = I::I64Load(MemArg {
                        offset: 0,
                        align: 3,
                        target: MemArgTarget::Memory(0),
                        ordering: None,
                    });
                    self.seq([
                        I::LocalTee(map),
                        I::I32Const(pos as i32),
                        load.clone(),
                        I::I64Eq,
                        I::If(BlockType::Result(I64)),
                        I::I32Const((pos + 8 * (index + 1)) as i32),
                        load,
                        I::Else,
                        I::LocalGet(map),
                    ]);
                }
                self.symbol(field);
                self.host("map_get");
                if cache.is_some() {
                    self.push(I::End);
                }
                let slot = self.slot();
                self.push(I::LocalTee(slot));
                if let Some(key) = source {
                    self.fields.insert(key, (slot, self.depth));
                }
                return Ok(());
            }
            Kind::Construct
                if matches!(e.ty.shape, crate::ir::Shape::Tuple(_))
                    || matches!(
                        self.contract.schemas.get(e.ty.as_str()),
                        Some(Schema::Tuple(_))
                    ) =>
            {
                self.vector_of(a)?
            }
            Kind::Construct => {
                let record = e.ty.as_str();
                let fields = &self.contract.records[record];
                let sparse = "sparse_map_new_from_linear_memory";
                if self.contract.local_records.contains(record)
                    || self.bulk
                        && (1..=32).contains(&fields.len())
                        && (!omits_void(record, fields)
                            || crate::abi::available(sparse, self.protocol))
                {
                    let index = self
                        .contract
                        .records
                        .keys()
                        .position(|name| name == record)
                        .unwrap();
                    let kind = Conversion::Record(index);
                    if self.contract.local_records.contains(record) {
                        for arg in a {
                            self.expr(arg)?;
                        }
                        self.ops.push(Op::Convert(kind));
                    } else {
                        self.aggregate(kind, |lower, i| lower.expr(&a[i]))?;
                    }
                    return Ok(());
                }
                self.host("map_new");
                for ((field, t), arg) in fields.iter().zip(a) {
                    // SDK event maps omit void values. Evaluate the expression
                    // exactly once, even when the field is omitted.
                    if record.starts_with("$event_") && voidable(t) {
                        let map = self.slot();
                        let value = self.slot();
                        self.push(I::LocalSet(map));
                        self.expr(arg)?;
                        self.seq([
                            I::LocalTee(value),
                            I::I64Const(2),
                            I::I64Ne,
                            I::If(BlockType::Result(I64)),
                            I::LocalGet(map),
                        ]);
                        self.symbol(field);
                        self.push(I::LocalGet(value));
                        self.host("map_put");
                        self.seq([I::Else, I::LocalGet(map), I::End]);
                        continue;
                    }
                    self.symbol(field);
                    self.expr(arg)?;
                    self.host("map_put");
                }
            }
            _ => unreachable!("unexpected checked expression: {:?}", e.kind),
        };
        Ok(())
    }
}
