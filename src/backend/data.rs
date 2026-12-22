use super::*;

pub(super) enum Unpack {
    Explicit,
    Validator,
    Parameter(u32),
}

impl Lower<'_> {
    // Leaf helpers receive fully evaluated arguments, so nested constructors
    // cannot overwrite pending values. Records need sorted keys; storage
    // vectors keep their arguments in source order.
    pub(super) fn store_args(
        &mut self,
        cache: Option<usize>,
        params: impl ExactSizeIterator<Item = usize>,
    ) {
        if cache.is_none() {
            *self.scratch = (*self.scratch).max(params.len() * 8);
        }
        for (i, param) in params.enumerate() {
            match cache {
                Some(pos) => self.push(I::I32Const((pos + 8 + i * 8) as i32)),
                None => self.ops.push(Op::Scratch(i * 8)),
            }
            self.seq([
                I::LocalGet(param as u32),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
            ]);
        }
    }
    pub(super) fn unpack(&mut self, fields: &[(String, String)], mode: Unpack) {
        let mut sorted = fields.iter().collect::<Vec<_>>();
        sorted.sort();
        let mut keys = Vec::new();
        for (name, _) in &sorted {
            let offset = self
                .literals
                .windows(name.len())
                .position(|v| v == name.as_bytes())
                .unwrap_or_else(|| {
                    let pos = self.literals.len();
                    self.literals.extend_from_slice(name.as_bytes());
                    pos
                });
            keys.extend_from_slice(&(offset as u32).to_le_bytes());
            keys.extend_from_slice(&(name.len() as u32).to_le_bytes());
        }
        let symbols = self.literals.len();
        self.literals.extend(keys);
        *self.scratch = (*self.scratch).max(fields.len() * 8);
        self.push(I::LocalGet(match mode {
            Unpack::Parameter(i) => i,
            _ => 0,
        }));
        self.push(I::I64Const(((symbols as i64) << 32) | 4));
        self.ops.push(Op::ScratchVal(0));
        self.push(I::I64Const(((fields.len() as i64) << 32) | 4));
        self.host(if self.protocol >= 28 || matches!(mode, Unpack::Explicit) {
            "sparse_map_unpack_to_linear_memory"
        } else {
            "map_unpack_to_linear_memory"
        });
        if !matches!(mode, Unpack::Explicit) {
            // Nested validators share scratch memory. Read all siblings
            // onto the WASM stack before calling any of them.
            for i in (0..sorted.len()).rev() {
                self.scratch_field(i);
            }
            for (field, ty) in sorted {
                // A sparse missing key is void. A direct projection must
                // still perform map_get when void is a valid field value.
                if let Unpack::Parameter(source) = mode
                    && !matches!(ty.as_str(), "Unit" | "Val")
                    && crate::ir::option_inner(ty).is_none()
                {
                    let saved = self.slot();
                    self.push(I::LocalTee(saved));
                    self.fields
                        .insert((source, field.clone()), (saved, self.depth));
                }
                self.validate_argument(ty);
            }
        } else {
            for (i, (_, ty)) in sorted.iter().enumerate() {
                self.scratch_field(i);
                self.validate(ty);
            }
        }
    }
    pub(super) fn scratch_field(&mut self, i: usize) {
        self.ops.push(Op::Scratch(i * 8));
        self.push(I::I64Load(MemArg {
            offset: 0,
            align: 3,
            target: MemArgTarget::Memory(0),
            ordering: None,
        }));
    }
    // Build large records in one host call instead of copying a growing
    // immutable map for every field.
    pub(super) fn record(&mut self, name: &str, fields: &[(String, String)]) {
        if self.contract.local_records.contains(name) {
            // Immutable allocations live until this invocation returns. The
            // next-free pointer starts after the literals and scratch buffers.
            // One page suffices for any single constructor (<=32 fields).
            let size = (fields.len() * 8) as i32;
            self.seq([
                I::GlobalGet(0),
                I::I64ExtendI32U,
                I::GlobalGet(0),
                I::I32Const(size),
                I::I32Add,
                I::GlobalSet(0),
                I::GlobalGet(0),
                I::I32Const(size),
                I::I32LtU,
            ]);
            self.trap_if();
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
        let mut keys = Vec::new();
        for (_, (name, _)) in &sorted {
            keys.extend_from_slice(&(self.literals.len() as u32).to_le_bytes());
            keys.extend_from_slice(&(name.len() as u32).to_le_bytes());
            self.literals.extend_from_slice(name.as_bytes());
        }
        let symbols = self.literals.len();
        self.literals.extend(keys);
        self.store_args(cache, sorted.into_iter().map(|(param, _)| param));
        self.push(I::I64Const(((symbols as i64) << 32) | 4));
        match cache {
            Some(pos) => self.push(I::I64Const((((pos + 8) as i64) << 32) | 4)),
            None => self.ops.push(Op::ScratchVal(0)),
        }
        self.push(I::I64Const(((fields.len() as i64) << 32) | 4));
        self.host("map_new_from_linear_memory");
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
    pub(super) fn compare(&mut self, t: &str, op: &str) {
        let signed = match op {
            "==" => I::I64Eq,
            "!=" => I::I64Ne,
            "<" => I::I64LtS,
            ">" => I::I64GtS,
            "<=" => I::I64LeS,
            _ => I::I64GeS,
        };
        if t == "i32" {
            self.push(signed);
            return;
        }
        if matches!(t, "u32" | "bool" | "Unit")
            || matches!(self.contract.schemas.get(t), Some(Schema::Numeric(_)))
        {
            self.push(match op {
                "<" => I::I64LtU,
                ">" => I::I64GtU,
                "<=" => I::I64LeU,
                ">=" => I::I64GeU,
                _ => signed,
            });
            return;
        }
        let mixed = t.starts_with("Option<")
            || matches!(
                t,
                "Val" | "Symbol" | "i128" | "i64" | "u128" | "u64" | "u256" | "i256"
            );
        if mixed {
            // An immediate RHS (often 0i128) needs neither a spill nor an
            // object test. Only one branch executes the re-emitted constant.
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
                I::I64Eqz,
                I::If(BlockType::Result(ValType::I32)),
                I::LocalGet(l),
                rhs.clone(),
            ]);
            if t == "Symbol" && !matches!(op, "==" | "!=") {
                self.ops.push(Op::Convert(Conversion::SymbolCmp));
                self.seq([I::I64Const(0), signed.clone()]);
            } else {
                self.push(match (t, op) {
                    ("u64" | "u128" | "u256", "<") => I::I64LtU,
                    ("u64" | "u128" | "u256", ">") => I::I64GtU,
                    ("u64" | "u128" | "u256", "<=") => I::I64LeU,
                    ("u64" | "u128" | "u256", ">=") => I::I64GeU,
                    _ => signed.clone(),
                });
            }
            self.seq([I::Else, I::LocalGet(l), rhs]);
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
            *self.scratch = (*self.scratch).max(8);
            self.ops.push(Op::Scratch(0));
            self.expr(arg)?;
            self.push(I::I64Store(MemArg {
                offset: 0,
                align: 3,
                target: MemArgTarget::Memory(0),
                ordering: None,
            }));
            self.literal_args(text);
            self.ops.push(Op::ScratchVal(0));
            self.push(I::I64Const((1 << 32) | 4));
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
        let offset = if text.is_empty() {
            if self.literals.is_empty() {
                self.literals.push(0);
            }
            0
        } else {
            self.literals
                .windows(text.len())
                .position(|v| v == text.as_bytes())
                .unwrap_or_else(|| {
                    let offset = self.literals.len();
                    self.literals.extend(text.as_bytes());
                    offset
                })
        };
        for n in [offset, text.len()] {
            self.push(I::I64Const(((n as i64) << 32) | 4))
        }
    }
    pub(super) fn tags(&mut self, a: i64, b: i64) {
        if a == b {
            self.seq([I::I64Const(255), I::I64And, I::I64Const(a), I::I64Ne]);
            return;
        }
        let slot = self.slot();
        self.seq([
            I::I64Const(255),
            I::I64And,
            I::LocalTee(slot),
            I::I64Const(a),
            I::I64Ne,
            I::LocalGet(slot),
            I::I64Const(b),
            I::I64Ne,
            I::I32And,
        ]);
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
    pub(super) fn data_stmt(&mut self, s: &Stmt, key: Option<u32>) -> Result<()> {
        let a = &s.args;
        if s.op == "check" {
            self.expr(&a[0])?;
            self.seq([I::I64Eqz, I::If(BlockType::Empty)]);
            self.fail(&s.name, s.at)?;
            self.push(I::End);
            return Ok(());
        }
        match s.op.as_str() {
            "emit" => {
                let (payload, topics) = a.split_last().unwrap();
                self.host("vec_new");
                for topic in topics {
                    self.expr(topic)?;
                    self.host("vec_push_back");
                }
                self.expr(payload)?;
                self.host("contract_event");
            }
            "delete" => {
                self.key(&s.name, a)?;
                self.push(I::I64Const(self.contract.storage[&s.name].class));
                self.host("del_contract_data");
            }
            "extend" => {
                use crate::ir::Kind;
                let (args, ttl) = a.split_at(a.len() - 2);
                let host = if s.name == "instance" && args.is_empty() {
                    "extend_current_contract_instance_and_code_ttl"
                } else {
                    if let Some(slot) = key {
                        self.push(I::LocalGet(slot));
                    } else {
                        self.key(&s.name, args)?;
                    }
                    let st = &self.contract.storage[&s.name];
                    self.push(I::I64Const(st.class));
                    "extend_contract_data_ttl"
                };
                // The host takes threshold first. A literal or local can be
                // loaded out of order; otherwise preserve source evaluation.
                let (target, threshold) = (&ttl[0], &ttl[1]);
                let same_field = target.kind() == Kind::Field
                    && threshold.kind() == Kind::Field
                    && target.op == threshold.op
                    && matches!((&target.args[..], &threshold.args[..]), ([a], [b])
                        if a.kind() == Kind::Value && b.kind() == Kind::Value && a.op == b.op);
                if target.kind() == Kind::Value || threshold.kind() == Kind::Value || same_field {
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
            }
            _ => unreachable!(),
        }
        self.push(I::Drop);
        Ok(())
    }
    pub(super) fn data_expr(&mut self, e: &Expr) -> Result<bool> {
        let a = &e.args;
        let op = e.op.as_str();
        match op {
            _ if op.starts_with('\'') => {
                self.symbol(&op[1..op.len() - 1]);
            }
            _ if op.starts_with('"') => {
                self.literal(&op[1..op.len() - 1], "string_new_from_linear_memory");
            }
            "!" => {
                self.expr(&a[0])?;
                self.seq([I::I64Eqz, I::I64ExtendI32U]);
            }
            "if:" | "&&" | "||" => {
                self.expr(&a[0])?;
                self.seq([I::I32WrapI64, I::If(BlockType::Result(I64))]);
                if op == "||" {
                    self.push(I::I64Const(1));
                } else {
                    self.expr(&a[1])?
                };
                self.push(I::Else);
                if op == "&&" {
                    self.push(I::I64Const(0))
                } else {
                    self.expr(a.last().unwrap())?
                }
                self.push(I::End);
                return Ok(true);
            }
            "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                self.expr(&a[0])?;
                self.expr(&a[1])?;
                self.compare(a[0].ty(), op);
                self.push(I::I64ExtendI32U);
            }
            "match:" => {
                // A nonescaping receipt needs neither a host vector nor symbol allocation.
                let direct =
                    a[0].kind() == crate::ir::Kind::TryCall && a[0].ty().as_str() == "Outcome";
                let t = a[0].ty().as_str();
                if direct {
                    self.invoke(&a[0], true)?
                } else {
                    self.expr(&a[0])?
                };
                let variants = self.contract.variants(t).unwrap();
                let tag = self.slot();
                let union = if let Some(Schema::Union(cases)) = self.contract.schemas.get(t) {
                    let value = self.slot();
                    self.push(I::LocalTee(value));
                    Some((value, cases))
                } else {
                    None
                };
                let optional = crate::ir::option_inner(t).is_some();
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
                        if let Some(binding) = arm.args.get(1) {
                            self.locals.insert(binding.op.clone(), tag);
                        }
                    } else if let Some(cases) = numeric {
                        let number = cases.iter().find(|(name, _)| *name == arm.op).unwrap().1;
                        self.seq([I::I64Const(((number as i64) << 32) | 4), I::I64Eq]);
                    } else if direct {
                        let index = variants.iter().position(|name| name == &arm.op).unwrap();
                        self.seq([I::I64Const(index as i64), I::I64Eq]);
                    } else {
                        self.symbol(&arm.op);
                        self.compare("Symbol", "==");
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
                            if let Some(binding) = arm.args.get(i + 1) {
                                let slot = self.slot();
                                self.push(I::LocalTee(slot));
                                self.locals.insert(binding.op.clone(), slot);
                            }
                            self.validate(field);
                        }
                    }
                    self.expr(&arm.args[0])?;
                    for binding in &arm.args[1..] {
                        self.locals.remove(&binding.op);
                    }
                    self.push(I::Else);
                }
                self.push(I::Unreachable);
                for _ in &a[1..] {
                    self.push(I::End)
                }
                return Ok(true);
            }
            _ if op.starts_with('.') => {
                let field = &op[1..];
                let base = &a[0];
                if e.kind() == crate::ir::Kind::Variant {
                    if let Some(Schema::Union(_)) = self.contract.schemas.get(&base.op) {
                        self.host("vec_new");
                        self.symbol(field);
                        self.host("vec_push_back");
                        for value in &a[1..] {
                            self.expr(value)?;
                            self.host("vec_push_back");
                        }
                        return Ok(true);
                    }
                    if let Some(Schema::Numeric(variants)) = self.contract.schemas.get(&base.op) {
                        let (_, value) = variants.iter().find(|(n, _)| n == field).unwrap();
                        self.push(I::I64Const((i64::from(*value) << 32) | 4));
                        return Ok(true);
                    }
                    self.host("vec_new");
                    self.symbol(field);
                    self.host("vec_push_back");
                    return Ok(true);
                }
                self.expr(base)?;
                let record = base.ty().as_str();
                if self.contract.local_records.contains(record) {
                    let index = self.contract.records[record]
                        .iter()
                        .position(|(n, _)| n == field)
                        .unwrap();
                    self.seq([
                        I::I32WrapI64,
                        I::I64Load(MemArg {
                            offset: (index * 8) as u64,
                            align: 3,
                            target: MemArgTarget::Memory(0),
                            ordering: None,
                        }),
                    ]);
                    return Ok(true);
                }
                let t = e.ty();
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
                    return Ok(true);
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
                self.validate(t);
                self.push(I::LocalGet(slot));
                if let Some(key) = source {
                    self.fields.insert(key, (slot, self.depth));
                }
                return Ok(true);
            }
            _ if op.starts_with('@') && self.contract.records.contains_key(&op[1..]) => {
                let fields = &self.contract.records[&op[1..]];
                let frequent =
                    fields.len() >= 4 && self.arithmetic.get(op).is_some_and(|&n| n >= 3);
                if self.contract.local_records.contains(&op[1..])
                    || (1..=32).contains(&fields.len())
                        && !op.starts_with("@$event_")
                        && (frequent || self.bulk_records)
                {
                    for arg in a {
                        self.expr(arg)?;
                    }
                    let index = self
                        .contract
                        .records
                        .keys()
                        .position(|name| name == &op[1..])
                        .unwrap();
                    self.ops.push(Op::Convert(Conversion::Record(index)));
                    return Ok(true);
                }
                self.host("map_new");
                for ((field, t), arg) in fields.iter().zip(a) {
                    // SDK event maps omit void values. Evaluate the expression
                    // exactly once, even when the field is omitted.
                    if op.starts_with("@$event_")
                        && (matches!(t.as_str(), "Unit" | "Val") || t.starts_with("Option<"))
                    {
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
            _ => return Ok(false),
        };
        Ok(true)
    }
}
