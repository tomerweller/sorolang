//! Low-level WASM builder for Certora verification rules, storage reads,
//! parameter encoding, and value decoding.
use super::{Imports, ValSort, is_int_sort, read_cache_key, val_sort};
use crate::{
    certora::{RULE_DATA_BASE, RULE_KEY_CAPACITY, RULE_SCRATCH, SMALL_I128_BOUND},
    ir::{Contract, Expr, Kind, Literal, Stmt, Type},
    spec::Term,
    syntax::{StmtKind, Storage, StorageKey},
};
use soroban_env_common::Symbol;
use std::collections::{BTreeMap, BTreeSet};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, MemArgTarget, ValType};

pub(super) type ReadKey = (String, Vec<Term>, Option<Term>);
pub(super) type ReadSlot = (u32, Option<u32>, ValSort);

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ReadMode {
    /// Before the first scenario call, storage is a typed symbolic input.
    PreState,
    /// After a call, validate values written by the contract.
    PostState,
    /// Invariant proofs snapshot both arms before evaluating a predicate.
    InvariantPre,
    /// An explicit invariant must preserve every assumed i128 bound.
    InvariantPost,
}

impl ReadMode {
    pub(super) fn snapshot(self, old: bool) -> bool {
        old || matches!(self, Self::InvariantPre | Self::InvariantPost)
    }

    pub(super) fn assume_valid(self, old: bool) -> bool {
        old || matches!(self, Self::PreState | Self::InvariantPre)
    }
}

fn symbol_small(s: &str) -> Option<i64> {
    let sym = Symbol::try_from_small_str(s).ok()?;
    let val: soroban_env_common::Val = sym.into();
    Some(val.get_payload() as i64)
}

pub(in crate::certora) struct RuleBuilder<'a> {
    pub(super) contract: &'a Contract,
    pub(super) imp: &'a Imports,
    rule_data: &'a mut Vec<u8>,
    rule_symbols: &'a mut BTreeMap<String, usize>,
    params: Vec<ValType>,
    locals: Vec<ValType>,
    pub(super) ops: Vec<I<'static>>,
    /// Encoded Soroban `Val` local (i64) for each named contract parameter.
    pub(super) param_vals: BTreeMap<String, (u32, Type)>,
    pub(super) call_results: BTreeSet<u32>,
    /// One snapshot per state, keyed by `(field, keys, default)`.
    pub(super) snapshots: BTreeMap<ReadKey, ReadSlot>,
    pub(super) old_presence: BTreeMap<ReadKey, u32>,
    pub(super) old_addresses: BTreeMap<(String, String), (u32, u32)>,
    /// Pre-state cached `unchanged` probes `(has_local, val_local, key_local_opt)`.
    pub(super) old_unchanged: Vec<(String, Option<u32>, u32, u32)>,
    pub(super) result_local: Option<(u32, Type)>,
    /// Accumulated `i32` (0/1) flag for internal checks (post-state tag checks,
    /// bare storage presence, and integer overflow checks) folded into each
    /// top-level claim's single `CERTORA_assert_c`.
    pub(super) checks_ok: Option<u32>,
    pub(super) checks_dirty: bool,
    pub(super) reads: ReadMode,
    pub(super) needs_memory: bool,
}

impl<'a> RuleBuilder<'a> {
    pub(super) fn new(
        contract: &'a Contract,
        imp: &'a Imports,
        rule_data: &'a mut Vec<u8>,
        rule_symbols: &'a mut BTreeMap<String, usize>,
    ) -> Self {
        Self {
            contract,
            imp,
            rule_data,
            rule_symbols,
            params: vec![],
            locals: vec![],
            ops: vec![],
            param_vals: BTreeMap::new(),
            call_results: BTreeSet::new(),
            snapshots: BTreeMap::new(),
            old_presence: BTreeMap::new(),
            old_addresses: BTreeMap::new(),
            old_unchanged: vec![],
            result_local: None,
            checks_ok: None,
            checks_dirty: false,
            reads: ReadMode::PostState,
            needs_memory: false,
        }
    }

    pub(super) fn add_param(&mut self, ty: ValType) -> u32 {
        assert!(self.locals.is_empty(), "params must be added before locals");
        let idx = self.params.len() as u32;
        self.params.push(ty);
        idx
    }

    pub(super) fn local(&mut self, ty: ValType) -> u32 {
        let idx = (self.params.len() + self.locals.len()) as u32;
        self.locals.push(ty);
        idx
    }

    pub(super) fn emit(&mut self, i: I<'static>) {
        self.ops.push(i);
    }

    pub(super) fn seq(&mut self, is: &[I<'static>]) {
        self.ops.extend(is.iter().cloned());
    }

    pub(super) fn assume_i32(&mut self) {
        self.emit(I::Call(self.imp.assume_fn));
    }

    pub(super) fn assert_i32(&mut self) {
        self.emit(I::Call(self.imp.assert_fn));
    }

    /// Initialize internal check accumulation before evaluating a top-level
    /// claim or invariant term so all tag/presence/overflow checks fold into
    /// a single assertion or assumption.
    pub(super) fn begin_checks(&mut self) {
        let ok = match self.checks_ok {
            Some(local) => local,
            None => {
                let local = self.local(ValType::I32);
                self.checks_ok = Some(local);
                local
            }
        };
        self.seq(&[I::I32Const(1), I::LocalSet(ok)]);
        self.checks_dirty = false;
    }

    /// Fold an `i32` (0/1) internal soundness check on top of the stack into
    /// `checks_ok` without emitting an extra `CERTORA_assert_c`.
    pub(super) fn record_check(&mut self) {
        let ok = self
            .checks_ok
            .expect("begin_checks must be called before eval_term");
        self.checks_dirty = true;
        self.seq(&[I::LocalGet(ok), I::I32And, I::LocalSet(ok)]);
    }

    /// Assert the `i32` claim condition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    pub(super) fn assert_claim_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assert_i32();
    }

    /// Assume the `i32` precondition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    pub(super) fn assume_with_checks_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assume_i32();
    }

    /// Encode a rule parameter into a canonical Soroban `Val` local and emit
    /// its validity assumptions.
    pub(super) fn bind_param(&mut self, name: &str, ty: &Type, raw_param: u32) -> Option<u32> {
        let val = self.local(ValType::I64);
        match ty {
            Type::U32 => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(4),
                    I::I64Or,
                    I::LocalSet(val),
                ]);
            }
            Type::I32 => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(5),
                    I::I64Or,
                    I::LocalSet(val),
                ]);
            }
            Type::Bool => {
                self.seq(&[I::LocalGet(raw_param), I::I32Const(1), I::I32LeU]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::I64ExtendI32U, I::LocalSet(val)]);
            }
            Type::Address | Type::MuxedAddress => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                if *ty == Type::MuxedAddress {
                    self.seq(&[
                        I::LocalGet(raw_param),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(78),
                        I::I64Eq,
                        I::I32Or,
                    ]);
                }
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            Type::Bytes | Type::Fixed(32) => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(72),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            Type::String => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(73),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            Type::Symbol => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(14),
                    I::I64Eq,
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(74),
                    I::I64Eq,
                    I::I32Or,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            Type::I128 => {
                self.small_i128(raw_param, Self::assume_i32);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            Type::U64 | Type::I64 => {
                self.assume_integer_tag(ty, raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            _ => return None,
        }
        self.param_vals.insert(name.into(), (val, ty.clone()));
        Some(val)
    }

    // Both immediate and object encodings occur on the real Soroban host.
    fn assume_integer_tag(&mut self, ty: &Type, local: u32) {
        let (small, object) = if *ty == Type::U64 { (6, 64) } else { (7, 65) };
        for tag in [small, object] {
            self.seq(&[
                I::LocalGet(local),
                I::I64Const(255),
                I::I64And,
                I::I64Const(tag),
                I::I64Eq,
            ]);
        }
        self.emit(I::I32Or);
        self.assume_i32();
    }

    fn small_i128(&mut self, local: u32, check: fn(&mut Self)) {
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(255),
            I::I64And,
            I::I64Const(11),
            I::I64Eq,
        ]);
        check(self);
        for (limit, cmp) in [
            (-SMALL_I128_BOUND, I::I64GeS),
            (SMALL_I128_BOUND, I::I64LeS),
        ] {
            self.seq(&[
                I::LocalGet(local),
                I::I64Const(8),
                I::I64ShrS,
                I::I64Const(limit),
                cmp,
            ]);
            check(self);
        }
    }

    fn emit_assume_stored_valid(&mut self, ty: &Type, local: u32) -> bool {
        match ty {
            Type::U32 => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(4), I::I32Eq]);
                self.assume_i32();
            }
            Type::I32 => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(5), I::I32Eq]);
                self.assume_i32();
            }
            Type::Bool => {
                self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]);
                self.assume_i32();
            }
            Type::Address => {
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                self.assume_i32();
            }
            Type::I128 => {
                self.small_i128(local, Self::assume_i32);
            }
            Type::U64 | Type::I64 => {
                self.assume_integer_tag(ty, local);
            }
            _ => return false,
        }
        true
    }

    fn emit_symbol(&mut self, text: &str) -> Option<()> {
        if let Some(sym) = symbol_small(text) {
            self.emit(I::I64Const(sym));
            return Some(());
        }
        if text.len() > 32 {
            return None;
        }
        self.needs_memory = true;
        let pos = if let Some(&existing) = self.rule_symbols.get(text) {
            existing
        } else {
            let max_bytes = (RULE_SCRATCH - RULE_DATA_BASE) as usize;
            if self.rule_data.len() + text.len() > max_bytes {
                return None;
            }
            let pos = RULE_DATA_BASE as usize + self.rule_data.len();
            self.rule_data.extend_from_slice(text.as_bytes());
            self.rule_symbols.insert(text.into(), pos);
            pos
        };
        self.seq(&[
            I::I64Const(((pos as i64) << 32) | 4),
            I::I64Const(((text.len() as i64) << 32) | 4),
            I::Call(self.imp.sym_from_mem_fn),
        ]);
        Some(())
    }

    /// Independently construct a Soroban storage key `Val` from `Storage` metadata
    /// and evaluated key `Val` locals.
    pub(super) fn emit_storage_key(&mut self, st: &Storage, key_locals: &[u32]) -> Option<u32> {
        let key_val = self.local(ValType::I64);
        if st.indices.len() != key_locals.len() {
            return None;
        }
        let tag = match &st.key {
            StorageKey::String(_) => return None,
            StorageKey::Bare(_) => {
                let &[k] = key_locals else { return None };
                self.seq(&[I::LocalGet(k), I::LocalSet(key_val)]);
                return Some(key_val);
            }
            StorageKey::U32(value) => {
                self.seq(&[
                    I::I64Const((i64::from(*value) << 32) | 4),
                    I::LocalSet(key_val),
                ]);
                return Some(key_val);
            }
            StorageKey::ImplicitSymbol(s) | StorageKey::Symbol(s) => {
                self.emit_symbol(s)?;
                self.emit(I::LocalSet(key_val));
                return Some(key_val);
            }
            StorageKey::WrappedAddress => None,
            StorageKey::Singleton(s) | StorageKey::Tagged(s) => Some(s),
        };
        let prefix = usize::from(tag.is_some());
        let arity = key_locals.len() + prefix;
        if arity > RULE_KEY_CAPACITY {
            return None;
        }
        self.needs_memory = true;
        let store = I::I64Store(MemArg {
            offset: 0,
            align: 3,
            target: MemArgTarget::Memory(0),
            ordering: None,
        });
        if let Some(tag) = tag {
            self.emit(I::I32Const(RULE_SCRATCH));
            self.emit_symbol(tag)?;
            self.emit(store.clone());
        }
        for (i, &kl) in key_locals.iter().enumerate() {
            self.seq(&[
                I::I32Const(RULE_SCRATCH + ((i + prefix) * 8) as i32),
                I::LocalGet(kl),
                store.clone(),
            ]);
        }
        self.seq(&[
            I::I64Const(((RULE_SCRATCH as i64) << 32) | 4),
            I::I64Const(((arity as i64) << 32) | 4),
            I::Call(self.imp.vec_from_mem_fn),
            I::LocalSet(key_val),
        ]);
        Some(key_val)
    }

    /// Read a storage slot into `(has_local: i32, val_local: i64)`.
    /// If `assume_valid` is true (pre-state), assumes the stored value has a valid
    /// tag for `st.ty` when present.
    pub(super) fn emit_read_storage(
        &mut self,
        field: &str,
        key_locals: &[u32],
        default_val: Option<i64>,
        assume_valid: bool,
    ) -> Option<(u32, u32)> {
        let st = self.contract.storage.get(field)?;
        let key = self.emit_storage_key(st, key_locals)?;
        let has = self.local(ValType::I32);
        let val = self.local(ValType::I64);
        self.seq(&[
            I::LocalGet(key),
            I::I64Const(st.class as i64),
            I::Call(self.imp.has_data_fn),
            I::I32WrapI64,
            I::LocalTee(has),
            I::If(BlockType::Empty),
            I::LocalGet(key),
            I::I64Const(st.class as i64),
            I::Call(self.imp.get_data_fn),
            I::LocalSet(val),
        ]);
        if assume_valid && !self.emit_assume_stored_valid(&st.ty, val) {
            return None;
        }
        if self.reads == ReadMode::InvariantPost && st.ty == Type::I128 {
            self.small_i128(val, Self::record_check);
        }
        if let Some(def) = default_val {
            self.seq(&[I::Else, I::I64Const(def), I::LocalSet(val)]);
        }
        self.emit(I::End);
        Some((has, val))
    }

    pub(in crate::certora) fn encode_literal_val(lit: &str, sort: ValSort) -> Option<i64> {
        Self::literal_word(&match sort {
            ValSort::Bool => Literal::Bool(lit.parse().ok()?),
            ValSort::U32 => Literal::U32(lit.parse().ok()?),
            ValSort::I32 => Literal::I32(lit.parse().ok()?),
            ValSort::U64 => Literal::U64(lit.parse().ok()?),
            ValSort::I64 => Literal::I64(lit.parse().ok()?),
            ValSort::I128 => Literal::I128(lit.parse().ok()?),
            ValSort::Address => return None,
        })
    }

    fn literal_word(lit: &Literal) -> Option<i64> {
        let domain = -SMALL_I128_BOUND..=SMALL_I128_BOUND;
        match *lit {
            Literal::Bool(_)
            | Literal::U32(_)
            | Literal::I32(_)
            | Literal::U64(_)
            | Literal::I64(_) => (),
            Literal::I128(n) if domain.contains(&i64::try_from(n).ok()?) => (),
            _ => return None,
        }
        crate::backend::immediate(lit)
    }

    pub(super) fn storage_indices(&mut self, st: &Storage, keys: &[Term]) -> Option<Vec<u32>> {
        if keys.len() != st.indices.len() {
            return None;
        }
        keys.iter()
            .zip(&st.indices)
            .map(|(key, ty)| {
                if let Term::Literal(lit) = key {
                    // Encode the declared ledger key, not the mathematical
                    // integer representation used by spec comparisons.
                    let word = Self::encode_literal_val(lit, val_sort(ty)?)?;
                    let local = self.local(ValType::I64);
                    self.seq(&[I::I64Const(word), I::LocalSet(local)]);
                    Some(local)
                } else {
                    self.eval_key_val(key)
                }
            })
            .collect()
    }

    // The host model starts with arbitrary storage. A constructor success
    // witness must not be supplied by a pre-existing entry. Follow typed
    // helper calls, carrying the original tagged arguments and literals
    // through aliases, and fail closed on any unresolvable storage read key.
    pub(super) fn fresh_constructor(&mut self, args: &[u32]) -> Option<()> {
        #[derive(Clone, Ord, PartialOrd, Eq, PartialEq)]
        enum SlotArg {
            Local(u32),
            Literal(i64),
        }

        type Actuals = Vec<Option<SlotArg>>;
        fn block<'a>(
            body: &'a [Stmt],
            mut env: Actuals,
            pending: &mut Vec<(usize, Actuals)>,
            slots: &mut BTreeSet<(&'a str, Vec<SlotArg>)>,
        ) -> Option<()> {
            for stmt in body {
                // Only parameters and statement bindings in this arm are
                // in scope. Expression-local slots start past the end of env.
                let resolve = |e: &Expr| -> Option<SlotArg> {
                    match e.kind {
                        Kind::Local(id) => env.get(id.0)?.clone(),
                        Kind::Literal(ref lit) => {
                            RuleBuilder::literal_word(lit).map(SlotArg::Literal)
                        }
                        _ => None,
                    }
                };
                let mut exprs: Vec<_> = stmt.expressions().collect();
                while let Some(e) = exprs.pop() {
                    exprs.extend(&e.args);
                    match e.kind {
                        Kind::Read { ref name, .. } => {
                            let field = name.as_str();
                            slots.insert((
                                field,
                                e.args.iter().map(resolve).collect::<Option<Vec<_>>>()?,
                            ));
                        }
                        Kind::LocalCall(id) | Kind::Callback(id) => {
                            pending.push((id.0, e.args.iter().map(resolve).collect()))
                        }
                        _ => {}
                    }
                }
                if let StmtKind::Extend {
                    target: Some(target),
                    keys,
                    ..
                } = &stmt.kind
                {
                    slots.insert((
                        target.name.as_str(),
                        keys.iter().map(resolve).collect::<Option<Vec<_>>>()?,
                    ));
                }
                if let StmtKind::Let { value, .. } = &stmt.kind {
                    env.push(resolve(value));
                }
                if let StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } = &stmt.kind
                {
                    block(then_body, env.clone(), pending, slots)?;
                    if let Some(otherwise) = else_body {
                        block(otherwise, env.clone(), pending, slots)?;
                    }
                }
            }
            Some(())
        }

        let c = self.contract;
        let mut pending = vec![(
            c.functions.iter().position(|f| f.name == "__constructor")?,
            args.iter()
                .copied()
                .map(|a| Some(SlotArg::Local(a)))
                .collect::<Vec<_>>(),
        )];
        let mut seen = BTreeSet::new();
        let mut slots: BTreeSet<(&str, Vec<SlotArg>)> = BTreeSet::new();
        while let Some((id, mut actual)) = pending.pop() {
            if !seen.insert((id, actual.clone())) {
                continue;
            }
            if seen.len() > 1024 {
                return None;
            }
            let f = &c.functions[id];
            // Iteration callbacks receive values computed by the loop.
            actual.resize(f.params.len(), None);
            block(&f.body, actual, &mut pending, &mut slots)?;
        }
        for (field, key_args) in &slots {
            let st = c.storage.get(*field)?;
            if key_args.len() != st.indices.len() {
                return None;
            }
            let key_locals = key_args
                .iter()
                .map(|arg| match *arg {
                    SlotArg::Local(local) => Some(local),
                    SlotArg::Literal(word) => {
                        let local = self.local(ValType::I64);
                        self.seq(&[I::I64Const(word), I::LocalSet(local)]);
                        Some(local)
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let key = self.emit_storage_key(st, &key_locals)?;
            self.seq(&[
                I::LocalGet(key),
                I::I64Const(st.class as i64),
                I::Call(self.imp.has_data_fn),
                I::I64Eqz,
            ]);
            self.assume_i32();
        }
        for (field, st) in &c.storage {
            if st.indices.is_empty()
                && !slots.contains(&(field.as_str(), vec![]))
                && let Some(key) = self.emit_storage_key(st, &[])
            {
                self.seq(&[
                    I::LocalGet(key),
                    I::I64Const(st.class as i64),
                    I::Call(self.imp.has_data_fn),
                    I::I64Eqz,
                ]);
                self.assume_i32();
            }
        }
        Some(())
    }

    pub(super) fn eval_key_val(&mut self, key: &Term) -> Option<u32> {
        match key {
            Term::Param(name) => Some(self.param_vals.get(name)?.0),
            Term::Read {
                old: true,
                name,
                keys,
                default: None,
                ..
            } => {
                let ck = read_cache_key(name, keys, None);
                let &(val, _, _) = self.snapshots.get(&ck)?;
                Some(val)
            }
            _ => None,
        }
    }

    pub(super) fn presence(&mut self, name: &str, keys: &[Term]) -> Option<()> {
        let st = self.contract.storage.get(name)?;
        let indices = self.storage_indices(st, keys)?;
        let key = self.emit_storage_key(st, &indices)?;
        self.seq(&[
            I::LocalGet(key),
            I::I64Const(st.class as i64),
            I::Call(self.imp.has_data_fn),
            I::I32WrapI64,
        ]);
        Some(())
    }

    pub(super) fn address_field(
        &mut self,
        storage: &str,
        field: &str,
        before: bool,
    ) -> Option<(u32, u32)> {
        let (has, map) = self.emit_read_storage(storage, &[], None, false)?;
        let address = self.local(ValType::I64);
        self.seq(&[
            I::LocalGet(has),
            I::If(BlockType::Empty),
            I::LocalGet(map),
            I::I64Const(255),
            I::I64And,
            I::I64Const(76),
            I::I64Eq,
        ]);
        if before {
            self.assume_i32();
        } else {
            self.record_check();
        }
        self.emit(I::LocalGet(map));
        self.emit_symbol(field)?;
        self.seq(&[I::Call(self.imp.map_get_fn?), I::LocalSet(address)]);
        if before {
            self.emit_assume_stored_valid(&Type::Address, address);
        } else {
            self.seq(&[
                I::LocalGet(address),
                I::I64Const(255),
                I::I64And,
                I::I64Const(77),
                I::I64Eq,
            ]);
            self.record_check();
        }
        self.emit(I::End);
        Some((has, address))
    }

    pub(super) fn decode_val_local(&mut self, local: u32, sort: ValSort, known_small: bool) {
        let mut high = None;
        match sort {
            ValSort::U32 => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(4), I::I32Eq]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrU]);
            }
            ValSort::I32 => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(5), I::I32Eq]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrS]);
            }
            ValSort::U64 => {
                let out = self.local(ValType::I64);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(6),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::I64Const(8),
                    I::I64ShrU,
                    I::LocalSet(out),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(64),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.u64_to_val_fn),
                    I::LocalSet(out),
                ]);
                self.seq(&[I::Else, I::I64Const(0), I::LocalSet(out), I::I32Const(0)]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::I64 => {
                let out = self.local(ValType::I64);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(7),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::I64Const(8),
                    I::I64ShrS,
                    I::LocalSet(out),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(65),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.i64_to_val_fn),
                    I::LocalSet(out),
                    I::Else,
                    I::I64Const(0),
                    I::LocalSet(out),
                    I::I32Const(0),
                ]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::I128 if known_small => {
                self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
            }
            ValSort::I128 => {
                // Support both I128Small (tag 11) and I128Object (tag 69) returned by host math.
                let out = self.local(ValType::I64);
                let hi = self.local(ValType::I64);
                high = Some(hi);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(11),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::I64Const(8),
                    I::I64ShrS,
                    I::LocalTee(out),
                    I::I64Const(63),
                    I::I64ShrS,
                    I::LocalSet(hi),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(69),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_lo64_fn),
                    I::LocalSet(out),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_hi64_fn),
                    I::LocalSet(hi),
                ]);
                self.seq(&[I::Else, I::I64Const(0), I::LocalSet(out), I::I32Const(0)]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::Bool => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I32WrapI64]);
            }
            ValSort::Address => {
                if !known_small {
                    self.seq(&[
                        I::LocalGet(local),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(77),
                        I::I64Eq,
                    ]);
                    self.record_check();
                }
                self.emit(I::LocalGet(local));
            }
        }
        if is_int_sort(sort) {
            self.extend_integer(sort, high);
        }
    }

    pub(super) fn finish(mut self) -> (Vec<ValType>, Function) {
        self.emit(I::End);
        let mut func = Function::new(self.locals.into_iter().map(|ty| (1, ty)));
        for op in self.ops {
            func.instruction(&op);
        }
        (self.params, func)
    }
}
