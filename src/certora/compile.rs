//! Lower supported guarantees to rule bodies and reachability witnesses.
use super::{
    Bundle, HarnessImport, HarnessRule, RULE_DATA_BASE, RULE_SCRATCH, Rule, RuleKind,
    SMALL_I128_BOUND, SkippedClaim,
    support::{WIDE_ABI, contains_auth, method_support, term_support},
    wasm::{assemble, parse_module, verify_rule_memory_isolation},
};
use crate::{
    Result,
    guarantees::{
        self, Claim, ClaimId, ClaimKind, ClaimOrigin, Guarantees, Invariant, MethodGuarantees,
        PolicyGuarantee,
    },
    ir::{Contract, Expr, Kind, Stmt, Type, Typed, integer},
    spec::{RuleValue, Scenario, Term},
    syntax::{RuleGoal, RuleStep, StmtKind, Storage, StorageKey},
};
use sha2::{Digest, Sha256};
use soroban_env_common::Symbol;
use std::collections::{BTreeMap, BTreeSet};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, MemArgTarget, ValType};
use wasmparser::ExternalKind;
#[path = "arithmetic.rs"]
mod arithmetic;
#[cfg(test)]
#[path = "storage_tests.rs"]
mod storage_tests;
pub(super) use arithmetic::literal;

type OldReadKey = (String, Vec<String>, Option<String>);
type OldReadSlot = (u32, Option<u32>, ValSort);
#[cfg_attr(test, derive(Default))]
struct Imports {
    symbolic_objects: BTreeMap<Type, u32>,
    satisfy_fn: Option<u32>,
    assert_fn: u32,
    assume_fn: u32,
    is_auth_fn: u32,
    map_get_fn: Option<u32>,
    has_data_fn: u32,
    get_data_fn: u32,
    obj_cmp_fn: u32,
    vec_from_mem_fn: u32,
    sym_from_mem_fn: u32,
    u64_to_val_fn: u32,
    i64_to_val_fn: u32,
    i128_lo64_fn: u32,
    i128_hi64_fn: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ValSort {
    U32,
    I32,
    U64,
    I64,
    I128,
    Bool,
    Address,
}

pub(super) fn val_sort(ty: &str) -> Option<ValSort> {
    match ty {
        "u32" => Some(ValSort::U32),
        "i32" => Some(ValSort::I32),
        "u64" => Some(ValSort::U64),
        "i64" => Some(ValSort::I64),
        "i128" => Some(ValSort::I128),
        "bool" => Some(ValSort::Bool),
        "Address" | "MuxedAddress" => Some(ValSort::Address),
        _ => None,
    }
}

pub(super) fn param_wasm_type(ty: &str) -> Option<ValType> {
    match ty {
        "u32" | "i32" | "bool" => Some(ValType::I32),
        "u64" | "i64" | "i128" | "Address" | "MuxedAddress" | "Bytes" | "Bytes32" | "String"
        | "Symbol" => Some(ValType::I64),
        _ => None,
    }
}

// These symbolic bindings are allocated by Sunbeam instead of being passed
// as raw WASM parameters. Keep the import order stable.
pub(super) fn symbolic_object_imports() -> [(Type, &'static str); 2] {
    [
        (Type::fixed(32), "CVT_nondet_bytes_n_32"),
        (Type::map("Val".into(), "Val".into()), "CVT_nondet_map"),
    ]
}

fn symbol_small(s: &str) -> Option<i64> {
    let sym = Symbol::try_from_small_str(s).ok()?;
    let val: soroban_env_common::Val = sym.into();
    Some(val.get_payload() as i64)
}

pub(super) struct RuleBuilder<'a> {
    contract: &'a Contract,
    imp: &'a Imports,
    rule_data: &'a mut Vec<u8>,
    rule_symbols: &'a mut BTreeMap<String, usize>,
    params: Vec<ValType>,
    locals: Vec<ValType>,
    ops: Vec<I<'static>>,
    /// Encoded Soroban `Val` local (i64) for each named contract parameter.
    param_vals: BTreeMap<String, (u32, String)>,
    call_results: BTreeSet<u32>,
    /// Pre-state cached `old(...)` reads keyed by `(field, keys, default)`.
    old_reads: BTreeMap<OldReadKey, OldReadSlot>,
    old_presence: BTreeMap<OldReadKey, u32>,
    old_addresses: BTreeMap<(String, String), (u32, u32)>,
    /// Pre-state cached `unchanged` probes `(has_local, val_local, key_local_opt)`.
    old_unchanged: Vec<(String, Option<u32>, u32, u32)>,
    result_local: Option<(u32, String)>,
    /// Accumulated `i32` (0/1) flag for internal checks (post-state tag checks,
    /// bare storage presence, and integer overflow checks) folded into each
    /// top-level claim's single `CERTORA_assert_c`.
    checks_ok: Option<u32>,
    checks_dirty: bool,
    require_i128_closure: bool,
    needs_memory: bool,
}

impl<'a> RuleBuilder<'a> {
    fn new(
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
            old_reads: BTreeMap::new(),
            old_presence: BTreeMap::new(),
            old_addresses: BTreeMap::new(),
            old_unchanged: vec![],
            result_local: None,
            checks_ok: None,
            checks_dirty: false,
            require_i128_closure: false,
            needs_memory: false,
        }
    }

    fn add_param(&mut self, ty: ValType) -> u32 {
        assert!(self.locals.is_empty(), "params must be added before locals");
        let idx = self.params.len() as u32;
        self.params.push(ty);
        idx
    }

    fn local(&mut self, ty: ValType) -> u32 {
        let idx = (self.params.len() + self.locals.len()) as u32;
        self.locals.push(ty);
        idx
    }

    fn emit(&mut self, i: I<'static>) {
        self.ops.push(i);
    }

    fn seq(&mut self, is: &[I<'static>]) {
        self.ops.extend(is.iter().cloned());
    }

    fn assume_i32(&mut self) {
        self.emit(I::Call(self.imp.assume_fn));
    }

    fn assert_i32(&mut self) {
        self.emit(I::Call(self.imp.assert_fn));
    }

    /// Initialize internal check accumulation before evaluating a top-level
    /// claim or invariant term so all tag/presence/overflow checks fold into
    /// a single assertion or assumption.
    fn begin_checks(&mut self) {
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
    fn record_check(&mut self) {
        let ok = self
            .checks_ok
            .expect("begin_checks must be called before eval_term");
        self.checks_dirty = true;
        self.seq(&[I::LocalGet(ok), I::I32And, I::LocalSet(ok)]);
    }

    /// Assert the `i32` claim condition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    fn assert_claim_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assert_i32();
    }

    /// Assume the `i32` precondition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    fn assume_with_checks_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assume_i32();
    }

    /// Encode a rule parameter into a canonical Soroban `Val` local and emit
    /// its validity assumptions.
    fn bind_param(&mut self, name: &str, ty: &str, raw_param: u32) -> Option<u32> {
        let val = self.local(ValType::I64);
        match ty {
            "u32" => {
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
            "i32" => {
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
            "bool" => {
                self.seq(&[I::LocalGet(raw_param), I::I32Const(1), I::I32LeU]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::I64ExtendI32U, I::LocalSet(val)]);
            }
            "Address" | "MuxedAddress" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                if ty == "MuxedAddress" {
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
            "Bytes" | "Bytes32" => {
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
            "String" => {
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
            "Symbol" => {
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
            "i128" => {
                self.emit_assume_small_i128(raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "u64" | "i64" => {
                self.assume_integer_tag(ty, raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            _ => return None,
        }
        self.param_vals.insert(name.into(), (val, ty.into()));
        Some(val)
    }

    // Both immediate and object encodings occur on the real Soroban host.
    fn assume_integer_tag(&mut self, ty: &str, local: u32) {
        let (small, object) = if ty == "u64" { (6, 64) } else { (7, 65) };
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

    fn emit_assume_small_i128(&mut self, local: u32) {
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(255),
            I::I64And,
            I::I64Const(11),
            I::I64Eq,
        ]);
        self.assume_i32();
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(8),
            I::I64ShrS,
            I::I64Const(-SMALL_I128_BOUND),
            I::I64GeS,
        ]);
        self.assume_i32();
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(8),
            I::I64ShrS,
            I::I64Const(SMALL_I128_BOUND),
            I::I64LeS,
        ]);
        self.assume_i32();
    }

    fn emit_assume_stored_valid(&mut self, ty: &str, local: u32) -> bool {
        match ty {
            "u32" => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(4), I::I32Eq]);
                self.assume_i32();
            }
            "i32" => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(5), I::I32Eq]);
                self.assume_i32();
            }
            "bool" => {
                self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]);
                self.assume_i32();
            }
            "Address" => {
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                self.assume_i32();
            }
            "i128" => {
                self.emit_assume_small_i128(local);
            }
            "u64" | "i64" => {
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
    fn emit_storage_key(&mut self, st: &Storage, key_locals: &[u32]) -> Option<u32> {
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
        if arity > super::RULE_KEY_CAPACITY {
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
    fn emit_read_storage(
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
        if let Some(def) = default_val {
            self.seq(&[I::Else, I::I64Const(def), I::LocalSet(val)]);
        }
        self.emit(I::End);
        Some((has, val))
    }

    pub(super) fn encode_literal_val(lit: &str, sort: ValSort) -> Option<i64> {
        match sort {
            ValSort::Bool => match lit {
                "true" => Some(1),
                "false" => Some(0),
                _ => None,
            },
            ValSort::U32 => {
                let n: u32 = lit.parse().ok()?;
                Some(((n as i64) << 32) | 4)
            }
            ValSort::I32 => {
                let n: i32 = lit.parse().ok()?;
                Some((((n as u32) as i64) << 32) | 5)
            }
            ValSort::U64 => {
                let n: u64 = lit.parse().ok()?;
                (n < (1u64 << 56)).then_some(((n as i64) << 8) | 6)
            }
            ValSort::I64 => {
                let n: i64 = lit.parse().ok()?;
                ((-SMALL_I128_BOUND..=SMALL_I128_BOUND).contains(&n)).then_some((n << 8) | 7)
            }
            ValSort::I128 => {
                let n: i64 = lit.parse().ok()?;
                ((-SMALL_I128_BOUND..=SMALL_I128_BOUND).contains(&n)).then_some((n << 8) | 11)
            }
            ValSort::Address => None,
        }
    }

    fn storage_indices(&mut self, st: &Storage, keys: &[Term]) -> Option<Vec<u32>> {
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
    fn fresh_constructor(&mut self, args: &[u32]) -> Option<()> {
        #[derive(Clone, Ord, PartialOrd, Eq, PartialEq)]
        enum SlotArg {
            Local(u32),
            Literal(String),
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
                        Kind::Literal
                            if matches!(e.op.as_str(), "true" | "false")
                                || e.op
                                    .starts_with(|ch: char| ch.is_ascii_digit() || ch == '-') =>
                        {
                            Some(SlotArg::Literal(e.op.clone()))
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
                .zip(&st.indices)
                .map(|(arg, ty)| match arg {
                    SlotArg::Local(local) => Some(*local),
                    SlotArg::Literal(lit) => {
                        let raw = lit.strip_suffix(ty.as_str()).unwrap_or(lit);
                        let word = Self::encode_literal_val(raw, val_sort(ty)?)?;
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

    fn eval_key_val(&mut self, key: &Term) -> Option<u32> {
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
                let &(val, _, _) = self.old_reads.get(&ck)?;
                Some(val)
            }
            _ => None,
        }
    }

    /// Snapshot every `old(...)` storage read referenced inside `term` before
    /// the contract call executes.
    fn presence(&mut self, name: &str, keys: &[Term]) -> Option<()> {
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

    fn address_field(&mut self, storage: &str, field: &str, before: bool) -> Option<(u32, u32)> {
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
            self.emit_assume_stored_valid("Address", address);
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

    fn capture_old_reads(&mut self, term: &Term) -> Option<()> {
        match term {
            Term::If(c, a, b) => {
                self.capture_old_reads(c)?;
                self.capture_old_reads(a)?;
                self.capture_old_reads(b)
            }
            Term::Present { old, name, keys } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                let key = read_cache_key(name, keys, None);
                if *old && !self.old_presence.contains_key(&key) {
                    self.presence(name, keys)?;
                    let has = self.local(ValType::I32);
                    self.emit(I::LocalSet(has));
                    self.old_presence.insert(key, has);
                }
                Some(())
            }
            Term::AddressField { .. } => Some(()),
            Term::OldAddressField { storage, field } => {
                let key = (storage.clone(), field.clone());
                if self.old_addresses.contains_key(&key) {
                    return Some(());
                }
                let snapshot = self.address_field(storage, field, true)?;
                self.old_addresses.insert(key, snapshot);
                Some(())
            }
            Term::Read {
                old: true,
                name,
                keys,
                default,
                ..
            } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                let ck = read_cache_key(name, keys, default.as_deref());
                if self.old_reads.contains_key(&ck) {
                    return Some(());
                }
                let st = self.contract.storage.get(name)?;
                let sort = val_sort(&st.ty)?;
                let key_locals = self.storage_indices(st, keys)?;
                let def_val = match default.as_deref() {
                    Some(Term::Literal(lit)) => Some(Self::encode_literal_val(lit, sort)?),
                    Some(_) => return None,
                    None => None,
                };
                let (has, val) = self.emit_read_storage(name, &key_locals, def_val, true)?;
                self.old_reads
                    .insert(ck, (val, default.is_none().then_some(has), sort));
                Some(())
            }
            Term::Read { keys, default, .. } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                if let Some(d) = default {
                    self.capture_old_reads(d)?;
                }
                Some(())
            }
            Term::Authorized(who, _) | Term::Unary(_, who) => self.capture_old_reads(who),
            Term::Binary(_, a, b) => {
                self.capture_old_reads(a)?;
                self.capture_old_reads(b)
            }
            Term::Literal(_) | Term::Param(_) | Term::Result => Some(()),
        }
    }

    fn immediate_i128_param(&self, name: &str) -> Option<u32> {
        let (local, ty) = self.param_vals.get(name)?;
        (ty == "i128" && !self.call_results.contains(local)).then_some(*local)
    }

    // Each immediate i128 has a signed 56-bit payload. With at most 128
    // leaves, every +/- subtree has magnitude <= 2^62, even before applying
    // the tighter input bound. Do not include optional reads (presence
    // check), post-state values or call results (may be full-width objects).
    fn small_sum(&self, t: &Term, ops: &mut Vec<I<'static>>, budget: &mut usize) -> Option<()> {
        let local = match t {
            Term::Binary(op, a, b) if matches!(op.as_str(), "+" | "-") => {
                self.small_sum(a, ops, budget)?;
                self.small_sum(b, ops, budget)?;
                ops.push(if op == "+" { I::I64Add } else { I::I64Sub });
                return Some(());
            }
            Term::Read {
                old: true,
                name,
                keys,
                default,
                ..
            } => {
                let key = read_cache_key(name, keys, default.as_deref());
                let &(val, None, ValSort::I128) = self.old_reads.get(&key)? else {
                    return None;
                };
                val
            }
            Term::Param(name) => self.immediate_i128_param(name)?,
            _ => return None,
        };
        *budget = budget.checked_sub(1)?;
        ops.extend([I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
        Some(())
    }

    /// Evaluate a `Term` into a decoded value on the WASM stack:
    /// - `Bool`: `i32` (0 or 1)
    /// - integers: four base-2^32 digits and a sign word (see arithmetic)
    /// - `Address`: tagged `i64` Val
    fn eval_term(&mut self, term: &Term) -> Option<ValSort> {
        match term {
            Term::OldAddressField { .. } | Term::AddressField { .. } => None, // Only valid inside authorized.
            Term::Present { old, name, keys } => {
                if *old {
                    let has = *self.old_presence.get(&read_cache_key(name, keys, None))?;
                    self.emit(I::LocalGet(has));
                } else {
                    self.presence(name, keys)?;
                }
                Some(ValSort::Bool)
            }
            Term::If(c, a, b) => {
                // Select lazily: checks from an unselected arm must not fire.
                self.eval_term(c)?;
                self.emit(I::If(BlockType::Empty));
                let sort = self.eval_term(a)?;
                if is_int_sort(sort) {
                    let words = self.pop_integer();
                    self.emit(I::Else);
                    self.eval_term(b)?;
                    for w in words.iter().rev() {
                        self.emit(I::LocalSet(*w));
                    }
                    self.emit(I::End);
                    self.load_integer(words);
                    Some(ValSort::I128)
                } else {
                    let out = self.local(if sort == ValSort::Bool {
                        ValType::I32
                    } else {
                        ValType::I64
                    });
                    self.seq(&[I::LocalSet(out), I::Else]);
                    self.eval_term(b)?;
                    self.seq(&[I::LocalSet(out), I::End, I::LocalGet(out)]);
                    Some(sort)
                }
            }
            Term::Literal(lit) => match lit.as_str() {
                "true" => {
                    self.emit(I::I32Const(1));
                    Some(ValSort::Bool)
                }
                "false" => {
                    self.emit(I::I32Const(0));
                    Some(ValSort::Bool)
                }
                _ => {
                    let (negative, n) = arithmetic::literal(lit)?;
                    self.push_integer(negative, n);
                    Some(ValSort::I128)
                }
            },
            Term::Param(name) => {
                let (local, ty) = self.param_vals.get(name)?.clone();
                let sort = val_sort(&ty)?;
                // A scenario binding may hold an object returned by a prior call.
                self.decode_val_local(local, sort, !self.call_results.contains(&local));
                Some(sort)
            }
            Term::Result => {
                let (local, ty) = self.result_local.clone()?;
                let sort = val_sort(&ty)?;
                self.decode_val_local(local, sort, false);
                Some(sort)
            }
            Term::Read {
                old,
                name,
                keys,
                default,
                ..
            } => {
                let st = self.contract.storage.get(name)?;
                let sort = val_sort(&st.ty)?;
                if *old {
                    let ck = read_cache_key(name, keys, default.as_deref());
                    let &(val, has_opt, _) = self.old_reads.get(&ck)?;
                    if let Some(has) = has_opt {
                        // Optional old read: if used in equality/auth, require presence.
                        self.emit(I::LocalGet(has));
                        self.record_check();
                    }
                    self.decode_val_local(val, sort, true);
                    Some(sort)
                } else {
                    let key_locals = self.storage_indices(st, keys)?;
                    let def_val = match default.as_deref() {
                        Some(Term::Literal(lit)) => Some(Self::encode_literal_val(lit, sort)?),
                        Some(_) => return None,
                        None => None,
                    };
                    let (has, val) = self.emit_read_storage(name, &key_locals, def_val, false)?;
                    if default.is_none() {
                        self.emit(I::LocalGet(has));
                        self.record_check();
                    }
                    if self.require_i128_closure && sort == ValSort::I128 {
                        self.seq(&[
                            I::LocalGet(val),
                            I::I64Const(255),
                            I::I64And,
                            I::I64Const(11),
                            I::I64Eq,
                        ]);
                        self.record_check();
                        for (limit, cmp) in [
                            (-SMALL_I128_BOUND, I::I64GeS),
                            (SMALL_I128_BOUND, I::I64LeS),
                        ] {
                            self.seq(&[
                                I::LocalGet(val),
                                I::I64Const(8),
                                I::I64ShrS,
                                I::I64Const(limit),
                                cmp,
                            ]);
                            self.record_check();
                        }
                    }
                    self.decode_val_local(val, sort, false);
                    Some(sort)
                }
            }
            Term::Authorized(who, optional) => {
                let snapshot = match who.as_ref() {
                    Term::Read {
                        old: true,
                        name,
                        keys,
                        default: None,
                        ..
                    } if *optional => {
                        let ck = read_cache_key(name, keys, None);
                        let &(val, has, ValSort::Address) = self.old_reads.get(&ck)? else {
                            return None;
                        };
                        Some((has?, val))
                    }
                    Term::OldAddressField { storage, field } => {
                        Some(*self.old_addresses.get(&(storage.clone(), field.clone()))?)
                    }
                    Term::AddressField { storage, field } => {
                        Some(self.address_field(storage, field, false)?)
                    }
                    _ => None,
                };
                if let Some((has, val)) = snapshot {
                    let out = self.local(ValType::I32);
                    self.seq(&[
                        I::LocalGet(has),
                        I::If(BlockType::Empty),
                        I::LocalGet(val),
                        I::Call(self.imp.is_auth_fn),
                        I::I32WrapI64,
                        I::LocalSet(out),
                        I::Else,
                        I::I32Const(0),
                        I::LocalSet(out),
                        I::End,
                        I::LocalGet(out),
                    ]);
                    return Some(ValSort::Bool);
                }
                let sort = self.eval_term(who)?;
                if sort != ValSort::Address {
                    return None;
                }
                self.seq(&[I::Call(self.imp.is_auth_fn), I::I32WrapI64]);
                Some(ValSort::Bool)
            }
            Term::Unary(op, inner) => {
                let sort = self.eval_term(inner)?;
                match op.as_str() {
                    "!" if sort == ValSort::Bool => {
                        self.emit(I::I32Eqz);
                        Some(ValSort::Bool)
                    }
                    "neg:" | "-" if is_int_sort(sort) => {
                        self.negate_integer();
                        Some(ValSort::I128)
                    }
                    _ => None,
                }
            }
            Term::Binary(op, lhs, rhs) => {
                if matches!(op.as_str(), "+" | "-") {
                    let mut sum = Vec::new();
                    let mut budget = 128;
                    if self.small_sum(term, &mut sum, &mut budget).is_some() {
                        self.ops.extend(sum);
                        self.extend_integer(ValSort::I128, None);
                        return Some(ValSort::I128);
                    }
                }
                let ls = self.eval_term(lhs)?;
                let rs = self.eval_term(rhs)?;
                match op.as_str() {
                    "&&" if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32And);
                        Some(ValSort::Bool)
                    }
                    "||" if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32Or);
                        Some(ValSort::Bool)
                    }
                    _ if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(match op.as_str() {
                            "==" => I::I32Eq,
                            "!=" => I::I32Ne,
                            "<" => I::I32LtU,
                            ">" => I::I32GtU,
                            "<=" => I::I32LeU,
                            ">=" => I::I32GeU,
                            _ => return None,
                        });
                        Some(ValSort::Bool)
                    }
                    "==" | "!=" if ls == ValSort::Address && rs == ValSort::Address => {
                        self.emit(I::Call(self.imp.obj_cmp_fn));
                        self.emit(if op == "==" {
                            I::I64Eqz
                        } else {
                            I::I64Const(0)
                        });
                        if op == "!=" {
                            self.emit(I::I64Ne);
                        }
                        Some(ValSort::Bool)
                    }
                    _ if is_int_sort(ls) && is_int_sort(rs) => self.integer_binary(op),
                    _ => None,
                }
            }
        }
    }

    fn decode_val_local(&mut self, local: u32, sort: ValSort, known_small: bool) {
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

    fn finish(mut self) -> (Vec<ValType>, Function) {
        self.emit(I::End);
        let mut func = Function::new(self.locals.into_iter().map(|ty| (1, ty)));
        for op in self.ops {
            func.instruction(&op);
        }
        (self.params, func)
    }
}

fn is_int_sort(s: ValSort) -> bool {
    matches!(
        s,
        ValSort::U32 | ValSort::I32 | ValSort::U64 | ValSort::I64 | ValSort::I128
    )
}

fn read_cache_key(
    name: &str,
    keys: &[Term],
    default: Option<&Term>,
) -> (String, Vec<String>, Option<String>) {
    (
        name.into(),
        keys.iter().map(|k| format!("{k:?}")).collect(),
        default.map(|d| format!("{d:?}")),
    )
}

/// Emit a Certora verification WASM bundle from typed IR and its unmodified
/// release WASM.
pub(crate) fn emit_bundle(ir: &Typed, release_wasm: &[u8]) -> Result<Bundle> {
    let guarantees = guarantees::extract(ir);
    build_bundle(&ir.contract, &guarantees, release_wasm).map_err(|msg| (0, msg))
}

pub(crate) fn build_bundle(
    c: &Contract,
    guarantees: &Guarantees,
    release_wasm: &[u8],
) -> std::result::Result<Bundle, String> {
    let parsed = parse_module(release_wasm)?;
    // Report consumers key evidence by method and statement. Identical typed
    // claims have already been merged; do not share credit across other rows.
    let mut identities = BTreeSet::new();
    for row in guarantees.report_claims() {
        if !identities.insert((row.id.method.clone(), row.id.statement())) {
            return Err(format!(
                "verification incomplete: ambiguous obligation [{}] {}",
                row.id.method,
                row.id.statement()
            ));
        }
    }
    // Sunbeam 8.22.0 assumes the searched vector has at most one element.
    // A witness on another branch cannot detect the paths it drops.
    let (module, name, _) = crate::abi::import(super::support::VECTOR_SEARCH.0);
    if parsed
        .imports
        .iter()
        .any(|(m, n, _)| m == module && n == name)
    {
        return Err(super::support::VECTOR_SEARCH.1.into());
    }
    let orig_import_count = parsed.imports.len() as u32;

    // Collect existing Soroban host imports so we never duplicate an import.
    let mut existing: BTreeMap<(String, String), u32> = BTreeMap::new();
    for (i, (m, n, _)) in parsed.imports.iter().enumerate() {
        existing.insert((m.clone(), n.clone()), i as u32);
    }

    let mut extra_imports: Vec<HarnessImport> = vec![];
    let mut incompatible_import = None;
    let mut ensure_import =
        |m: &str, n: &str, params: Vec<ValType>, results: Vec<ValType>| -> u32 {
            if let Some(&idx) = existing.get(&(m.into(), n.into())) {
                if let Some((_, _, ty)) = parsed.imports.get(idx as usize) {
                    let (p, r) = &parsed.types[*ty as usize];
                    if *p != params || *r != results {
                        incompatible_import = Some(format!("signature mismatch for {m}.{n}"));
                    }
                }
                return idx;
            }
            let idx = orig_import_count + extra_imports.len() as u32;
            extra_imports.push((m.into(), n.into(), params, results));
            existing.insert((m.into(), n.into()), idx);
            idx
        };

    let (u64_m, u64_n, _) = crate::abi::import("obj_to_u64");
    let (i64_m, i64_n, _) = crate::abi::import("obj_to_i64");
    let (map_m, map_n, _) = crate::abi::import("map_get");
    let mut symbolic_objects = BTreeMap::new();
    for (ty, import) in symbolic_object_imports() {
        if guarantees
            .rules
            .values()
            .flat_map(|r| &r.steps)
            .any(|s| matches!(s, RuleStep::Symbolic {ty: t, ..} if t == &ty))
        {
            symbolic_objects.insert(ty, ensure_import("env", import, vec![], vec![ValType::I64]));
        }
    }
    let imp = Imports {
        symbolic_objects,
        map_get_fn: (!c.records.is_empty())
            .then(|| ensure_import(map_m, map_n, vec![ValType::I64; 2], vec![ValType::I64])),
        satisfy_fn: (!guarantees.rules.is_empty())
            .then(|| ensure_import("env", "CERTORA_satisfy_c", vec![ValType::I32], vec![])),
        assert_fn: ensure_import("env", "CERTORA_assert_c", vec![ValType::I32], vec![]),
        assume_fn: ensure_import("env", "CERTORA_assume_c", vec![ValType::I32], vec![]),
        is_auth_fn: ensure_import(
            "env",
            "CERTORA_SOROBAN_is_auth",
            vec![ValType::I64],
            vec![ValType::I64],
        ),
        has_data_fn: ensure_import(
            "l",
            "0",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        get_data_fn: ensure_import(
            "l",
            "1",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        obj_cmp_fn: ensure_import(
            "x",
            "0",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        vec_from_mem_fn: ensure_import(
            "v",
            "g",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        sym_from_mem_fn: ensure_import(
            "b",
            "j",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        u64_to_val_fn: ensure_import(u64_m, u64_n, vec![ValType::I64], vec![ValType::I64]),
        i64_to_val_fn: ensure_import(i64_m, i64_n, vec![ValType::I64], vec![ValType::I64]),
        i128_lo64_fn: ensure_import("i", "7", vec![ValType::I64], vec![ValType::I64]),
        i128_hi64_fn: ensure_import("i", "8", vec![ValType::I64], vec![ValType::I64]),
    };
    if let Some(error) = incompatible_import {
        return Err(error);
    }
    let shift = extra_imports.len() as u32;

    // Map every Soro function name to its shifted WASM function index.
    // Exports come from the module itself. Internal functions may have been
    // merged or inlined, except those that policies name.
    let mut fn_index = BTreeMap::new();
    for (i, f) in crate::backend::pinned(c).into_iter().enumerate() {
        let index = orig_import_count + shift + i as u32;
        fn_index.insert(c.functions[f].name.clone(), index);
    }
    for f in c.functions.iter().filter(|f| f.public) {
        let index = parsed
            .exports
            .iter()
            .find(|(name, kind, _)| name == &f.name && *kind == ExternalKind::Func)
            .map(|(_, _, index)| index)
            .ok_or_else(|| format!("missing export `{}`", f.name))?;
        fn_index.insert(f.name.clone(), index + shift);
    }

    let mut rules = vec![];
    let mut rule_bodies: Vec<HarnessRule> = vec![];
    let mut rule_data: Vec<u8> = vec![];
    let mut rule_symbols: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = vec![];
    let mut needs_memory = false;

    // Named scenarios have independent assumptions. Never apply them to an
    // inferred method rule, a policy or an invariant.
    for (name, scenario) in &guarantees.rules {
        let goal = match &scenario.goal {
            RuleGoal::Assert(t) | RuleGoal::Satisfy(t) => Some(t),
            RuleGoal::Reject => None,
        };
        for t in scenario.assumptions.iter().chain(goal) {
            term_support(c, t)
                .map_err(|why| format!("verification incomplete: rule {name}: {why}"))?;
        }
        for witness in [false, true] {
            let mut rb = RuleBuilder::new(c, &imp, &mut rule_data, &mut rule_symbols);
            build_scenario(&mut rb, scenario, &fn_index, witness).ok_or_else(|| {
                format!("verification incomplete: unsupported expression or ABI in rule {name}. {WIDE_ABI}")
            })?;
            needs_memory |= rb.needs_memory;
            let (params, body) = rb.finish();
            let prefix = if witness { "witness" } else { "rule" };
            let export = format!("__certora_{prefix}_{}", sanitize_id(name));
            rule_bodies.push((export.clone(), params, body));
            rules.push(Rule {
                name: export,
                kind: if witness {
                    RuleKind::Reachability
                } else {
                    RuleKind::Method
                },
                method: "*".into(),
                claims: vec![ClaimId::scenario(scenario.statement(name))],
                expect_violation: false,
            });
        }
    }

    // 1. Policy rules: when predicate fails, guarded function must not return
    // normally, and each distinct violating predicate must itself be satisfiable.
    let mut policy_sat_seen: BTreeSet<(String, bool)> = BTreeSet::new();
    for policy in &guarantees.policies {
        if let Some((rule, params, func, mem)) = build_policy_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            policy,
        ) {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
            if policy_sat_seen.insert((policy.predicate.clone(), policy.negated))
                && let Some((sat, s_params, s_func, s_mem)) = build_policy_sat_rule(
                    c,
                    &imp,
                    &fn_index,
                    &mut rule_data,
                    &mut rule_symbols,
                    policy,
                )
            {
                needs_memory |= s_mem;
                rule_bodies.push((sat.name.clone(), s_params, s_func));
                rules.push(sat);
            }
        } else {
            skipped.push(SkippedClaim {
                id: policy.formal_id(),
                reason: "policy parameter types not supported in Certora rule".into(),
                required: true,
            });
        }
    }

    // 2. Method postcondition rules + reachability witnesses.
    for (method_name, method) in &guarantees.methods {
        let mut supported = vec![];
        for claim in &method.claims {
            if method.channel(claim) != crate::guarantees::Channel::Formal {
                continue;
            }
            let support = method_support(c, &method.params, &method.output, claim);
            match support {
                Ok(()) => supported.push(claim.clone()),
                Err(reason) => skipped.push(SkippedClaim {
                    id: ClaimId::ensures(method_name, &claim.text),
                    reason: reason.into(),
                    required: claim.origin == ClaimOrigin::Explicit,
                }),
            }
        }
        if supported.is_empty() {
            if !method
                .claims
                .iter()
                .any(|c| method.channel(c) == crate::guarantees::Channel::Formal)
            {
                skipped.push(SkippedClaim {
                    id: ClaimId::uncovered(method_name),
                    reason: "no method postcondition or successful-return witness".into(),
                    required: false,
                });
            }
            continue;
        }
        if let Some((rule, params, func, mem)) = build_method_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            method_name,
            method,
            &supported,
            false,
        ) {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
            let (reach, r_params, r_func, r_mem) = build_method_rule(
                c,
                &imp,
                &fn_index,
                &mut rule_data,
                &mut rule_symbols,
                method_name,
                method,
                &supported,
                true,
            )
            .ok_or_else(|| {
                format!(
                    "verification incomplete: missing successful-return witness for {method_name}"
                )
            })?;
            needs_memory |= r_mem;
            rule_bodies.push((reach.name.clone(), r_params, r_func));
            rules.push(reach);
        } else {
            for claim in supported {
                skipped.push(SkippedClaim {
                    id: ClaimId::ensures(method_name, &claim.text),
                    reason: "method expression or ABI not supported in Certora rule".into(),
                    required: claim.origin == ClaimOrigin::Explicit,
                });
            }
        }
    }

    // 3. Invariant rules: base/initialization, pre-state non-vacuity witness,
    // and inductive preservation across EVERY public non-constructor entry point.
    for (inv_idx, inv) in guarantees.invariants.iter().enumerate() {
        let required = inv.origin != ClaimOrigin::Inferred;
        let inv_claim = ClaimId::invariant(&inv.display);
        if let Err(reason) = term_support(c, &inv.term) {
            skipped.push(SkippedClaim {
                id: inv_claim,
                reason: reason.into(),
                required,
            });
            continue;
        }
        // A bounded preservation step is useful evidence, but is not an
        // inductive proof unless the transition also preserves its domain.
        let mut reads = vec![];
        collect_reads(&inv.term, &mut reads);
        if inv.origin != ClaimOrigin::Explicit
            && reads.iter().any(|(name, _)| c.storage[name].ty == "i128")
        {
            skipped.push(SkippedClaim {
                id: inv_claim.clone(),
                required: false,
                reason:
                    "bounded i128 step only: closure of the pre-state domain is not established"
                        .into(),
            });
        }
        let mut missing_parts: Vec<String> = vec![];

        // 3a. Base / initialization rule (empty storage, plus __constructor if present).
        let ctor = guarantees.methods.get("__constructor");
        if let Some((init_rule, init_params, init_func, init_mem)) = build_invariant_init_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            inv_idx,
            inv,
            ctor,
            false,
        ) {
            needs_memory |= init_mem;
            rule_bodies.push((init_rule.name.clone(), init_params, init_func));
            rules.push(init_rule);
            if ctor.is_some() {
                let (reach, r_params, r_func, r_mem) = build_invariant_init_rule(
                    c,
                    &imp,
                    &fn_index,
                    &mut rule_data,
                    &mut rule_symbols,
                    inv_idx,
                    inv,
                    ctor,
                    true,
                ).ok_or_else(|| format!("verification incomplete: missing initialization witness for invariant {inv_idx}"))?;
                needs_memory |= r_mem;
                rule_bodies.push((reach.name.clone(), r_params, r_func));
                rules.push(reach);
            }
        } else {
            missing_parts.push(if ctor.is_some() {
                "__constructor".into()
            } else {
                "initial".into()
            });
        }

        // 3b. Pre-state satisfiability witness (rejects vacuous invariants like `invariant false`).
        if let Some((sat, s_params, s_func, s_mem)) =
            build_invariant_sat_rule(c, &imp, &mut rule_data, &mut rule_symbols, inv_idx, inv)
        {
            needs_memory |= s_mem;
            rule_bodies.push((sat.name.clone(), s_params, s_func));
            rules.push(sat);
        } else {
            missing_parts.push("satisfiability".into());
        }

        // 3c. Inductive step across EVERY public non-constructor entry point.
        for (method_name, method) in &guarantees.methods {
            if method_name == "__constructor" {
                continue;
            }
            if let Some((rule, params, func, mem)) = build_invariant_rule(
                c,
                &imp,
                &fn_index,
                &mut rule_data,
                &mut rule_symbols,
                inv_idx,
                inv,
                method_name,
                method,
            ) {
                needs_memory |= mem;
                rule_bodies.push((rule.name.clone(), params, func));
                rules.push(rule);
            } else {
                missing_parts.push(method_name.clone());
                skipped.push(SkippedClaim {
                    id: inv_claim.clone().at_method(method_name),
                    reason: "method parameter types not supported in Certora invariant rule".into(),
                    required,
                });
            }
        }
        if !missing_parts.is_empty() {
            skipped.push(SkippedClaim {
                id: inv_claim,
                reason: format!(
                    "partial invariant preservation only; uncovered entries: {}",
                    missing_parts.join(", ")
                ),
                required,
            });
        }
    }

    if needs_memory {
        verify_rule_memory_isolation(&parsed, &rule_data)?;
    }

    let wasm = assemble(
        &parsed,
        &extra_imports,
        rule_bodies,
        rule_data,
        needs_memory,
    )?;
    let mut hasher = Sha256::new();
    hasher.update(release_wasm);
    let release_sha256 = hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();

    Ok(Bundle {
        requirements: guarantees
            .report_claims()
            .into_iter()
            .filter(|r| r.channel != crate::guarantees::Channel::Formal)
            .collect(),
        wasm,
        release_sha256,
        rules,
        skipped,
        bounded_i128: uses_bounded_i128(c, guarantees),
    })
}

fn type_uses_i128(ty: &Type) -> bool {
    ty == "i128" || ty.children().any(type_uses_i128)
}

fn uses_bounded_i128(c: &Contract, guarantees: &Guarantees) -> bool {
    // build_scenario binds both declared parameters and fresh symbolic values
    // even when no contract signature or storage declaration mentions them.
    guarantees.rules.values().any(|rule| {
        rule.params.iter().any(|(_, ty)| type_uses_i128(ty))
            || rule
                .steps
                .iter()
                .any(|step| matches!(step, RuleStep::Symbolic { ty, .. } if type_uses_i128(ty)))
    }) || c
        .functions
        .iter()
        .any(|f| type_uses_i128(&f.output) || f.params.iter().any(|(_, ty)| type_uses_i128(ty)))
        || c.storage
            .values()
            .any(|st| type_uses_i128(&st.ty) || st.indices.iter().any(type_uses_i128))
        || c.records
            .values()
            .any(|fields| fields.iter().any(|(_, ty)| type_uses_i128(ty)))
        || c.schemas
            .values()
            .any(|schema| schema.types().iter().any(|ty| type_uses_i128(ty)))
        || c.interfaces
            .values()
            .any(|f| type_uses_i128(&f.output) || f.params.iter().any(|(_, ty)| type_uses_i128(ty)))
}

fn sanitize_id(name: &str) -> String {
    name.chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect()
}

/// Emit separate assertion and satisfiability exports, as required by Sunbeam.
/// A failed representation check must never count as a witness.
impl RuleBuilder<'_> {
    // Keep the representation fact through a let only if every alternative
    // forwards an immediate or packs an in-range literal. checked_value still
    // emits the checks on the condition and the selected branch.
    fn immediate_i128(&self, value: &RuleValue) -> bool {
        match value {
            RuleValue::If(_, a, b) => self.immediate_i128(a) && self.immediate_i128(b),
            RuleValue::Expr(Term::Param(name)) => self.immediate_i128_param(name).is_some(),
            RuleValue::Expr(Term::Literal(n)) => {
                Self::encode_literal_val(n, ValSort::I128).is_some()
            }
            _ => false,
        }
    }

    fn prepare_value(&mut self, value: &RuleValue) -> Option<()> {
        let t = match value {
            RuleValue::Word { .. } => return Some(()),
            RuleValue::Expr(t) => t,
            RuleValue::If(t, a, b) => {
                self.prepare_value(a)?;
                self.prepare_value(b)?;
                t
            }
            RuleValue::Storage { keys, fallback, .. } => {
                for k in keys.iter().chain(fallback.as_deref()) {
                    self.prepare_value(k)?;
                }
                return Some(());
            }
        };
        if contains_auth(t) {
            return None;
        }
        term_support(self.contract, t).ok()?;
        self.capture_old_reads(t)
    }

    // Produce a tagged Val. Checks stay inside the selected branch and must
    // succeed before the next release call can trap or constrain execution.
    fn scenario_value(&mut self, value: &RuleValue, ty: &str) -> Option<u32> {
        let out = self.local(ValType::I64);
        match value {
            RuleValue::Word { binding, high } => {
                self.emit(I::LocalGet(self.param_vals.get(binding)?.0));
                if *high {
                    self.seq(&[I::I64Const(32), I::I64ShrU]);
                }
                self.seq(&[
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(4),
                    I::I64Or,
                    I::LocalSet(out),
                ]);
            }
            RuleValue::If(cond, a, b) => {
                self.eval_term(cond)?;
                self.emit(I::If(BlockType::Empty));
                let yes = self.scenario_value(a, ty)?;
                self.seq(&[I::LocalGet(yes), I::LocalSet(out), I::Else]);
                let no = self.scenario_value(b, ty)?;
                self.seq(&[I::LocalGet(no), I::LocalSet(out), I::End]);
            }
            RuleValue::Storage {
                name,
                keys,
                fallback,
            } => {
                let st = self.contract.storage.get(name)?;
                let indices = keys
                    .iter()
                    .zip(&st.indices)
                    .map(|(k, t)| self.scenario_value(k, t))
                    .collect::<Option<Vec<_>>>()?;
                if let Some(default) = fallback {
                    let pre = self.result_local.is_none();
                    let (has, val) = self.emit_read_storage(name, &indices, None, pre)?;
                    self.seq(&[I::LocalGet(has), I::If(BlockType::Empty)]);
                    if !pre {
                        self.decode_val_local(val, val_sort(ty)?, false);
                        if integer(ty) {
                            self.integer_fits(ty)?;
                            self.record_check();
                        } else {
                            self.emit(I::Drop);
                        }
                    }
                    self.seq(&[I::LocalGet(val), I::LocalSet(out), I::Else]);
                    let d = self.scenario_value(default, ty)?;
                    self.seq(&[I::LocalGet(d), I::LocalSet(out), I::End]);
                } else {
                    let key = self.emit_storage_key(st, &indices)?;
                    self.seq(&[
                        I::LocalGet(key),
                        I::I64Const(st.class as i64),
                        I::Call(self.imp.has_data_fn),
                        I::LocalSet(out),
                    ]);
                }
            }
            RuleValue::Expr(Term::Param(n)) => return Some(self.param_vals.get(n)?.0),
            RuleValue::Expr(Term::Result) => return Some(self.result_local.as_ref()?.0),
            RuleValue::Expr(t) => {
                self.eval_term(t)?;
                match ty {
                    "bool" => self.emit(I::I64ExtendI32U),
                    "Address" => (),
                    _ => {
                        let (min, max, shift, tag) = match ty {
                            "u32" => (0, u32::MAX as i64, 32, 4),
                            "i32" => (i32::MIN as i64, i32::MAX as i64, 32, 5),
                            "u64" => (0, (1 << 56) - 1, 8, 6),
                            "i64" => (-(1 << 55), (1 << 55) - 1, 8, 7),
                            "i128" => (-SMALL_I128_BOUND, SMALL_I128_BOUND, 8, 11),
                            _ => return None,
                        };
                        // Check the full mathematical value before packing its low bits.
                        let words = self.pop_integer();
                        for (limit, op) in [(min, ">="), (max, "<=")] {
                            self.load_integer(words);
                            self.push_integer(limit < 0, limit.unsigned_abs().into());
                            self.integer_binary(op)?;
                            self.record_check();
                        }
                        self.seq(&[
                            I::LocalGet(words[0]),
                            I::LocalGet(words[1]),
                            I::I64Const(32),
                            I::I64Shl,
                            I::I64Or,
                            I::I64Const(shift),
                            I::I64Shl,
                            I::I64Const(tag),
                            I::I64Or,
                        ]);
                    }
                }
                self.emit(I::LocalSet(out));
            }
        }
        Some(out)
    }

    fn checked_value(&mut self, value: &RuleValue, ty: &str, witness: bool) -> Option<u32> {
        self.begin_checks();
        let val = self.scenario_value(value, ty)?;
        if self.checks_dirty {
            self.emit(I::LocalGet(self.checks_ok?));
            if witness {
                self.assume_i32();
            } else {
                self.assert_i32();
            }
        }
        Some(val)
    }
}

fn build_scenario(
    rb: &mut RuleBuilder<'_>,
    rule: &Scenario,
    indices: &BTreeMap<String, u32>,
    witness: bool,
) -> Option<()> {
    let raw = rule
        .params
        .iter()
        .map(|(_, ty)| Some(rb.add_param(param_wasm_type(ty)?)))
        .collect::<Option<Vec<_>>>()?;
    // Independent WASM inputs are symbolic. Allocate all parameters before
    // locals, but expose each fresh binding only at its declaration.
    let objects = &rb.imp.symbolic_objects;
    let fresh = rule
        .steps
        .iter()
        .filter_map(|step| match step {
            RuleStep::Symbolic { name, ty } if !objects.contains_key(ty) => Some((name, ty)),
            _ => None,
        })
        .map(|(name, ty)| Some((name, rb.add_param(param_wasm_type(ty)?))))
        .collect::<Option<BTreeMap<_, _>>>()?;
    for ((name, ty), arg) in rule.params.iter().zip(raw) {
        rb.bind_param(name, ty, arg)?;
    }
    let mut calls = rule.steps.iter().filter_map(|step| match step {
        RuleStep::Call { method, .. } => Some(method),
        _ => None,
    });
    if calls.next()? == "init" {
        // A fresh deployment has empty storage. Only accept layouts for which
        // the entire key set is enumerable, including the constructor's reads.
        for st in rb.contract.storage.values() {
            if !st.indices.is_empty() {
                return None;
            }
            let key = rb.emit_storage_key(st, &[])?;
            rb.seq(&[
                I::LocalGet(key),
                I::I64Const(st.class as i64),
                I::Call(rb.imp.has_data_fn),
                I::I64Eqz,
            ]);
            rb.assume_i32();
        }
    }
    for t in &rule.assumptions {
        rb.capture_old_reads(t)?;
        rb.begin_checks();
        rb.eval_term(t)?;
        if !witness && rb.checks_dirty {
            rb.emit(I::LocalGet(rb.checks_ok?));
            rb.assert_i32();
        }
        rb.assume_with_checks_i32();
    }
    for step in &rule.steps {
        match step {
            RuleStep::Symbolic { .. } => (),
            RuleStep::Assume(value) => rb.prepare_value(value)?,
            RuleStep::Let { value, .. } => rb.prepare_value(value)?,
            RuleStep::Call { args, .. } => {
                for v in args {
                    rb.prepare_value(v)?;
                }
            }
        }
    }
    if let RuleGoal::Assert(t) | RuleGoal::Satisfy(t) = &rule.goal {
        if contains_auth(t) && (calls.next().is_some() || matches!(rule.goal, RuleGoal::Satisfy(_)))
        {
            return None;
        }
        rb.capture_old_reads(t)?;
    }
    for (idx, step) in rule.steps.iter().enumerate() {
        let (method, args, binding) = match step {
            RuleStep::Symbolic { name, ty } => {
                if let Some(&import) = rb.imp.symbolic_objects.get(ty) {
                    let local = rb.local(ValType::I64);
                    rb.seq(&[I::Call(import), I::LocalSet(local)]);
                    rb.param_vals.insert(name.clone(), (local, ty.to_string()));
                } else {
                    rb.bind_param(name, ty, fresh[name])?;
                }
                continue;
            }
            RuleStep::Assume(value) => {
                let RuleValue::Expr(term) = value else {
                    return None;
                };
                rb.begin_checks();
                rb.eval_term(term)?;
                if !witness && rb.checks_dirty {
                    rb.emit(I::LocalGet(rb.checks_ok?));
                    rb.assert_i32();
                }
                rb.assume_with_checks_i32();
                continue;
            }
            RuleStep::Let { name, ty, value } => {
                let local = rb.checked_value(value, ty, witness)?;
                if ty != "i128" || !rb.immediate_i128(value) {
                    rb.call_results.insert(local);
                }
                rb.param_vals.insert(name.clone(), (local, ty.to_string()));
                continue;
            }
            RuleStep::Call {
                method,
                args,
                binding,
                ..
            } => (method, args, binding),
        };
        let method = if method == "init" {
            "__constructor"
        } else {
            method
        };
        let f = rb.contract.functions.iter().find(|f| f.name == method)?;
        let inputs = args
            .iter()
            .zip(&f.params)
            .map(|(arg, (_, ty))| rb.checked_value(arg, ty, witness))
            .collect::<Option<Vec<_>>>()?;
        // For rejection, prove the prefix succeeds and reaches the attempted call.
        if witness && matches!(rule.goal, RuleGoal::Reject) && idx + 1 == rule.steps.len() {
            break;
        }
        for arg in inputs {
            rb.emit(I::LocalGet(arg));
        }
        let output = f.output.to_string();
        let result = rb.local(ValType::I64);
        rb.seq(&[I::Call(*indices.get(method)?), I::LocalSet(result)]);
        if let Some(name) = binding {
            rb.call_results.insert(result);
            rb.param_vals.insert(name.clone(), (result, output.clone()));
        }
        rb.result_local = Some((result, output));
    }
    match (&rule.goal, witness) {
        (RuleGoal::Assert(t), false) => {
            rb.begin_checks();
            rb.eval_term(t)?;
            rb.assert_claim_i32();
        }
        (RuleGoal::Satisfy(t), _) => {
            rb.begin_checks();
            rb.eval_term(t)?;
            if witness {
                rb.assume_with_checks_i32();
                rb.seq(&[I::I32Const(1), I::Call(rb.imp.satisfy_fn?)]);
            } else {
                // Universal definedness check complements existential feasibility.
                rb.emit(I::Drop);
                rb.emit(I::I32Const(1));
                rb.assert_claim_i32();
            }
        }
        (_, true) => rb.seq(&[I::I32Const(1), I::Call(rb.imp.satisfy_fn?)]),
        (RuleGoal::Reject, false) => {
            rb.emit(I::I32Const(0));
            rb.assert_i32();
        }
    }
    Some(())
}

fn build_policy_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    policy: &PolicyGuarantee,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target = c.functions.iter().find(|f| f.name == policy.function)?;
    let target_idx = *fn_index.get(&policy.function)?;
    let pred_idx = *fn_index.get(&policy.predicate)?;

    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut raw_params = vec![];
    for (_, ty) in &target.params {
        raw_params.push(rb.add_param(param_wasm_type(ty)?));
    }
    let mut call_args = vec![];
    for ((name, ty), raw) in target.params.iter().zip(raw_params) {
        call_args.push(rb.bind_param(name, ty, raw)?);
    }
    // Call the policy predicate and assume it violates the guard condition.
    let pred_res = rb.local(ValType::I64);
    rb.seq(&[I::Call(pred_idx), I::LocalSet(pred_res)]);
    // For `when !paused()`, guard rejects when `paused() == true` (1).
    // For `when allowed()`, guard rejects when `allowed() == false` (0).
    let violating = if policy.negated { 1 } else { 0 };
    rb.seq(&[I::LocalGet(pred_res), I::I64Const(violating), I::I64Eq]);
    rb.assume_i32();

    // Call the guarded function; if the policy holds, execution must trap/fail
    // and never reach `assert(0)`.
    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    rb.seq(&[I::Call(target_idx), I::Drop, I::I32Const(0)]);
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let rule = Rule {
        name: format!(
            "__certora_policy_{}_{}",
            policy.index,
            sanitize_id(&policy.function)
        ),
        kind: RuleKind::Policy,
        method: "*".into(),
        claims: vec![policy.formal_id()],
        expect_violation: false,
    };
    Some((rule, params, func, mem))
}

/// Reachability witness (`expect_violation: true`) proving the violating
/// precondition of a module policy guard is satisfiable (non-vacuous).
fn build_policy_sat_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    policy: &PolicyGuarantee,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let pred_idx = *fn_index.get(&policy.predicate)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let pred_res = rb.local(ValType::I64);
    rb.seq(&[I::Call(pred_idx), I::LocalSet(pred_res)]);
    let violating = if policy.negated { 1 } else { 0 };
    rb.seq(&[I::LocalGet(pred_res), I::I64Const(violating), I::I64Eq]);
    rb.assume_i32();
    rb.emit(I::I32Const(0));
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let sign = if policy.negated { "!" } else { "" };
    let suffix = if policy.negated { "neg" } else { "pos" };
    let rule = Rule {
        name: format!(
            "__certora_policy_sat_{}_{suffix}",
            sanitize_id(&policy.predicate)
        ),
        kind: RuleKind::Reachability,
        method: "*".into(),
        claims: vec![ClaimId::witness(format!(
            "policy precondition satisfiable for {}{}()",
            sign, policy.display_pred
        ))],
        expect_violation: true,
    };
    Some((rule, params, func, mem))
}

#[allow(clippy::too_many_arguments)]
fn build_method_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    method_name: &str,
    method: &MethodGuarantees,
    claims: &[Claim],
    reachability: bool,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target_idx = *fn_index.get(method_name)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);

    // 1. Allocate rule parameters: contract params + any symbolic probe Address for indexed `unchanged`.
    let mut raw_params = vec![];
    for (_, ty) in &method.params {
        raw_params.push(rb.add_param(param_wasm_type(ty)?));
    }
    let mut unchanged_probes: Vec<(String, Option<Term>, Option<u32>)> = vec![];
    for claim in claims {
        if let ClaimKind::Unchanged { field, except } = &claim.kind {
            let st = c.storage.get(field)?;
            let probe = if st.indices.is_empty() {
                None
            } else {
                Some(rb.add_param(ValType::I64))
            };
            unchanged_probes.push((field.clone(), except.clone(), probe));
        }
    }

    // 2. Encode parameters and emit parameter validity assumptions.
    let mut call_args = vec![];
    for ((name, ty), raw) in method.params.iter().zip(raw_params) {
        call_args.push(rb.bind_param(name, ty, raw)?);
    }

    if method_name == "__constructor" {
        rb.fresh_constructor(&call_args)?;
    }

    // 3. Snapshot all `old(...)` storage reads before the call.
    for claim in claims {
        match &claim.kind {
            ClaimKind::Predicate(t) => rb.capture_old_reads(t)?,
            ClaimKind::Fits { expr, .. } => rb.capture_old_reads(expr)?,
            ClaimKind::Store { keys, value, .. } => {
                for k in keys {
                    rb.capture_old_reads(k)?;
                }
                rb.capture_old_reads(value)?;
            }
            ClaimKind::Present { field, keys } => {
                let term = Term::Read {
                    old: true,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: None,
                };
                rb.capture_old_reads(&term)?;
            }
            ClaimKind::Monotone {
                field, keys, when, ..
            } => {
                let old_read = Term::Read {
                    old: true,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: Some(Box::new(Term::Literal("0".into()))),
                };
                rb.capture_old_reads(&old_read)?;
                if let Some(cond) = when {
                    rb.capture_old_reads(cond)?;
                }
            }
            ClaimKind::Unchanged { except, .. } => {
                if let Some(ex) = except {
                    rb.capture_old_reads(ex)?;
                }
            }
            _ => return None,
        }
    }

    // 4. Snapshot all `unchanged` / `unchanged_except` slots before the call.
    for (field, except, probe_opt) in unchanged_probes {
        let key_locals = if let Some(probe) = probe_opt {
            rb.seq(&[
                I::LocalGet(probe),
                I::I64Const(255),
                I::I64And,
                I::I64Const(77),
                I::I64Eq,
            ]);
            rb.assume_i32();
            if let Some(ex) = except {
                let ex_val = rb.eval_key_val(&ex)?;
                rb.seq(&[
                    I::LocalGet(probe),
                    I::LocalGet(ex_val),
                    I::Call(rb.imp.obj_cmp_fn),
                    I::I64Const(0),
                    I::I64Ne,
                ]);
                rb.assume_i32();
            }
            vec![probe]
        } else {
            vec![]
        };
        let (old_has, old_val) = rb.emit_read_storage(&field, &key_locals, None, false)?;
        rb.old_unchanged.push((field, probe_opt, old_has, old_val));
    }

    // 5. Call the contract entry point.
    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    let res = rb.local(ValType::I64);
    rb.seq(&[I::Call(target_idx), I::LocalSet(res)]);
    if method.output != "void" {
        rb.result_local = Some((res, method.output.clone()));
    }

    if reachability {
        // Reachability witness shares the exact preconditions and call site
        // above, then asserts 0 without duplicating postcondition assertions.
        rb.emit(I::I32Const(0));
        rb.assert_i32();
    } else {
        // 6. Emit exactly one assertion per supported claim (internal tag,
        // presence, and overflow checks fold into each claim via `checks_ok`).
        for claim in claims {
            match &claim.kind {
                ClaimKind::Predicate(t) => {
                    rb.begin_checks();
                    let sort = rb.eval_term(t)?;
                    if sort != ValSort::Bool {
                        return None;
                    }
                    rb.assert_claim_i32();
                }
                ClaimKind::Fits { ty, expr } => {
                    rb.begin_checks();
                    let sort = rb.eval_term(expr)?;
                    if !is_int_sort(sort) {
                        return None;
                    }
                    rb.integer_fits(ty)?;
                    rb.assert_claim_i32();
                }
                ClaimKind::Store { field, keys, value } => {
                    rb.begin_checks();
                    let read = Term::Read {
                        old: false,
                        name: field.clone(),
                        getter: None,
                        keys: keys.clone(),
                        default: None,
                    };
                    let eq = Term::Binary("==".into(), Box::new(read), Box::new(value.clone()));
                    let sort = rb.eval_term(&eq)?;
                    if sort != ValSort::Bool {
                        return None;
                    }
                    rb.assert_claim_i32();
                }
                ClaimKind::Present { field, keys } => {
                    let ck = read_cache_key(field, keys, None);
                    let &(_, Some(has), _) = rb.old_reads.get(&ck)? else {
                        return None;
                    };
                    rb.emit(I::LocalGet(has));
                    rb.assert_i32();
                }
                ClaimKind::Monotone {
                    field,
                    keys,
                    op,
                    when,
                } => {
                    rb.begin_checks();
                    let lhs = Term::Read {
                        old: false,
                        name: field.clone(),
                        getter: None,
                        keys: keys.clone(),
                        default: Some(Box::new(Term::Literal("0".into()))),
                    };
                    let rhs = Term::Read {
                        old: true,
                        name: field.clone(),
                        getter: None,
                        keys: keys.clone(),
                        default: Some(Box::new(Term::Literal("0".into()))),
                    };
                    let cmp = Term::Binary(op.clone(), Box::new(lhs), Box::new(rhs));
                    let full = if let Some(cond) = when {
                        // cond => cmp  <=>  !cond || cmp
                        Term::Binary(
                            "||".into(),
                            Box::new(Term::Unary("!".into(), Box::new(cond.clone()))),
                            Box::new(cmp),
                        )
                    } else {
                        cmp
                    };
                    let sort = rb.eval_term(&full)?;
                    if sort != ValSort::Bool {
                        return None;
                    }
                    rb.assert_claim_i32();
                }
                ClaimKind::Unchanged { .. } => {}
                _ => return None,
            }
        }

        // 7. Assert every captured `unchanged` slot still matches pre-state
        // in one combined assertion per claim: `(old_has == new_has) && (!old_has || old_val == new_val)`.
        let probes = std::mem::take(&mut rb.old_unchanged);
        for (field, probe_opt, old_has, old_val) in probes {
            let key_locals = probe_opt.into_iter().collect::<Vec<_>>();
            let (new_has, new_val) = rb.emit_read_storage(&field, &key_locals, None, false)?;
            rb.seq(&[
                I::LocalGet(old_has),
                I::LocalGet(new_has),
                I::I32Eq,
                I::LocalGet(old_has),
                I::I32Eqz,
                I::LocalGet(old_val),
                I::LocalGet(new_val),
                I::I64Eq,
                I::I32Or,
                I::I32And,
            ]);
            rb.assert_i32();
        }
    }

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let prefix = if reachability {
        "__certora_reach"
    } else {
        "__certora_method"
    };
    let rule = Rule {
        name: format!("{prefix}_{}", sanitize_id(method_name)),
        kind: if reachability {
            RuleKind::Reachability
        } else {
            RuleKind::Method
        },
        method: method_name.into(),
        claims: claims
            .iter()
            .map(|cl| ClaimId::ensures(method_name, &cl.text))
            .collect(),
        expect_violation: reachability,
    };
    Some((rule, params, func, mem))
}

/// Base/initialization rule for an invariant: starts from empty contract storage
/// (for all storage slots touched by the invariant and constructor) and either
/// asserts the invariant directly (constructorless) or calls `__constructor`
/// before asserting the invariant (or `assert(0)` when `reachability` is true).
#[allow(clippy::too_many_arguments)]
fn build_invariant_init_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
    ctor: Option<&MethodGuarantees>,
    reachability: bool,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut ctor_raw = vec![];
    if let Some(m) = ctor {
        for (name, ty) in &m.params {
            ctor_raw.push((name.clone(), ty.clone(), rb.add_param(param_wasm_type(ty)?)));
        }
    }
    let mut binder_names = BTreeSet::new();
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        let unique = if ctor.is_some_and(|m| m.params.iter().any(|(p, _)| p == bname)) {
            format!("$inv_{bname}")
        } else {
            bname.clone()
        };
        binder_names.insert((bname.clone(), unique.clone()));
        raw_binders.push((unique, bty.clone(), rb.add_param(param_wasm_type(bty)?)));
    }
    let mut call_args = vec![];
    for (name, ty, raw) in ctor_raw {
        let val = rb.bind_param(&name, &ty, raw)?;
        call_args.push(val);
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }

    let renamed = rename_params(&inv.term, &binder_names);
    // Assume fresh empty storage for every slot read by the invariant.
    let mut reads = vec![];
    collect_reads(&renamed, &mut reads);
    for (field, keys) in reads {
        let st = c.storage.get(&field)?;
        let key_locals = rb.storage_indices(st, &keys)?;
        let key_val = rb.emit_storage_key(st, &key_locals)?;
        rb.seq(&[
            I::LocalGet(key_val),
            I::I64Const(st.class as i64),
            I::Call(rb.imp.has_data_fn),
            I::I64Eqz,
        ]);
        rb.assume_i32();
    }
    if ctor.is_some() {
        rb.fresh_constructor(&call_args)?;
        let target_idx = *fn_index.get("__constructor")?;
        for arg in call_args {
            rb.emit(I::LocalGet(arg));
        }
        rb.seq(&[I::Call(target_idx), I::Drop]);
    }

    if reachability {
        rb.emit(I::I32Const(0));
        rb.assert_i32();
    } else {
        rb.begin_checks();
        rb.require_i128_closure = inv.origin == ClaimOrigin::Explicit;
        let post_sort = rb.eval_term(&renamed)?;
        if post_sort != ValSort::Bool {
            return None;
        }
        rb.assert_claim_i32();
    }

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let name = if reachability {
        format!("__certora_inv_{inv_idx}_init_reach")
    } else {
        format!("__certora_inv_{inv_idx}_init")
    };
    let rule = Rule {
        name,
        kind: if reachability {
            RuleKind::Reachability
        } else {
            RuleKind::Invariant
        },
        method: if ctor.is_some() {
            "__constructor".into()
        } else {
            "*".into()
        },
        claims: vec![ClaimId::invariant(&inv.display)],
        expect_violation: reachability,
    };
    Some((rule, params, func, mem))
}

/// Pre-state satisfiability witness (`expect_violation: true`) proving an
/// invariant's precondition is non-vacuous (rejects `invariant false`).
fn build_invariant_sat_rule(
    c: &Contract,
    imp: &Imports,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        raw_binders.push((
            bname.clone(),
            bty.clone(),
            rb.add_param(param_wasm_type(bty)?),
        ));
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }
    let pre_term = mark_old(&inv.term);
    rb.capture_old_reads(&pre_term)?;
    rb.begin_checks();
    let pre_sort = rb.eval_term(&pre_term)?;
    if pre_sort != ValSort::Bool {
        return None;
    }
    rb.assume_with_checks_i32();
    rb.emit(I::I32Const(0));
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let rule = Rule {
        name: format!("__certora_inv_{inv_idx}_sat"),
        kind: RuleKind::Reachability,
        method: "*".into(),
        claims: vec![ClaimId::invariant(&inv.display)],
        expect_violation: true,
    };
    Some((rule, params, func, mem))
}

fn collect_reads(term: &Term, out: &mut Vec<(String, Vec<Term>)>) {
    match term {
        Term::OldAddressField { storage, .. } | Term::AddressField { storage, .. } => {
            out.push((storage.clone(), vec![]))
        }
        Term::If(c, a, b) => {
            for t in [c, a, b] {
                collect_reads(t, out);
            }
        }
        Term::Present { name, keys, .. } | Term::Read { name, keys, .. } => {
            out.push((name.clone(), keys.clone()));
            for k in keys {
                collect_reads(k, out);
            }
        }
        Term::Authorized(inner, _) | Term::Unary(_, inner) => collect_reads(inner, out),
        Term::Binary(_, a, b) => {
            collect_reads(a, out);
            collect_reads(b, out);
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn build_invariant_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
    method_name: &str,
    method: &MethodGuarantees,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target_idx = *fn_index.get(method_name)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);

    // Avoid name collisions between method params and invariant binders.
    let mut binder_names = BTreeSet::new();
    let mut raw_params = vec![];
    for (name, ty) in &method.params {
        raw_params.push((name.clone(), ty.clone(), rb.add_param(param_wasm_type(ty)?)));
    }
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        let unique = if method.params.iter().any(|(p, _)| p == bname) {
            format!("$inv_{bname}")
        } else {
            bname.clone()
        };
        binder_names.insert((bname.clone(), unique.clone()));
        raw_binders.push((unique, bty.clone(), rb.add_param(param_wasm_type(bty)?)));
    }

    let mut call_args = vec![];
    for (name, ty, raw) in raw_params {
        call_args.push(rb.bind_param(&name, &ty, raw)?);
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }

    let renamed = rename_params(&inv.term, &binder_names);
    let pre_term = mark_old(&renamed);
    rb.capture_old_reads(&pre_term)?;
    rb.begin_checks();
    let pre_sort = rb.eval_term(&pre_term)?;
    if pre_sort != ValSort::Bool {
        return None;
    }
    // Arithmetic overflow in the premise must not shrink the induction domain.
    if rb.checks_dirty {
        rb.emit(I::LocalGet(rb.checks_ok?));
        rb.assert_i32();
    }
    rb.assume_i32();

    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    rb.seq(&[I::Call(target_idx), I::Drop]);

    rb.begin_checks();
    rb.require_i128_closure = inv.origin == ClaimOrigin::Explicit;
    let post_sort = rb.eval_term(&renamed)?;
    if post_sort != ValSort::Bool {
        return None;
    }
    rb.assert_claim_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let rule = Rule {
        name: format!("__certora_inv_{inv_idx}_{}", sanitize_id(method_name)),
        kind: RuleKind::Invariant,
        method: method_name.into(),
        claims: vec![ClaimId::invariant(&inv.display)],
        expect_violation: false,
    };
    Some((rule, params, func, mem))
}

fn rename_params(term: &Term, map: &BTreeSet<(String, String)>) -> Term {
    match term {
        Term::If(c, a, b) => Term::If(
            Box::new(rename_params(c, map)),
            Box::new(rename_params(a, map)),
            Box::new(rename_params(b, map)),
        ),
        Term::Present { old, name, keys } => Term::Present {
            old: *old,
            name: name.clone(),
            keys: keys.iter().map(|k| rename_params(k, map)).collect(),
        },
        Term::Param(name) => {
            let new_name = map
                .iter()
                .find(|(old, _)| old == name)
                .map_or(name.clone(), |(_, new)| new.clone());
            Term::Param(new_name)
        }
        Term::Read {
            old,
            name,
            getter,
            keys,
            default,
        } => Term::Read {
            old: *old,
            name: name.clone(),
            getter: getter.clone(),
            keys: keys.iter().map(|k| rename_params(k, map)).collect(),
            default: default.as_ref().map(|d| Box::new(rename_params(d, map))),
        },
        Term::Authorized(who, opt) => Term::Authorized(Box::new(rename_params(who, map)), *opt),
        Term::Unary(op, x) => Term::Unary(op.clone(), Box::new(rename_params(x, map))),
        Term::Binary(op, x, y) => Term::Binary(
            op.clone(),
            Box::new(rename_params(x, map)),
            Box::new(rename_params(y, map)),
        ),
        other => other.clone(),
    }
}

fn mark_old(term: &Term) -> Term {
    match term {
        Term::If(c, a, b) => Term::If(
            Box::new(mark_old(c)),
            Box::new(mark_old(a)),
            Box::new(mark_old(b)),
        ),
        Term::Present { name, keys, .. } => Term::Present {
            old: true,
            name: name.clone(),
            keys: keys.iter().map(mark_old).collect(),
        },
        Term::AddressField { storage, field } => Term::OldAddressField {
            storage: storage.clone(),
            field: field.clone(),
        },
        Term::Read {
            name,
            getter,
            keys,
            default,
            ..
        } => Term::Read {
            old: true,
            name: name.clone(),
            getter: getter.clone(),
            keys: keys.iter().map(mark_old).collect(),
            default: default.as_ref().map(|d| Box::new(mark_old(d))),
        },
        Term::Authorized(who, opt) => Term::Authorized(Box::new(mark_old(who)), *opt),
        Term::Unary(op, x) => Term::Unary(op.clone(), Box::new(mark_old(x))),
        Term::Binary(op, x, y) => {
            Term::Binary(op.clone(), Box::new(mark_old(x)), Box::new(mark_old(y)))
        }
        other => other.clone(),
    }
}
