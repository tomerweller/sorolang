//! Low-level WASM builder for Certora verification rules, storage reads,
//! parameter encoding, and value decoding.
use super::{
    BuiltRule, I64_TAGS, I128_TAGS, Imports, U64_TAGS, ValSort, input_tags, is_int_sort,
    read_cache_key,
};
use crate::{
    certora::{RULE_DATA_BASE, RULE_KEY_CAPACITY, RULE_SCRATCH, Rule, SMALL_I128_BOUND},
    ir::{Contract, Literal, Type},
    spec::Term,
    syntax::{Storage, StorageKey},
};
use soroban_env_common::{Symbol, Tag, Val};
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
    let val: Val = sym.into();
    Some(val.get_payload() as i64)
}

fn u32_const(n: u32) -> I<'static> {
    I::I64Const(Val::from_u32(n).to_val().get_payload() as i64)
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
    /// Most recent raw i128 storage read, used only to choose a case split.
    pub(super) last_i128: Option<u32>,
    /// One snapshot per state, keyed by `(field, keys, default)`.
    pub(super) snapshots: BTreeMap<ReadKey, ReadSlot>,
    /// Postcondition slots whose initial values come from the symbolic host.
    pub(super) initial_tags: BTreeSet<(String, Vec<Term>)>,
    pub(super) old_presence: BTreeMap<ReadKey, u32>,
    pub(super) old_addresses: BTreeMap<(String, String), (u32, u32)>,
    pub(super) result_local: Option<(u32, Type)>,
    /// Accumulated `i32` (0/1) flag for internal checks (post-state tag checks,
    /// bare storage presence, and integer overflow checks) folded into each
    /// top-level claim's single `CERTORA_assert_c`.
    checks_ok: Option<u32>,
    checks_dirty: bool,
    pub(super) reads: ReadMode,
    needs_memory: bool,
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
            last_i128: None,
            snapshots: BTreeMap::new(),
            initial_tags: BTreeSet::new(),
            old_presence: BTreeMap::new(),
            old_addresses: BTreeMap::new(),
            result_local: None,
            checks_ok: None,
            checks_dirty: false,
            reads: ReadMode::PreState,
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

    // A witness must reach the call with defined inputs. The safety rule
    // proves definedness before an assumption or a call can filter that path.
    pub(super) fn emit_checks(&mut self, witness: bool) {
        if self.checks_dirty {
            self.emit(I::LocalGet(self.checks_ok.expect("checks_ok initialized")));
            if witness {
                self.assume_i32();
            } else {
                self.assert_i32();
            }
        }
    }

    pub(super) fn include_checks(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
    }

    pub(super) fn assert_claim_i32(&mut self) {
        self.include_checks();
        self.assert_i32();
    }

    pub(super) fn assume_with_checks_i32(&mut self) {
        self.include_checks();
        self.assume_i32();
    }

    /// Encode a rule parameter into a canonical Soroban `Val` local and emit
    /// its validity assumptions.
    pub(super) fn bind_param(&mut self, name: &str, ty: &Type, raw: u32) -> Option<u32> {
        let val = match ty {
            Type::U32 | Type::I32 => {
                let val = self.local(ValType::I64);
                let tag = if *ty == Type::U32 {
                    Tag::U32Val
                } else {
                    Tag::I32Val
                };
                self.seq(&[
                    I::LocalGet(raw),
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(tag as i64),
                    I::I64Or,
                    I::LocalSet(val),
                ]);
                val
            }
            Type::Bool => {
                let val = self.local(ValType::I64);
                self.seq(&[I::LocalGet(raw), I::I32Const(1), I::I32LeU]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw), I::I64ExtendI32U, I::LocalSet(val)]);
                val
            }
            _ => {
                self.assume_input(ty, raw)?;
                raw
            }
        };
        self.param_vals.insert(name.into(), (val, ty.clone()));
        Some(val)
    }

    pub(super) fn has_tag(&mut self, local: u32, tag: Tag) {
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(255),
            I::I64And,
            I::I64Const(tag as i64),
            I::I64Eq,
        ]);
    }

    // Test the representation without interpreting an opaque handle. A
    // forwarded integer already has the full range of its tagged wire type.
    pub(super) fn valid_val(&mut self, ty: &Type, local: u32) -> Option<()> {
        match ty {
            Type::U32 => self.has_word_tag(local, Tag::U32Val),
            Type::I32 => self.has_word_tag(local, Tag::I32Val),
            Type::Bool => self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]),
            _ => {
                let (&first, rest) = input_tags(ty).split_first()?;
                self.has_tag(local, first);
                for &tag in rest {
                    self.has_tag(local, tag);
                    self.emit(I::I32Or);
                }
            }
        }
        Some(())
    }

    fn has_word_tag(&mut self, local: u32, tag: Tag) {
        self.seq(&[
            I::LocalGet(local),
            I::I32WrapI64,
            I::I32Const(tag as i32),
            I::I32Eq,
        ]);
    }

    fn assume_input(&mut self, ty: &Type, local: u32) -> Option<()> {
        if self.imp.bounded_i128 && *ty == Type::I128 {
            self.small_i128(local, Self::assume_i32);
        } else {
            self.valid_val(ty, local)?;
            self.assume_i32();
        }
        Some(())
    }

    fn small_i128(&mut self, local: u32, check: fn(&mut Self)) {
        self.has_tag(local, Tag::I128Small);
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

    pub(super) fn emit_symbol(&mut self, text: &str) -> Option<()> {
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
            u32_const(pos as u32),
            u32_const(text.len() as u32),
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
                self.seq(&[u32_const(*value), I::LocalSet(key_val)]);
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
        self.emit_vector(tag.map(String::as_str), key_locals, key_val)
    }

    pub(super) fn emit_vector(
        &mut self,
        tag: Option<&str>,
        key_locals: &[u32],
        key_val: u32,
    ) -> Option<u32> {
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
            u32_const(RULE_SCRATCH as u32),
            u32_const(arity as u32),
            I::Call(self.imp.vec_from_mem_fn),
            I::LocalSet(key_val),
        ]);
        Some(key_val)
    }

    pub(super) fn has_data(&mut self, st: &Storage, key: u32) {
        self.seq(&[
            I::LocalGet(key),
            I::I64Const(st.class as i64),
            I::Call(self.imp.has_data_fn),
        ]);
    }

    pub(super) fn assume_empty(&mut self, st: &Storage, key: u32) {
        self.has_data(st, key);
        self.emit(I::I64Eqz);
        self.assume_i32();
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
        self.has_data(st, key);
        if st.ty == Type::I128 {
            self.last_i128 = Some(val);
        }
        self.seq(&[
            I::I32WrapI64,
            I::LocalTee(has),
            I::If(BlockType::Empty),
            I::LocalGet(key),
            I::I64Const(st.class as i64),
            I::Call(self.imp.get_data_fn),
            I::LocalSet(val),
        ]);
        if assume_valid {
            self.assume_input(&st.ty, val)?;
        }
        if self.imp.bounded_i128 && self.reads == ReadMode::InvariantPost && st.ty == Type::I128 {
            self.small_i128(val, Self::record_check);
        }
        if let Some(def) = default_val {
            self.seq(&[I::Else, I::I64Const(def), I::LocalSet(val)]);
        }
        self.emit(I::End);
        Some((has, val))
    }

    pub(in crate::certora) fn encode_literal_val(
        lit: &str,
        sort: ValSort,
        bounded_i128: bool,
    ) -> Option<i64> {
        let value = match sort {
            ValSort::Bool => Literal::Bool(lit.parse().ok()?),
            ValSort::U32 => Literal::U32(lit.parse().ok()?),
            ValSort::I32 => Literal::I32(lit.parse().ok()?),
            ValSort::U64 => Literal::U64(lit.parse().ok()?),
            ValSort::I64 => Literal::I64(lit.parse().ok()?),
            ValSort::I128 => Literal::I128(lit.parse().ok()?),
            ValSort::Address => return None,
        };
        Self::literal_word(&value, bounded_i128)
    }

    pub(super) fn literal_word(lit: &Literal, bounded_i128: bool) -> Option<i64> {
        match *lit {
            Literal::Symbol(ref s) => return symbol_small(s),
            Literal::Bool(_)
            | Literal::U32(_)
            | Literal::I32(_)
            | Literal::U64(_)
            | Literal::I64(_) => (),
            Literal::I128(n) if !bounded_i128 || n.unsigned_abs() <= SMALL_I128_BOUND as u128 => (),
            _ => return None,
        }
        crate::backend::immediate(lit)
    }

    pub(super) fn eval_key_val(&self, key: &Term) -> Option<u32> {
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
        self.has_data(st, key);
        self.emit(I::I32WrapI64);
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
        self.seq(&[I::LocalGet(has), I::If(BlockType::Empty)]);
        self.has_tag(map, Tag::MapObject);
        if before {
            self.assume_i32();
        } else {
            self.record_check();
        }
        self.emit(I::LocalGet(map));
        self.emit_symbol(field)?;
        self.seq(&[I::Call(self.imp.map_get_fn?), I::LocalSet(address)]);
        if before {
            self.assume_input(&Type::Address, address)?;
        }
        self.emit(I::End);
        Some((has, address))
    }

    // Leave the low word on the stack. For i128, also set the high word,
    // sign-extending an immediate or reading the other half of the object.
    fn decode_integer(
        &mut self,
        local: u32,
        [small, object]: [Tag; 2],
        shift: I<'static>,
        decode: u32,
        high: Option<u32>,
    ) {
        let out = self.local(ValType::I64);
        self.has_tag(local, small);
        self.seq(&[
            I::If(BlockType::Empty),
            I::LocalGet(local),
            I::I64Const(8),
            shift,
        ]);
        if let Some(hi) = high {
            self.seq(&[
                I::LocalTee(out),
                I::I64Const(63),
                I::I64ShrS,
                I::LocalSet(hi),
            ]);
        } else {
            self.emit(I::LocalSet(out));
        }
        self.emit(I::Else);
        self.has_tag(local, object);
        self.seq(&[
            I::If(BlockType::Empty),
            I::LocalGet(local),
            I::Call(decode),
            I::LocalSet(out),
        ]);
        if let Some(hi) = high {
            self.seq(&[
                I::LocalGet(local),
                I::Call(self.imp.i128_hi64_fn),
                I::LocalSet(hi),
            ]);
        }
        self.seq(&[I::Else, I::I64Const(0), I::LocalSet(out), I::I32Const(0)]);
        self.record_check();
        self.seq(&[I::End, I::End, I::LocalGet(out)]);
    }

    pub(super) fn decode_val_local(&mut self, local: u32, sort: ValSort, known_small: bool) {
        let mut high = None;
        match sort {
            ValSort::U32 => {
                if !known_small {
                    self.has_word_tag(local, Tag::U32Val);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrU]);
            }
            ValSort::I32 => {
                if !known_small {
                    self.has_word_tag(local, Tag::I32Val);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrS]);
            }
            ValSort::I128 if known_small && self.imp.bounded_i128 => {
                self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
            }
            ValSort::U64 => {
                self.decode_integer(local, U64_TAGS, I::I64ShrU, self.imp.obj_to_u64_fn, None)
            }
            ValSort::I64 => {
                self.decode_integer(local, I64_TAGS, I::I64ShrS, self.imp.obj_to_i64_fn, None)
            }
            ValSort::I128 => {
                high = Some(self.local(ValType::I64));
                self.decode_integer(local, I128_TAGS, I::I64ShrS, self.imp.i128_lo64_fn, high);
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
                    self.has_tag(local, Tag::AddressObject);
                    self.record_check();
                }
                self.emit(I::LocalGet(local));
            }
        }
        if is_int_sort(sort) {
            self.extend_integer(sort, high);
        }
    }

    pub(super) fn build(self, rule: Rule) -> BuiltRule {
        let needs_memory = self.needs_memory;
        let (params, body) = self.finish();
        BuiltRule {
            rule,
            params,
            body,
            needs_memory,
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
