//! Specification term and scenario value lowering for Certora rules.
use super::{
    RuleBuilder, ValSort, arithmetic,
    builder::{ReadMode, ReadSlot},
    is_int_sort, param_wasm_type, read_cache_key, val_sort,
};
use crate::{
    certora::{
        SMALL_I128_BOUND,
        support::{WIDE_ABI, key_shape_support, term_support},
    },
    ir::Type,
    spec::{RuleValue, Term},
    syntax::{BinaryOp, UnaryOp},
};
use soroban_env_common::Tag;
use wasm_encoder::{BlockType, Instruction as I, ValType};

impl RuleBuilder<'_> {
    fn read_slot(
        &mut self,
        name: &str,
        keys: &[Term],
        default: Option<&Term>,
        pre: bool,
    ) -> Option<ReadSlot> {
        let st = self.contract.storage.get(name)?;
        let sort = val_sort(&st.ty)?;
        let key_locals = self.storage_indices(st, keys)?;
        let fallback = match default {
            Some(Term::Literal(lit)) => {
                Some(Self::encode_literal_val(lit, sort, self.imp.bounded_i128)?)
            }
            Some(_) => return None,
            None => None,
        };
        let (has, val) = self.emit_read_storage(name, &key_locals, fallback, pre)?;
        Some((val, default.is_none().then_some(has), sort))
    }

    fn observed_slot(
        &mut self,
        old: bool,
        name: &str,
        keys: &[Term],
        default: Option<&Term>,
    ) -> Option<ReadSlot> {
        if self.reads.snapshot(old) {
            self.snapshots
                .get(&read_cache_key(name, keys, default))
                .copied()
        } else {
            self.read_slot(name, keys, default, self.reads.assume_valid(old))
        }
    }

    /// Capture `old` reads before a call, or all reads of an invariant at
    /// one ledger boundary. Both branches contribute to the induction domain.
    pub(super) fn capture_reads(&mut self, term: &Term) -> Option<()> {
        match term {
            Term::If(c, a, b) => {
                self.capture_reads(c)?;
                self.capture_reads(a)?;
                self.capture_reads(b)
            }
            Term::Present { old, name, keys } => {
                for k in keys {
                    self.capture_reads(k)?;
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
            Term::AddressField { old: false, .. } => Some(()),
            Term::AddressField {
                old: true,
                storage,
                field,
            } => {
                let key = (storage.clone(), field.clone());
                if self.old_addresses.contains_key(&key) {
                    return Some(());
                }
                let snapshot = self.address_field(storage, field, true)?;
                self.old_addresses.insert(key, snapshot);
                Some(())
            }
            Term::Read {
                old,
                name,
                keys,
                default,
                ..
            } => {
                for k in keys.iter().chain(default.as_deref()) {
                    self.capture_reads(k)?;
                }
                if self.reads.snapshot(*old) {
                    let key = read_cache_key(name, keys, default.as_deref());
                    if !self.snapshots.contains_key(&key) {
                        let pre = self.reads.assume_valid(*old);
                        let slot = self.read_slot(name, keys, default.as_deref(), pre)?;
                        self.snapshots.insert(key, slot);
                    }
                } else if self.reads == ReadMode::PreState {
                    self.initial_tags.insert((name.clone(), keys.clone()));
                }
                Some(())
            }
            Term::Authorized(who) | Term::Unary(_, who) => self.capture_reads(who),
            Term::Binary(_, a, b) => {
                self.capture_reads(a)?;
                self.capture_reads(b)
            }
            Term::Literal(_) | Term::Param(_) | Term::Result => Some(()),
        }
    }

    fn immediate_i128_param(&self, name: &str) -> Option<u32> {
        let (local, ty) = self.param_vals.get(name)?;
        (self.imp.bounded_i128 && *ty == Type::I128 && !self.call_results.contains(local))
            .then_some(*local)
    }

    // Each immediate i128 has a signed 56-bit payload. With at most 128
    // leaves, every +/- subtree has magnitude <= 2^62, even before applying
    // the tighter input bound. Do not include optional reads (presence
    // check), post-state values or call results (may be full-width objects).
    fn small_sum(&self, t: &Term, ops: &mut Vec<I<'static>>, budget: &mut usize) -> Option<()> {
        let local = match t {
            Term::Binary(op, a, b) if matches!(op, BinaryOp::Add | BinaryOp::Sub) => {
                self.small_sum(a, ops, budget)?;
                self.small_sum(b, ops, budget)?;
                ops.push(if *op == BinaryOp::Add {
                    I::I64Add
                } else {
                    I::I64Sub
                });
                return Some(());
            }
            Term::Read {
                old,
                name,
                keys,
                default,
                ..
            } if *old || self.reads == ReadMode::InvariantPre => {
                let key = read_cache_key(name, keys, default.as_deref());
                let &(val, None, ValSort::I128) = self.snapshots.get(&key)? else {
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

    // Only the selected arm contributes expression checks. Invariant snapshots
    // still cover every referenced slot before evaluating the condition.
    fn conditional(&mut self, cond: &Term, yes: &Term, no: &Term) -> Option<ValSort> {
        self.eval_term(cond)?;
        self.emit(I::If(BlockType::Empty));
        let sort = self.eval_term(yes)?;
        if is_int_sort(sort) {
            let words = self.pop_integer();
            self.emit(I::Else);
            self.eval_term(no)?;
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
            self.eval_term(no)?;
            self.seq(&[I::LocalSet(out), I::End, I::LocalGet(out)]);
            Some(sort)
        }
    }

    fn binding(&self, term: &Term) -> Option<&(u32, Type)> {
        match term {
            Term::Param(name) => self.param_vals.get(name),
            Term::Result => self.result_local.as_ref(),
            _ => None,
        }
    }

    /// Evaluate a `Term` into a decoded value on the WASM stack:
    /// - `Bool`: `i32` (0 or 1)
    /// - integers: four base-2^32 digits and a sign word (see arithmetic)
    /// - `Address`: tagged `i64` Val
    pub(super) fn eval_term(&mut self, term: &Term) -> Option<ValSort> {
        match term {
            Term::AddressField { .. } => None, // Only valid inside authorized.
            Term::Present { old, name, keys } => {
                if *old {
                    let has = *self.old_presence.get(&read_cache_key(name, keys, None))?;
                    self.emit(I::LocalGet(has));
                } else {
                    self.presence(name, keys)?;
                }
                Some(ValSort::Bool)
            }
            Term::If(c, a, b) => self.conditional(c, a, b),
            Term::Binary(BinaryOp::And, a, b) => {
                self.conditional(a, b, &Term::Literal("false".into()))
            }
            Term::Binary(BinaryOp::Or, a, b) => {
                self.conditional(a, &Term::Literal("true".into()), b)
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
            Term::Param(_) | Term::Result => {
                let (local, ty) = self.binding(term)?;
                let sort = val_sort(ty)?;
                // A scenario binding may hold an object returned by a prior call.
                let known = matches!(term, Term::Param(_)) && !self.call_results.contains(local);
                self.decode_val_local(*local, sort, known);
                Some(sort)
            }
            Term::Read {
                old,
                name,
                keys,
                default,
                ..
            } => {
                let pre = self.reads.assume_valid(*old);
                let (val, presence, sort) =
                    self.observed_slot(*old, name, keys, default.as_deref())?;
                if let Some(has) = presence {
                    self.emit(I::LocalGet(has));
                    self.record_check();
                }
                let bounded = self.reads == ReadMode::InvariantPost && sort == ValSort::I128;
                self.decode_val_local(val, sort, pre || bounded);
                Some(sort)
            }
            Term::Authorized(who) => {
                let snapshot = match who.as_ref() {
                    Term::Read {
                        old,
                        name,
                        keys,
                        default: None,
                        ..
                    } => {
                        let (val, Some(has), ValSort::Address) =
                            self.observed_slot(*old, name, keys, None)?
                        else {
                            return None;
                        };
                        Some((has, val))
                    }
                    Term::AddressField {
                        old: true,
                        storage,
                        field,
                    } => Some(*self.old_addresses.get(&(storage.clone(), field.clone()))?),
                    Term::AddressField {
                        old: false,
                        storage,
                        field,
                    } => Some(self.address_field(storage, field, false)?),
                    _ => None,
                };
                if let Some((has, val)) = snapshot {
                    // An absent address must yield false without a trapping lookup.
                    let out = self.local(ValType::I32);
                    self.emit(I::LocalGet(has));
                    self.has_tag(val, Tag::AddressObject);
                    self.seq(&[
                        I::I32And,
                        I::If(BlockType::Empty),
                        I::LocalGet(val),
                        I::Call(self.imp.requested_fn),
                        I::I32WrapI64,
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
                self.seq(&[I::Call(self.imp.requested_fn), I::I32WrapI64]);
                Some(ValSort::Bool)
            }
            Term::Unary(op, inner) => {
                let sort = self.eval_term(inner)?;
                match op {
                    UnaryOp::Not if sort == ValSort::Bool => {
                        self.emit(I::I32Eqz);
                        Some(ValSort::Bool)
                    }
                    UnaryOp::Neg if is_int_sort(sort) => {
                        self.negate_integer();
                        Some(ValSort::I128)
                    }
                    _ => None,
                }
            }
            Term::Binary(op, lhs, rhs) => {
                if self.imp.bounded_i128 && matches!(op, BinaryOp::Add | BinaryOp::Sub) {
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
                match op {
                    _ if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(match op {
                            BinaryOp::Eq => I::I32Eq,
                            BinaryOp::Ne => I::I32Ne,
                            BinaryOp::Lt => I::I32LtU,
                            BinaryOp::Gt => I::I32GtU,
                            BinaryOp::Le => I::I32LeU,
                            BinaryOp::Ge => I::I32GeU,
                            _ => return None,
                        });
                        Some(ValSort::Bool)
                    }
                    BinaryOp::Eq | BinaryOp::Ne
                        if ls == ValSort::Address && rs == ValSort::Address =>
                    {
                        self.emit(I::Call(self.imp.obj_cmp_fn));
                        self.emit(if *op == BinaryOp::Eq {
                            I::I64Eqz
                        } else {
                            I::I64Const(0)
                        });
                        if *op == BinaryOp::Ne {
                            self.emit(I::I64Ne);
                        }
                        Some(ValSort::Bool)
                    }
                    _ if is_int_sort(ls) && is_int_sort(rs) => self.integer_binary(*op),
                    _ => None,
                }
            }
        }
    }

    // Keep the representation fact through a let only if every alternative
    // forwards an immediate or packs an in-range literal. checked_value still
    // emits the checks on the condition and the selected branch.
    pub(super) fn immediate_i128(&self, value: &RuleValue) -> bool {
        match value {
            RuleValue::If(_, a, b) => self.immediate_i128(a) && self.immediate_i128(b),
            RuleValue::Expr(Term::Param(name)) => self.immediate_i128_param(name).is_some(),
            RuleValue::Expr(Term::Literal(n)) => {
                Self::encode_literal_val(n, ValSort::I128, self.imp.bounded_i128).is_some()
            }
            _ => false,
        }
    }

    // Check each source obligation while collecting its pre-call snapshots.
    pub(super) fn prepare_term(&mut self, t: &Term) -> Result<(), &'static str> {
        term_support(self.contract, t, self.imp.bounded_i128)?;
        self.capture_reads(t)
            .ok_or("cannot snapshot pre-state storage")
    }

    pub(super) fn prepare_value(&mut self, value: &RuleValue) -> Result<(), &'static str> {
        let t = match value {
            RuleValue::Word { .. } => return Ok(()),
            RuleValue::Expr(t) => t,
            RuleValue::If(t, a, b) => {
                self.prepare_value(a)?;
                self.prepare_value(b)?;
                t
            }
            RuleValue::Storage {
                name,
                keys,
                fallback,
            } => {
                let st = self
                    .contract
                    .storage
                    .get(name)
                    .ok_or("unknown storage field")?;
                key_shape_support(st)?;
                if fallback.is_some() && param_wasm_type(&st.ty).is_none() {
                    return Err(if st.ty.is_integer() {
                        WIDE_ABI
                    } else {
                        "storage value type not supported in Certora rule"
                    });
                }
                for k in keys.iter().chain(fallback.as_deref()) {
                    self.prepare_value(k)?;
                }
                if fallback.is_some()
                    && let Some(indices) = keys
                        .iter()
                        .map(|key| match key {
                            RuleValue::Expr(t) => Some(t.clone()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                {
                    self.initial_tags.insert((name.clone(), indices));
                }
                return Ok(());
            }
        };
        self.prepare_term(t)
    }

    // A previous call may have returned a wide integer. Raw forwarding is
    // valid, but evaluating a predicate or arithmetic requires decoding it.
    pub(super) fn scenario_term(&mut self, t: &Term) -> Result<(), &'static str> {
        if self.eval_term(t).is_some() {
            return Ok(());
        }
        let wide = t.any(&|term| {
            self.binding(term)
                .is_some_and(|(_, ty)| ty.is_integer() && val_sort(ty).is_none())
        });
        Err(if wide {
            WIDE_ABI
        } else {
            "unsupported rule expression"
        })
    }

    // Produce a tagged Val. Checks stay inside the selected branch and must
    // succeed before the next release call can trap or constrain execution.
    fn scenario_value(&mut self, value: &RuleValue, ty: &Type) -> Result<u32, &'static str> {
        if let RuleValue::Expr(t) = value
            && let Some(&(local, _)) = self.binding(t)
        {
            return Ok(local);
        }
        let out = self.local(ValType::I64);
        match value {
            RuleValue::Word { binding, high } => {
                self.emit(I::LocalGet(
                    self.param_vals
                        .get(binding)
                        .ok_or("unknown rule binding")?
                        .0,
                ));
                if *high {
                    self.seq(&[I::I64Const(32), I::I64ShrU]);
                }
                self.seq(&[
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(Tag::U32Val as i64),
                    I::I64Or,
                    I::LocalSet(out),
                ]);
            }
            RuleValue::If(cond, a, b) => {
                self.scenario_term(cond)?;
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
                let st = self
                    .contract
                    .storage
                    .get(name)
                    .ok_or("unknown storage field")?;
                let indices = keys
                    .iter()
                    .zip(&st.indices)
                    .map(|(k, t)| self.scenario_value(k, t))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(default) = fallback {
                    let pre = self.reads == ReadMode::PreState;
                    let (has, val) = self
                        .emit_read_storage(name, &indices, None, pre)
                        .ok_or("cannot read storage value")?;
                    self.seq(&[I::LocalGet(has), I::If(BlockType::Empty)]);
                    if !pre {
                        self.valid_val(ty, val)
                            .ok_or("cannot check stored value tag")?;
                        self.record_check();
                    }
                    self.seq(&[I::LocalGet(val), I::LocalSet(out), I::Else]);
                    let d = self.scenario_value(default, ty)?;
                    self.seq(&[I::LocalGet(d), I::LocalSet(out), I::End]);
                } else {
                    let key = self
                        .emit_storage_key(st, &indices)
                        .ok_or("cannot encode storage key")?;
                    self.has_data(st, key);
                    self.emit(I::LocalSet(out));
                }
            }
            RuleValue::Expr(t) => {
                self.scenario_term(t)?;
                match ty {
                    Type::Bool => self.emit(I::I64ExtendI32U),
                    Type::Address => (),
                    Type::I128 if !self.imp.bounded_i128 => {
                        let words = self.pop_integer();
                        self.load_integer(words);
                        self.integer_fits(ty).ok_or(WIDE_ABI)?;
                        self.record_check();
                        let [lo, hi] = [0, 2].map(|i| {
                            let part = self.local(ValType::I64);
                            self.seq(&[
                                I::LocalGet(words[i]),
                                I::LocalGet(words[i + 1]),
                                I::I64Const(32),
                                I::I64Shl,
                                I::I64Or,
                                I::LocalSet(part),
                            ]);
                            part
                        });
                        // Canonical small encoding iff sign-extending bit 55
                        // reconstructs both halves of the mathematical value.
                        self.seq(&[
                            I::LocalGet(lo),
                            I::I64Const(8),
                            I::I64Shl,
                            I::I64Const(8),
                            I::I64ShrS,
                            I::LocalGet(lo),
                            I::I64Eq,
                            I::LocalGet(lo),
                            I::I64Const(63),
                            I::I64ShrS,
                            I::LocalGet(hi),
                            I::I64Eq,
                            I::I32And,
                            I::If(BlockType::Result(ValType::I64)),
                            I::LocalGet(lo),
                            I::I64Const(8),
                            I::I64Shl,
                            I::I64Const(Tag::I128Small as i64),
                            I::I64Or,
                            I::Else,
                            I::LocalGet(hi),
                            I::LocalGet(lo),
                            I::Call(self.imp.i128_from_pieces),
                            I::End,
                        ]);
                    }
                    _ => {
                        let (min, max, shift, tag) = match ty {
                            Type::U32 => (0, u32::MAX as i64, 32, Tag::U32Val),
                            Type::I32 => (i32::MIN as i64, i32::MAX as i64, 32, Tag::I32Val),
                            Type::U64 => (0, (1 << 56) - 1, 8, Tag::U64Small),
                            Type::I64 => (-(1 << 55), (1 << 55) - 1, 8, Tag::I64Small),
                            Type::I128 => (-SMALL_I128_BOUND, SMALL_I128_BOUND, 8, Tag::I128Small),
                            _ => return Err(WIDE_ABI),
                        };
                        // Check the full mathematical value before packing its low bits.
                        let words = self.pop_integer();
                        for (limit, op) in [(min, BinaryOp::Ge), (max, BinaryOp::Le)] {
                            self.load_integer(words);
                            self.push_integer(limit < 0, limit.unsigned_abs().into());
                            self.integer_binary(op).ok_or("unsupported range check")?;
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
                            I::I64Const(tag as i64),
                            I::I64Or,
                        ]);
                    }
                }
                self.emit(I::LocalSet(out));
            }
        }
        Ok(out)
    }

    pub(super) fn checked_value(
        &mut self,
        value: &RuleValue,
        ty: &Type,
        witness: bool,
    ) -> Result<u32, &'static str> {
        self.begin_checks();
        let val = self.scenario_value(value, ty)?;
        self.emit_checks(witness);
        Ok(val)
    }
}

pub(super) fn collect_reads(term: &Term, out: &mut Vec<(String, Vec<Term>)>) {
    match term {
        Term::AddressField { storage, .. } => out.push((storage.clone(), vec![])),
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
        Term::Authorized(inner) | Term::Unary(_, inner) => collect_reads(inner, out),
        Term::Binary(_, a, b) => {
            collect_reads(a, out);
            collect_reads(b, out);
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => {}
    }
}
