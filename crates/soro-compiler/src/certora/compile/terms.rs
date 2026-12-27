//! Specification term and scenario value lowering for Certora rules.
use super::{RuleBuilder, ValSort, arithmetic, is_int_sort, read_cache_key, val_sort};
use crate::{
    certora::{
        SMALL_I128_BOUND,
        support::{contains_auth, term_support},
    },
    ir::Type,
    spec::{RuleValue, Term},
    syntax::{BinaryOp, UnaryOp},
};
use std::collections::BTreeSet;
use wasm_encoder::{BlockType, Instruction as I, ValType};

impl RuleBuilder<'_> {
    pub(super) fn capture_old_reads(&mut self, term: &Term) -> Option<()> {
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
        (*ty == Type::I128 && !self.call_results.contains(local)).then_some(*local)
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
                if matches!(op, BinaryOp::Add | BinaryOp::Sub) {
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
                    BinaryOp::And if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32And);
                        Some(ValSort::Bool)
                    }
                    BinaryOp::Or if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32Or);
                        Some(ValSort::Bool)
                    }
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
                Self::encode_literal_val(n, ValSort::I128).is_some()
            }
            _ => false,
        }
    }

    pub(super) fn prepare_value(&mut self, value: &RuleValue) -> Option<()> {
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
    fn scenario_value(&mut self, value: &RuleValue, ty: &Type) -> Option<u32> {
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
                        if ty.is_integer() {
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
                    Type::Bool => self.emit(I::I64ExtendI32U),
                    Type::Address => (),
                    _ => {
                        let (min, max, shift, tag) = match ty {
                            Type::U32 => (0, u32::MAX as i64, 32, 4),
                            Type::I32 => (i32::MIN as i64, i32::MAX as i64, 32, 5),
                            Type::U64 => (0, (1 << 56) - 1, 8, 6),
                            Type::I64 => (-(1 << 55), (1 << 55) - 1, 8, 7),
                            Type::I128 => (-SMALL_I128_BOUND, SMALL_I128_BOUND, 8, 11),
                            _ => return None,
                        };
                        // Check the full mathematical value before packing its low bits.
                        let words = self.pop_integer();
                        for (limit, op) in [(min, BinaryOp::Ge), (max, BinaryOp::Le)] {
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

    pub(super) fn checked_value(
        &mut self,
        value: &RuleValue,
        ty: &Type,
        witness: bool,
    ) -> Option<u32> {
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
        Term::Authorized(inner, _) | Term::Unary(_, inner) => collect_reads(inner, out),
        Term::Binary(_, a, b) => {
            collect_reads(a, out);
            collect_reads(b, out);
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => {}
    }
}

pub(super) fn rename_params(term: &Term, map: &BTreeSet<(String, String)>) -> Term {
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
        Term::Unary(op, x) => Term::Unary(*op, Box::new(rename_params(x, map))),
        Term::Binary(op, x, y) => Term::Binary(
            *op,
            Box::new(rename_params(x, map)),
            Box::new(rename_params(y, map)),
        ),
        other => other.clone(),
    }
}

pub(super) fn mark_old(term: &Term) -> Term {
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
        Term::AddressField { storage, field, .. } => Term::AddressField {
            old: true,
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
        Term::Unary(op, x) => Term::Unary(*op, Box::new(mark_old(x))),
        Term::Binary(op, x, y) => Term::Binary(*op, Box::new(mark_old(x)), Box::new(mark_old(y))),
        other => other.clone(),
    }
}
