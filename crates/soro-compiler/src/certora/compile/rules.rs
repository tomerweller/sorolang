//! Certora rule builders for scenarios, policies, methods, and invariants.
use super::{
    BundleContext, ValSort, is_int_sort, param_wasm_type, read_cache_key, sanitize_id,
    terms::{collect_reads, mark_old, rename_params},
};
use crate::{
    certora::{Rule, RuleKind, support::contains_auth},
    guarantees::{
        Claim, ClaimId, ClaimKind, ClaimOrigin, Invariant, MethodGuarantees, PolicyGuarantee,
    },
    ir::Type,
    spec::{RuleValue, Scenario, Term},
    syntax::{BinaryOp, RuleGoal, RuleStep, UnaryOp},
};
use std::collections::{BTreeMap, BTreeSet};
use wasm_encoder::{Function, Instruction as I, ValType};

impl BundleContext<'_> {
    /// Emit separate assertion and satisfiability exports, as required by Sunbeam.
    /// A failed representation check must never count as a witness.
    pub(super) fn build_scenario(
        &mut self,
        rule: &Scenario,
        witness: bool,
    ) -> Option<(Vec<ValType>, Function, bool)> {
        let indices = self.fn_index;
        let mut rb = self.builder();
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
            if contains_auth(t)
                && (calls.next().is_some() || matches!(rule.goal, RuleGoal::Satisfy(_)))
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
                        rb.param_vals.insert(name.clone(), (local, ty.clone()));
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
                    if *ty != Type::I128 || !rb.immediate_i128(value) {
                        rb.call_results.insert(local);
                    }
                    rb.param_vals.insert(name.clone(), (local, ty.clone()));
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
            let output = f.output.clone();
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
        let mem = rb.needs_memory;
        let (params, body) = rb.finish();
        Some((params, body, mem))
    }

    pub(super) fn build_policy_rule(
        &mut self,
        policy: &PolicyGuarantee,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let target = self
            .contract
            .functions
            .iter()
            .find(|f| f.name == policy.function)?;
        let target_idx = *self.fn_index.get(&policy.function)?;
        let pred_idx = *self.fn_index.get(&policy.predicate)?;

        let mut rb = self.builder();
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
    pub(super) fn build_policy_sat_rule(
        &mut self,
        policy: &PolicyGuarantee,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let pred_idx = *self.fn_index.get(&policy.predicate)?;
        let mut rb = self.builder();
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

    pub(super) fn build_method_rule(
        &mut self,
        method_name: &str,
        method: &MethodGuarantees,
        claims: &[Claim],
        reachability: bool,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let target_idx = *self.fn_index.get(method_name)?;
        let mut rb = self.builder();

        // 1. Allocate rule parameters: contract params + any symbolic probe Address for indexed `unchanged`.
        let mut raw_params = vec![];
        for (_, ty) in &method.params {
            raw_params.push(rb.add_param(param_wasm_type(ty)?));
        }
        let mut unchanged_probes: Vec<(String, Option<Term>, Option<u32>)> = vec![];
        for claim in claims {
            if let ClaimKind::Unchanged { field, except } = &claim.kind {
                let st = rb.contract.storage.get(field)?;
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
        if method.output != Type::Void {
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
                        let eq =
                            Term::Binary(BinaryOp::Eq, Box::new(read), Box::new(value.clone()));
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
                        let cmp = Term::Binary(*op, Box::new(lhs), Box::new(rhs));
                        let full = if let Some(cond) = when {
                            // cond => cmp  <=>  !cond || cmp
                            Term::Binary(
                                BinaryOp::Or,
                                Box::new(Term::Unary(UnaryOp::Not, Box::new(cond.clone()))),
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
    pub(super) fn build_invariant_init_rule(
        &mut self,
        inv_idx: usize,
        inv: &Invariant,
        ctor: Option<&MethodGuarantees>,
        reachability: bool,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let fn_index = self.fn_index;
        let mut rb = self.builder();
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
            let st = rb.contract.storage.get(&field)?;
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
    pub(super) fn build_invariant_sat_rule(
        &mut self,
        inv_idx: usize,
        inv: &Invariant,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let mut rb = self.builder();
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

    pub(super) fn build_invariant_rule(
        &mut self,
        inv_idx: usize,
        inv: &Invariant,
        method_name: &str,
        method: &MethodGuarantees,
    ) -> Option<(Rule, Vec<ValType>, Function, bool)> {
        let target_idx = *self.fn_index.get(method_name)?;
        let mut rb = self.builder();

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
}
