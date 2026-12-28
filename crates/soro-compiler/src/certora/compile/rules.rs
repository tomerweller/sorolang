//! Certora rule builders for scenarios, policies, methods, and invariants.
use super::{
    BundleContext, RuleBuilder, ValSort, builder::ReadMode, is_int_sort, param_wasm_type,
    sanitize_id, terms::collect_reads,
};
use crate::{
    certora::{
        Rule, RuleKind,
        support::{WIDE_ABI, key_shape_support},
    },
    guarantees::{
        Claim, ClaimId, ClaimKind, ClaimOrigin, Invariant, MethodGuarantees, PolicyGuarantee,
    },
    ir::Type,
    spec::{Scenario, Term},
    syntax::{BinaryOp, RuleGoal, RuleStep},
};
use soroban_env_common::Tag;
use std::collections::BTreeMap;
use wasm_encoder::{Function, Instruction as I, ValType};

impl RuleBuilder<'_> {
    fn invariant_inputs(
        &mut self,
        inv: &Invariant,
        method: Option<&MethodGuarantees>,
    ) -> Option<Vec<u32>> {
        // The call uses positional locals. Only the invariant looks up names,
        // so its binders can shadow method parameters without rewriting terms.
        let params = method.map_or(&[][..], |m| m.params.as_slice());
        let inputs = params.iter().chain(&inv.binders);
        let raw = inputs
            .clone()
            .map(|(_, ty)| Some(self.add_param(param_wasm_type(ty)?)))
            .collect::<Option<Vec<_>>>()?;
        let mut args = inputs
            .zip(raw)
            .map(|((name, ty), index)| self.bind_param(name, ty, index))
            .collect::<Option<Vec<_>>>()?;
        args.truncate(params.len());
        Some(args)
    }

    fn invariant(&mut self, term: &Term, mode: ReadMode) -> Option<()> {
        self.begin_checks();
        self.reads = mode;
        self.snapshots.clear();
        self.capture_reads(term)?;
        (self.eval_term(term)? == ValSort::Bool).then_some(())
    }

    fn assert_invariant(&mut self, term: &Term, origin: ClaimOrigin) -> Option<()> {
        let mode = if origin == ClaimOrigin::Explicit {
            ReadMode::InvariantPost
        } else {
            ReadMode::PostState
        };
        self.invariant(term, mode)?;
        self.assert_claim_i32();
        Some(())
    }
}

impl BundleContext<'_> {
    /// Emit separate assertion and satisfiability exports, as required by Sunbeam.
    /// A failed representation check must never count as a witness.
    pub(super) fn build_scenario(
        &mut self,
        rule: &Scenario,
        witness: bool,
    ) -> Result<(Vec<ValType>, Function, bool), String> {
        let indices = self.fn_index;
        let mut rb = self.builder();
        let satisfy = rb.imp.satisfy_fn.ok_or("missing satisfy import")?;
        let mut raw = vec![];
        for (_, ty) in &rule.params {
            raw.push(rb.add_param(param_wasm_type(ty).ok_or(WIDE_ABI)?));
        }
        // Independent WASM inputs are symbolic. Allocate all parameters before
        // locals, but expose each fresh binding only at its declaration.
        let mut fresh = BTreeMap::new();
        for step in &rule.steps {
            if let RuleStep::Symbolic { name, ty } = step
                && !rb.imp.symbolic_objects.contains_key(ty)
            {
                let wasm = param_wasm_type(ty).ok_or_else(|| {
                    format!("unsupported symbolic input type {ty}; use a host test")
                })?;
                fresh.insert(name, rb.add_param(wasm));
            }
        }
        for ((name, ty), arg) in rule.params.iter().zip(raw) {
            rb.bind_param(name, ty, arg)
                .ok_or("unsupported rule parameter")?;
        }
        if rule
            .steps
            .iter()
            .any(|s| matches!(s, RuleStep::Call { method, .. } if method == "init"))
        {
            // A fresh deployment has empty storage. Only accept layouts for which
            // the entire key set is enumerable, including the constructor's reads.
            for (name, st) in &rb.contract.storage {
                if !st.indices.is_empty() {
                    return Err(format!(
                        "call init requires unindexed storage; `{name}` has indices"
                    ));
                }
                key_shape_support(st).map_err(|why| format!("call init: `{name}`: {why}"))?;
                let key = rb
                    .emit_storage_key(st, &[])
                    .ok_or("cannot encode initial storage key")?;
                rb.assume_empty(st, key);
            }
        }
        for step in &rule.steps {
            match step {
                RuleStep::Symbolic { .. } => (),
                RuleStep::Assume(t) => rb.prepare_term(t)?,
                RuleStep::Let { value, .. } => rb.prepare_value(value)?,
                RuleStep::Call { args, .. } => {
                    for v in args {
                        rb.prepare_value(v)?;
                    }
                }
            }
        }
        if let RuleGoal::Assert(t) | RuleGoal::Satisfy(t) = &rule.goal {
            rb.prepare_term(t)?;
        }
        rb.reads = ReadMode::PreState;
        for (idx, step) in rule.steps.iter().enumerate() {
            let (method, args, binding) = match step {
                RuleStep::Symbolic { name, ty } => {
                    if let Some(&import) = rb.imp.symbolic_objects.get(ty) {
                        let local = rb.local(ValType::I64);
                        rb.seq(&[I::Call(import), I::LocalSet(local)]);
                        rb.param_vals.insert(name.clone(), (local, ty.clone()));
                    } else {
                        rb.bind_param(name, ty, fresh[name])
                            .ok_or("unsupported symbolic input")?;
                    }
                    continue;
                }
                RuleStep::Assume(term) => {
                    rb.begin_checks();
                    rb.scenario_term(term)?;
                    if !witness {
                        rb.emit_checks(false);
                    }
                    rb.assume_with_checks_i32();
                    continue;
                }
                RuleStep::Let { name, ty, value } => {
                    let local = rb
                        .checked_value(value, ty, witness)
                        .map_err(|why| format!("let {name}: {why}"))?;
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
            let f = rb
                .contract
                .functions
                .iter()
                .find(|f| f.name == method)
                .ok_or("missing rule method")?;
            let inputs = args
                .iter()
                .zip(&f.params)
                .map(|(arg, (name, ty))| {
                    rb.checked_value(arg, ty, witness)
                        .map_err(|why| format!("argument `{name}` of {method}: {why}"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            // For rejection, prove the prefix succeeds and reaches the attempted call.
            if witness && matches!(rule.goal, RuleGoal::Reject) && idx + 1 == rule.steps.len() {
                break;
            }
            for arg in inputs {
                rb.emit(I::LocalGet(arg));
            }
            let output = f.output.clone();
            let result = rb.local(ValType::I64);
            rb.seq(&[
                I::Call(*indices.get(method).ok_or("missing rule export")?),
                I::LocalSet(result),
            ]);
            rb.reads = ReadMode::PostState;
            if let Some(name) = binding {
                rb.call_results.insert(result);
                rb.param_vals.insert(name.clone(), (result, output.clone()));
            }
            rb.result_local = Some((result, output));
        }
        match (&rule.goal, witness) {
            (RuleGoal::Assert(t), false) => {
                rb.begin_checks();
                rb.scenario_term(t)?;
                rb.assert_claim_i32();
            }
            (RuleGoal::Satisfy(t), _) => {
                rb.begin_checks();
                rb.scenario_term(t)?;
                if witness {
                    rb.assume_with_checks_i32();
                    rb.seq(&[I::I32Const(1), I::Call(satisfy)]);
                } else {
                    // Universal definedness check complements existential feasibility.
                    rb.emit(I::Drop);
                    rb.emit(I::I32Const(1));
                    rb.assert_claim_i32();
                }
            }
            (_, true) => rb.seq(&[I::I32Const(1), I::Call(satisfy)]),
            (RuleGoal::Reject, false) => {
                rb.emit(I::I32Const(0));
                rb.assert_i32();
            }
        }
        let mem = rb.needs_memory;
        let (params, body) = rb.finish();
        Ok((params, body, mem))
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
        claims: &[&Claim],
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
                ClaimKind::Predicate(t) | ClaimKind::Fits { expr: t, .. } => rb.capture_reads(t)?,
                ClaimKind::Store { keys, value, .. } => {
                    for k in keys {
                        rb.capture_reads(k)?;
                    }
                    rb.capture_reads(value)?;
                }
                ClaimKind::Unchanged { except, .. } => {
                    if let Some(ex) = except {
                        rb.capture_reads(ex)?;
                    }
                }
                _ => return None,
            }
        }

        // 4. Snapshot all `unchanged` / `unchanged_except` slots before the call.
        for (field, except, probe_opt) in unchanged_probes {
            let key_locals = if let Some(probe) = probe_opt {
                rb.has_tag(probe, Tag::AddressObject);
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
            claims: claims.iter().map(|cl| cl.id(method_name)).collect(),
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
        let call_args = rb.invariant_inputs(inv, ctor)?;
        // Assume fresh empty storage for every slot read by the invariant.
        let mut reads = vec![];
        collect_reads(&inv.term, &mut reads);
        for (field, keys) in reads {
            let st = rb.contract.storage.get(&field)?;
            let key_locals = rb.storage_indices(st, &keys)?;
            let key_val = rb.emit_storage_key(st, &key_locals)?;
            rb.assume_empty(st, key_val);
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
            rb.assert_invariant(&inv.term, inv.origin)?;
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
            claims: vec![inv.id()],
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
        rb.invariant_inputs(inv, None)?;
        rb.invariant(&inv.term, ReadMode::InvariantPre)?;
        rb.assume_with_checks_i32();
        rb.emit(I::I32Const(0));
        rb.assert_i32();

        let mem = rb.needs_memory;
        let (params, func) = rb.finish();
        let rule = Rule {
            name: format!("__certora_inv_{inv_idx}_sat"),
            kind: RuleKind::Reachability,
            method: "*".into(),
            claims: vec![inv.id()],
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

        let call_args = rb.invariant_inputs(inv, Some(method))?;
        rb.invariant(&inv.term, ReadMode::InvariantPre)?;
        // Arithmetic overflow in the premise must not shrink the induction domain.
        rb.emit_checks(false);
        rb.assume_i32();

        for arg in call_args {
            rb.emit(I::LocalGet(arg));
        }
        rb.seq(&[I::Call(target_idx), I::Drop]);

        rb.assert_invariant(&inv.term, inv.origin)?;

        let mem = rb.needs_memory;
        let (params, func) = rb.finish();
        let rule = Rule {
            name: format!("__certora_inv_{inv_idx}_step_{}", sanitize_id(method_name)),
            kind: RuleKind::Invariant,
            method: method_name.into(),
            claims: vec![inv.id()],
            expect_violation: false,
        };
        Some((rule, params, func, mem))
    }
}
