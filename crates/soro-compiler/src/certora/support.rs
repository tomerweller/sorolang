//! Decide which source obligations the symbolic model can represent.
use super::compile::{RuleBuilder, literal, param_wasm_type, val_sort};
use crate::{
    guarantees::{Claim, ClaimFacet, ClaimKind, ClaimOrigin},
    ir::{Contract, Func, Type},
    spec::{RuleValue, Scenario, Term},
    syntax::{BinaryOp, RuleGoal, RuleStep, Storage, StorageClass, StorageKey, UnaryOp},
};

// The CLI and the reference inventory use the same limitations as the
// compiler diagnostics. A row describes a specific claim, not every possible
// use of a host function that happens to appear in the module.
macro_rules! limits {
    ($($name:ident: $area:literal => $reason:literal),+ $(,)?) => {
        $(pub(super) const $name: (&str, &str) = ($area, $reason);)+
        /// Scope and limitations of the pinned symbolic model.
        pub const MODEL_LIMITS: &[(&str, &str)] = &[$($name),+];
    }
}

limits! {
    ORDERING: "obj_cmp" => "i64 and u64 object comparisons can disagree with decoded values; I128Object equality only; i128 inputs and snapshots in [-2^48, 2^48]",
    VECTOR_SEARCH: "vec_first_index_of" => "verification incomplete: Sunbeam bounds vec_first_index_of to one element; cannot verify contains/index_of without a length proof",
    PERMISSION: "require_auth" => "is_auth proves the principal only, not invocation arguments or ordering",
    AUTH_COUNT: "auth_count()" => "auth_count() is not exposed by Certora 8.22.0",
    SCOPED: "require_auth_for_args" => "require_auth_for_args is not modeled in Certora 8.22.0",
    ERROR: "fail_with_error" => "untyped trap; non-return does not establish the named error",
    EVENT: "contract_event" => "contract_event is a no-op in Certora 8.22.0",
    EXTERNAL: "call / try_call" => "cross-contract call tracking is not modeled in Certora 8.22.0",
    UPGRADE: "update_current_contract_wasm" => "update_current_contract_wasm is not modeled in Certora 8.22.0",
    ALLOWANCE: "map_put" => "temporary storage expiry and map_put digests are not modeled in Certora 8.22.0",
    MUXED: "get_address_from_muxed_address / get_id_from_muxed_address" => "no tag 78 projection model",
    ROLLBACK: "on_failure rollback" => "host-only; traps abort symbolic execution",
}

/// Imports that rule out the entire bundle, regardless of its claims.
pub(crate) fn module_blocker(has_host: impl Fn(&str) -> bool) -> Option<&'static str> {
    // Sunbeam assumes the searched vector has at most one element.
    // A witness on another branch cannot detect the paths it drops.
    has_host(VECTOR_SEARCH.0).then_some(VECTOR_SEARCH.1)
}

pub(super) const WIDE_ABI: &str = "Certora integer operands support u32, i32, u64, i64 and bounded i128; use host tests for u128, u256 or i256";

fn unsupported_integer(ty: &Type) -> bool {
    ty.is_integer() && val_sort(ty).is_none()
}

pub(super) fn scenario_support(
    c: &Contract,
    scenario: &Scenario,
) -> std::result::Result<(), String> {
    for (_, ty) in &scenario.params {
        if unsupported_integer(ty) {
            return Err(WIDE_ABI.into());
        }
        if param_wasm_type(ty).is_none() {
            return Err(format!("unsupported rule parameter type {ty}; {WIDE_ABI}"));
        }
    }
    for step in &scenario.steps {
        match step {
            RuleStep::Symbolic { ty, .. } => {
                if !super::supports_input(ty) {
                    return Err(format!(
                        "unsupported symbolic input type {ty}; use a host test"
                    ));
                }
            }
            RuleStep::Assume(t) => step_term_support(c, t)?,
            RuleStep::Let { ty, value, .. } => {
                if unsupported_integer(ty) {
                    return Err(WIDE_ABI.into());
                }
                rule_value_support(c, value)?;
            }
            RuleStep::Call { args, .. } => {
                for arg in args {
                    rule_value_support(c, arg)?;
                }
            }
        }
    }
    if let RuleGoal::Assert(t) | RuleGoal::Satisfy(t) = &scenario.goal {
        term_support(c, t)?;
    }
    Ok(())
}

fn step_term_support(c: &Contract, t: &Term) -> std::result::Result<(), &'static str> {
    if contains_auth(t) {
        return Err("authorized is only supported in a final assertion");
    }
    term_support_inner(c, t, false)
}

fn rule_value_support(c: &Contract, value: &RuleValue) -> std::result::Result<(), &'static str> {
    match value {
        RuleValue::Word { .. } => Ok(()),
        RuleValue::Expr(t) => step_term_support(c, t),
        RuleValue::If(cond, a, b) => {
            step_term_support(c, cond)?;
            rule_value_support(c, a)?;
            rule_value_support(c, b)
        }
        RuleValue::Storage {
            name,
            keys,
            fallback,
        } => {
            let st = c.storage.get(name).ok_or("unknown storage field")?;
            key_shape_support(st)?;
            if fallback.is_some() && unsupported_integer(&st.ty) {
                return Err(WIDE_ABI);
            }
            for k in keys.iter().chain(fallback.as_deref()) {
                rule_value_support(c, k)?;
            }
            Ok(())
        }
    }
}

pub(crate) fn method_support(
    c: &Contract,
    f: &Func,
    claim: &Claim,
    comparisons: &[(Term, Type)],
) -> std::result::Result<(), &'static str> {
    if f.params.iter().any(|(_, ty)| unsupported_integer(ty)) {
        return Err(WIDE_ABI);
    }
    let check = |term: &Term| {
        if unsupported_integer(&f.output) && term.any(&|t| matches!(t, Term::Result)) {
            return Err(WIDE_ABI);
        }
        // Only an inferred restatement of a host comparison needs this
        // fallback. Keep explicit goals and arithmetic growth rules formal.
        if claim.origin == ClaimOrigin::Inferred && claim.facet == ClaimFacet::Whole {
            for (expr, ty) in comparisons {
                let reason = match (ty, expr) {
                    (Type::I64 | Type::U64, _) => {
                        "i64 and u64 object comparisons require host tests"
                    }
                    (Type::Address, Term::Binary(BinaryOp::Eq | BinaryOp::Ne, ..)) => continue,
                    (Type::Address, _) => "Address ordering requires host tests",
                    _ => continue,
                };
                if term.any(&|t| t == expr) {
                    return Err(reason);
                }
            }
        }
        term_support(c, term)
    };
    match &claim.kind {
        ClaimKind::Predicate(t) => check(t),
        ClaimKind::Fits { ty, expr } => {
            if !ty.is_integer() || val_sort(ty).is_none() {
                return Err(WIDE_ABI);
            }
            check(expr)
        }
        ClaimKind::Store { field, keys, value } => {
            storage_key_support(c, field, keys)?;
            let st = c.storage.get(field).ok_or("unknown storage field")?;
            val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            check(value)
        }
        ClaimKind::Authorized { scoped: None, .. } => Err(PERMISSION.1),
        ClaimKind::Authorized {
            scoped: Some(_), ..
        } => Err(SCOPED.1),
        ClaimKind::Unchanged { field, except } => {
            let st = c.storage.get(field).ok_or("unknown storage field")?;
            key_shape_support(st)?;
            if !matches!(st.indices.as_slice(), [] | [Type::Address]) {
                return Err("only unindexed or Address-indexed unchanged checks supported");
            }
            if let Some(ex) = except {
                check(ex)?;
            }
            Ok(())
        }
        ClaimKind::AuthCount(_) => Err(AUTH_COUNT.1),
        ClaimKind::EventCount(_)
        | ClaimKind::SingleEventTopics(_)
        | ClaimKind::TokenEvent { .. } => Err(EVENT.1),
        ClaimKind::ExternalCallsZero => Err(EXTERNAL.1),
        ClaimKind::Upgrade(_) => Err(UPGRADE.1),
        ClaimKind::Allowance(_) => Err(ALLOWANCE.1),
    }
}

fn key_shape_support(st: &Storage) -> std::result::Result<(), &'static str> {
    if matches!(st.key, StorageKey::String(_)) || !st.key.valid() {
        return Err("storage key shape not supported in Certora rule");
    }
    key_capacity(st)
}

fn key_capacity(st: &Storage) -> std::result::Result<(), &'static str> {
    if matches!(st.key, StorageKey::Tagged(_)) && st.indices.len() >= super::RULE_KEY_CAPACITY {
        return Err("Certora storage key vectors fit at most 31 indices plus the symbol tag");
    }
    Ok(())
}

fn storage_key_support(
    c: &Contract,
    field: &str,
    keys: &[Term],
) -> std::result::Result<(), &'static str> {
    let st = c.storage.get(field).ok_or("unknown storage field")?;
    if st.class == StorageClass::Temporary {
        return Err("temporary storage expiry is not modeled in Certora 8.22.0");
    }
    key_shape_support(st)?;
    if keys.len() != st.indices.len() {
        return Err("wrong number of storage indices");
    }
    for (k, ty) in keys.iter().zip(&st.indices) {
        match k {
            Term::Literal(lit) => {
                let sort = val_sort(ty).ok_or("unsupported storage index type")?;
                RuleBuilder::encode_literal_val(lit, sort)
                    .ok_or("storage index literal cannot be encoded at the declared key type")?;
            }
            Term::Param(_)
            | Term::Read {
                old: true,
                default: None,
                ..
            } => term_support(c, k)?,
            _ => return Err("computed storage index is not supported in Certora rules"),
        }
    }
    Ok(())
}

// Sunbeam exposes a permission bit, not a log of auth requests. A positive
// implication on successful return is meaningful; an unused permission is
// not evidence that the contract requested it.
pub(super) fn contains_auth(t: &Term) -> bool {
    t.any(&|t| matches!(t, Term::Authorized(..)))
}

pub(super) fn term_support(c: &Contract, term: &Term) -> std::result::Result<(), &'static str> {
    let inner = match term {
        Term::Authorized(who, _) => who.as_ref(),
        _ => term,
    };
    if contains_auth(inner) {
        return Err(
            "authorized must be a standalone positive implication; Sunbeam models permission, not requests",
        );
    }
    term_support_inner(c, term, false)
}

fn term_support_inner(
    c: &Contract,
    term: &Term,
    in_branch: bool,
) -> std::result::Result<(), &'static str> {
    match term {
        Term::Literal(lit) if !matches!(lit.as_str(), "true" | "false") => {
            literal(lit).ok_or("Certora integer literal magnitude exceeds 2^128 - 1; use a smaller literal or a host test")?;
            Ok(())
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => Ok(()),
        Term::AddressField { storage, .. } => storage_key_support(c, storage, &[]),
        Term::Present { name, keys, .. } => storage_key_support(c, name, keys),
        Term::If(cond, a, b) => {
            term_support_inner(c, cond, in_branch)?;
            term_support_inner(c, a, true)?;
            term_support_inner(c, b, true)
        }
        Term::Read {
            name,
            keys,
            default,
            ..
        } => {
            if in_branch && default.is_none() {
                return Err("bare storage read inside negation or disjunction not supported");
            }
            storage_key_support(c, name, keys)?;
            let st = c.storage.get(name).ok_or("unknown storage field")?;
            if unsupported_integer(&st.ty) {
                return Err(WIDE_ABI);
            }
            let sort =
                val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            if let Some(d) = default {
                let Term::Literal(lit) = d.as_ref() else {
                    return Err("non-literal storage fallback not supported in Certora rule");
                };
                RuleBuilder::encode_literal_val(lit, sort)
                    .ok_or("storage fallback must fit the declared immediate storage type and its proof domain")?;
            }
            Ok(())
        }
        Term::Authorized(who, optional) => {
            if *optional
                && let Term::Read {
                    old: true,
                    name,
                    keys,
                    default: None,
                    ..
                } = who.as_ref()
            {
                storage_key_support(c, name, keys)?;
                let st = c.storage.get(name).ok_or("unknown storage field")?;
                if st.ty != Type::Address {
                    return Err("authorized principal storage field must be Address");
                }
                return Ok(());
            }
            term_support_inner(c, who, in_branch)
        }
        Term::Unary(op, inner) => term_support_inner(c, inner, in_branch || *op == UnaryOp::Not),
        Term::Binary(op, a, b) => {
            let branch = in_branch || *op == BinaryOp::Or;
            term_support_inner(c, a, branch)?;
            term_support_inner(c, b, branch)
        }
    }
}
