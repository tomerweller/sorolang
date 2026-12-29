//! Decide which source obligations the symbolic model can represent.
use super::compile::{RuleBuilder, literal, val_sort};
use crate::{
    guarantees::{Claim, ClaimFacet, ClaimKind, ClaimOrigin},
    ir::{Contract, Func, Type},
    spec::Term,
    syntax::{BinaryOp, Storage, StorageClass, StorageKey, UnaryOp},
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
    ORDERING: "obj_cmp" => "Address ordering is nondeterministic; --bounded-i128 restricts inputs and snapshots to [-2^48, 2^48]",
    VECTOR_SEARCH: "vec_first_index_of" => "a match or the end must be reached within four elements; exceeding this bound fails verification",
    PERMISSION: "require_auth" => "computed principals require runtime observation",
    SCOPED: "require_auth_for_args" => "computed scope arguments or scopes over 32 elements require runtime observation",
    ERROR: "fail_with_error" => "non-return alone does not establish the named error",
    EVENT: "contract_event" => "token payload checks require a supported event layout",
    EXTERNAL: "call / try_call" => "request traces do not establish callee effects",
    UPGRADE: "update_current_contract_wasm" => "upgrade requests do not establish execution of replacement code",
    MAP_KEYS: "map_put" => "distinct maps can have equal structural digests",
    ALLOWANCE: "extend_contract_data_ttl" => "temporary storage expiry requires ledger evidence",
    MUXED: "get_address_from_muxed_address / get_id_from_muxed_address" => "stable projections with symbolic address and ID",
    ROLLBACK: "on_failure rollback" => "host-only; traps abort symbolic execution",
}

pub(super) const WIDE_ABI: &str = "Certora integer operands support u32, i32, u64, i64 and i128; use host tests for u128, u256 or i256";

fn unsupported_integer(ty: &Type) -> bool {
    ty.is_integer() && val_sort(ty).is_none()
}

pub(crate) fn method_support(
    c: &Contract,
    f: &Func,
    claim: &Claim,
    comparisons: &[(Term, Type)],
    bounded_i128: bool,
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
                    (Type::Address, Term::Binary(BinaryOp::Eq | BinaryOp::Ne, ..)) => continue,
                    (Type::Address, _) => "Address ordering requires host tests",
                    _ => continue,
                };
                if term.any(&|t| t == expr) {
                    return Err(reason);
                }
            }
        }
        term_support(c, term, bounded_i128)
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
            storage_key_support(c, field, keys, bounded_i128)?;
            let st = c.storage.get(field).ok_or("unknown storage field")?;
            val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            check(value)
        }
        ClaimKind::Authorized {
            principal, scoped, ..
        } => {
            if !matches!(
                principal,
                Term::Param(_)
                    | Term::Read {
                        old: true,
                        default: None,
                        ..
                    }
            ) {
                return Err(PERMISSION.1);
            }
            check(principal)?;
            if let Some(args) = scoped
                && (args.len() > super::RULE_KEY_CAPACITY
                    || args.iter().any(|(_, t)| !matches!(t, Term::Param(_))))
            {
                return Err(SCOPED.1);
            }
            Ok(())
        }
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
        ClaimKind::AuthCount(_)
        | ClaimKind::EventCount(_)
        | ClaimKind::SingleEventTopics(_)
        | ClaimKind::ExternalCallsZero
        | ClaimKind::Upgrade(_) => Ok(()),
        ClaimKind::TokenEvent { .. } => Ok(()),
        ClaimKind::Allowance(_) => Err(ALLOWANCE.1),
    }
}

pub(super) fn key_shape_support(st: &Storage) -> std::result::Result<(), &'static str> {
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
    bounded_i128: bool,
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
                RuleBuilder::encode_literal_val(lit, sort, bounded_i128)
                    .ok_or("storage index literal cannot be encoded at the declared key type")?;
            }
            Term::Param(_)
            | Term::Read {
                old: true,
                default: None,
                ..
            } => term_support(c, k, bounded_i128)?,
            _ => return Err("computed storage index is not supported in Certora rules"),
        }
    }
    Ok(())
}

pub(crate) fn term_support(
    c: &Contract,
    term: &Term,
    bounded_i128: bool,
) -> Result<(), &'static str> {
    term_support_inner(c, term, false, bounded_i128)
}

fn term_support_inner(
    c: &Contract,
    term: &Term,
    in_branch: bool,
    bounded_i128: bool,
) -> std::result::Result<(), &'static str> {
    let check = |t, branch| term_support_inner(c, t, branch, bounded_i128);
    match term {
        Term::Literal(lit) if !matches!(lit.as_str(), "true" | "false") => {
            literal(lit).ok_or("Certora integer literal magnitude exceeds 2^128 - 1; use a smaller literal or a host test")?;
            Ok(())
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => Ok(()),
        Term::AddressField { storage, .. } => storage_key_support(c, storage, &[], bounded_i128),
        Term::Present { name, keys, .. } => storage_key_support(c, name, keys, bounded_i128),
        Term::If(cond, a, b) => {
            check(cond, in_branch)?;
            check(a, true)?;
            check(b, true)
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
            storage_key_support(c, name, keys, bounded_i128)?;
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
                RuleBuilder::encode_literal_val(lit, sort, bounded_i128)
                    .ok_or("storage fallback must fit the declared immediate storage type and its proof domain")?;
            }
            Ok(())
        }
        Term::Authorized(who) => check(who, in_branch),
        Term::Unary(op, inner) => check(inner, in_branch || *op == UnaryOp::Not),
        Term::Binary(op, a, b) => {
            let branch = in_branch || *op == BinaryOp::Or;
            check(a, branch)?;
            check(b, branch)
        }
    }
}
