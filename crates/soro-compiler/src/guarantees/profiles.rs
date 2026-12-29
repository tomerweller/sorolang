//! Module policies and the Fungible/SEP-41 profile.
use super::{Claim, ClaimFacet, ClaimKind, ClaimOrigin, PolicyGuarantee};
use crate::{
    ir::{Contract, Failure, Func, Type, Typed},
    spec::{Fungible, Term},
    syntax::{BinaryOp, StorageClass, StorageKey},
};

pub(super) fn extract_policies(c: &Contract) -> Vec<PolicyGuarantee> {
    let mut out = vec![];
    for (key, chain) in &c.boundaries {
        let mut index = 0;
        for (path, rule) in chain {
            let Some(check) = rule else {
                continue;
            };
            let guard_index = index;
            index += 1;
            let pred = &c.functions[check.predicate.0].name;
            let display_pred = crate::modules::source_path(pred);
            let error_label = check.error.to_string();
            out.push(PolicyGuarantee {
                function: key.clone(),
                path: path.clone(),
                predicate: pred.into(),
                display_pred,
                negated: check.negated,
                error_label,
                index: guard_index,
                error_code: match check.error {
                    Failure::Contract { code, .. } => Some(code),
                    _ => None,
                },
            });
        }
    }
    out
}

pub(super) fn fungible_claims(ir: &Typed, f: &Func) -> Option<Vec<Claim>> {
    let profile = ir.spec.fungible.as_ref()?;
    if !Fungible::supports(f) {
        return None;
    }
    let c = &ir.contract;
    let mut claims = vec![];
    let arg = |i: usize| f.params[i].0.as_str();
    let method = f.name.as_str();
    let delegated = method.ends_with("_from");
    let burn = method.starts_with("burn");
    let i = if method == "approve" {
        2
    } else {
        f.params.len() - 1
    };
    if !matches!(method, "transfer" | "mint") {
        let auth_term = Term::Authorized(Box::new(Term::Param(arg(0).into())));
        claims.push(Claim::predicate(
            auth_term,
            ClaimOrigin::Fungible,
            ClaimFacet::Whole,
        ));
    }
    let nonneg = Term::Binary(
        BinaryOp::Ge,
        Box::new(Term::Param(arg(i).into())),
        Box::new(Term::Literal("0".into())),
    );
    claims.push(Claim::predicate(
        nonneg,
        ClaimOrigin::Fungible,
        ClaimFacet::Whole,
    ));
    if burn || delegated {
        let mut old = profile.old_supply.clone();
        if burn {
            old = Box::new(Term::Binary(
                BinaryOp::Sub,
                old,
                Box::new(Term::Param(arg(i).into())),
            ));
        }
        let pred = Term::Binary(BinaryOp::Eq, profile.supply.clone(), old);
        claims.push(Claim::predicate(
            pred,
            ClaimOrigin::Fungible,
            ClaimFacet::Whole,
        ));
    }
    let action = method.trim_end_matches("_from");
    let start = usize::from(delegated);
    let mut labels = vec![format!("'{action}'")];
    for (name, ty) in &f.params[start..i] {
        labels.push(if *ty == Type::MuxedAddress {
            format!("address({name})")
        } else {
            name.clone()
        });
    }
    let payload_label = match method {
        "mint" | "burn" | "burn_from" if schema(c, "Amount", &[("amount", Type::I128)]) => {
            Some(format!("Amount({})", arg(i)))
        }
        "approve"
            if schema(
                c,
                "AllowanceData",
                &[("amount", Type::I128), ("live_until_ledger", Type::U32)],
            ) =>
        {
            Some(format!("AllowanceData({}, {})", arg(i), arg(3)))
        }
        "transfer"
            if f.params[1].1 == Type::MuxedAddress
                && schema(
                    c,
                    "Payment",
                    &[
                        ("amount", Type::I128),
                        ("to_muxed_id", Type::U64.optional()),
                    ],
                )
                && schema(c, "Amount", &[("amount", Type::I128)]) =>
        {
            Some(format!("payment({}, muxed_id({}))", arg(i), arg(1)))
        }
        "transfer_from" if schema(c, "Amount", &[("amount", Type::I128)]) => Some(arg(i).into()),
        _ => None,
    };
    let payload = payload_label.is_some();
    let text = if let Some(label) = payload_label {
        format!("single_event([{}], {label})", labels.join(", "))
    } else {
        format!("single_event_topics({})", labels.join(", "))
    };
    claims.push(Claim {
        text,
        origin: ClaimOrigin::Fungible,
        kind: ClaimKind::TokenEvent {
            start,
            amount_index: i,
            payload,
        },
        facet: ClaimFacet::Whole,
        unsupported: None,
    });
    if delegated
        && let Some((field, _)) = c.storage.iter().find(|(_, s)| {
            s.class == StorageClass::Temporary
                && matches!(&s.key, StorageKey::Tagged(tag) if tag == "Allowance")
                && matches!(s.indices.as_slice(), [Type::Named(key)] if key == "AllowanceKey")
                && s.ty.name() == Some("AllowanceData")
        })
        && schema(
            c,
            "AllowanceKey",
            &[("owner", Type::Address), ("spender", Type::Address)],
        )
        && schema(
            c,
            "AllowanceData",
            &[("amount", Type::I128), ("live_until_ledger", Type::U32)],
        )
    {
        claims.push(Claim {
            text: format!("spends_live_allowance({}, {}, {})", arg(1), arg(0), arg(i)),
            origin: ClaimOrigin::Fungible,
            kind: ClaimKind::Allowance(field.clone()),
            facet: ClaimFacet::Whole,
            unsupported: None,
        });
    }
    Some(claims)
}

fn schema(c: &Contract, name: &str, types: &[(&str, Type)]) -> bool {
    c.records.get(name).is_some_and(|xs| {
        xs.iter()
            .map(|(n, t)| (n.as_str(), t))
            .eq(types.iter().map(|(n, t)| (*n, t)))
    })
}
