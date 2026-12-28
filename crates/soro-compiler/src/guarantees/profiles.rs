//! Module policies and the Fungible/SEP-41 profile.
use super::{Claim, ClaimFacet, ClaimKind, ClaimOrigin, PolicyGuarantee};
use crate::{
    ir::{Contract, Failure, Func, Type, Typed},
    spec::Term,
    syntax::{BinaryOp, StorageClass, StorageKey},
};

pub(super) fn extract_policies(c: &Contract) -> Vec<PolicyGuarantee> {
    let mut out = vec![];
    for (key, chain) in &c.boundaries {
        for (i, (path, rule)) in chain.iter().enumerate() {
            let Some(check) = rule else {
                continue;
            };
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
                index: i,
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
    if f.output != Type::Void {
        return None;
    }
    let c = &ir.contract;
    let mut claims = vec![];
    let types = f.params.iter().map(|(_, t)| t).collect::<Vec<_>>();
    let arg = |i: usize| f.params[i].0.as_str();
    match (f.name.as_str(), types.as_slice()) {
        ("transfer_from", [Type::Address, Type::Address, Type::Address, Type::I128])
        | ("burn_from", [Type::Address, Type::Address, Type::I128])
        | ("burn", [Type::Address, Type::I128])
        | ("approve", [Type::Address, Type::Address, Type::I128, Type::U32])
        | (
            "transfer",
            [
                Type::Address,
                Type::MuxedAddress | Type::Address,
                Type::I128,
            ],
        )
        | ("mint", [Type::Address, Type::I128]) => {}
        _ => return None,
    }
    let method = f.name.as_str();
    let delegated = method.ends_with("_from");
    let burn = method.starts_with("burn");
    let i = if method == "approve" {
        2
    } else {
        types.len() - 1
    };
    if !matches!(method, "transfer" | "mint") {
        let auth_term = Term::Authorized(Box::new(Term::Param(arg(0).into())), false);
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
    for (j, t) in types.iter().enumerate().take(i).skip(start) {
        labels.push(if **t == Type::MuxedAddress {
            format!("address({})", arg(j))
        } else {
            arg(j).into()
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
            if *types[1] == Type::MuxedAddress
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
