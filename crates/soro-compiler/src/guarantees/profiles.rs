//! Policy extraction and standard profile matching (Ownable, Upgradeable,
//! Pausable, and Fungible/SEP-41).
use super::{Claim, ClaimFacet, ClaimKind, ClaimOrigin, PolicyGuarantee};
use crate::{
    ir::{Contract, Failure, Func, Kind, Literal, Type, Typed},
    spec::Term,
    syntax::{StorageClass, StorageKey, single_return},
};

pub(super) fn extract_policies(c: &Contract) -> Vec<PolicyGuarantee> {
    let mut out = vec![];
    for (key, chain) in &c.boundaries {
        for (i, (path, rule)) in chain.iter().enumerate() {
            let Some(check) = rule else {
                continue;
            };
            let pred = &c.functions[check.predicate.0].name;
            let display_pred = pred.trim_start_matches('$').replace('$', ".");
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

pub(super) struct Profile {
    pub(super) claims: Vec<Claim>,
}

pub(super) fn select_profile(ir: &Typed, f: &Func) -> Option<Profile> {
    if !f.public || f.output != Type::Void {
        return None;
    }
    let c = &ir.contract;
    let mut claims = vec![];
    let types = f.params.iter().map(|(_, t)| t).collect::<Vec<_>>();
    let arg = |i: usize| f.params[i].0.as_str();
    let authority = || {
        let mut candidates = c.storage.iter().filter(|(n, s)| {
            matches!(n.as_str(), "admin" | "owner" | "next_owner")
                && s.ty == Type::Address
                && s.class != StorageClass::Temporary
                && s.indices.is_empty()
        });
        let (n, _) = candidates.next()?;
        candidates.next().is_none().then_some(n)
    };
    match (f.name.as_str(), types.as_slice()) {
        ("set_admin" | "set_owner", [Type::Address]) | ("upgrade", [Type::Fixed(32)]) => {
            let owner = authority()?;
            let upgrade = f.name == "upgrade";
            let origin = if upgrade {
                ClaimOrigin::Upgradeable
            } else {
                ClaimOrigin::Ownable
            };
            let principal = Term::Read {
                old: true,
                name: owner.clone(),
                getter: None,
                keys: vec![],
                default: None,
            };
            if upgrade {
                claims.push(Claim {
                    text: format!("authorized(old({owner})) for invocation before upgrade"),
                    origin,
                    kind: ClaimKind::Authorized {
                        principal,
                        optional: true,
                        scoped: None,
                    },
                    facet: ClaimFacet::BeforeUpgrade,
                });
                claims.push(Claim {
                    text: format!("upgraded_to({})", arg(0)),
                    origin,
                    kind: ClaimKind::Upgrade {
                        hash_param: arg(0).into(),
                        owner_field: owner.clone(),
                    },
                    facet: ClaimFacet::Whole,
                });
            } else {
                claims.push(Claim {
                    text: format!("authorized(old({owner})) for invocation"),
                    origin,
                    kind: ClaimKind::Authorized {
                        principal: principal.clone(),
                        optional: true,
                        scoped: None,
                    },
                    facet: ClaimFacet::Whole,
                });
                claims.push(Claim {
                    text: format!("{owner} == {}", arg(0)),
                    origin,
                    kind: ClaimKind::Store {
                        field: owner.clone(),
                        keys: vec![],
                        value: Term::Param(arg(0).into()),
                    },
                    facet: ClaimFacet::Whole,
                });
            }
        }
        ("pause" | "unpause", [] | [Type::Address]) => {
            let getter = c.functions.iter().find(|g| {
                g.public && g.name == "paused" && g.params.is_empty() && g.output == Type::Bool
            })?;
            let result = single_return(&getter.body)?;
            if result.kind != Kind::Default {
                return None;
            }
            let read = &result.args;
            let (n, storage) = read[0].storage();
            if !storage.indices.is_empty()
                || storage.class == StorageClass::Temporary
                || read[1].kind != Kind::Literal(Literal::Bool(false))
            {
                return None;
            }
            let next = f.name == "pause";
            for old in [true, false] {
                let expected = next != old;
                let pred = Term::Binary(
                    "==".into(),
                    Box::new(Term::Read {
                        old,
                        name: n.into(),
                        getter: Some("paused".into()),
                        keys: vec![],
                        default: Some(Box::new(Term::Literal("false".into()))),
                    }),
                    Box::new(Term::Literal(expected.to_string())),
                );
                let text = if old {
                    format!("old(paused()) == {expected}")
                } else {
                    format!("paused() == {expected}")
                };
                claims.push(Claim {
                    text,
                    origin: ClaimOrigin::Pausable,
                    kind: ClaimKind::Predicate(pred),
                    facet: ClaimFacet::Whole,
                });
            }
        }
        _ if !ir.spec.fungible => return None,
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
        | ("mint", [Type::Address, Type::I128]) => {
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
                claims.push(Claim {
                    text: format!("authorized({})", arg(0)),
                    origin: ClaimOrigin::Fungible,
                    kind: ClaimKind::Predicate(auth_term),
                    facet: ClaimFacet::Whole,
                });
            }
            let nonneg = Term::Binary(
                ">=".into(),
                Box::new(Term::Param(arg(i).into())),
                Box::new(Term::Literal("0".into())),
            );
            claims.push(Claim {
                text: format!("{} >= 0", arg(i)),
                origin: ClaimOrigin::Fungible,
                kind: ClaimKind::Predicate(nonneg),
                facet: ClaimFacet::Whole,
            });
            if burn || delegated {
                let Term::Binary(_, supply, _) = &ir.spec.invariants[0].1 else {
                    return None;
                };
                let delta = if burn {
                    format!(" - {}", arg(i))
                } else {
                    String::new()
                };
                let mut old = supply.clone();
                if let Term::Read { old: flag, .. } = old.as_mut() {
                    *flag = true;
                }
                if burn {
                    old = Box::new(Term::Binary(
                        "-".into(),
                        old,
                        Box::new(Term::Param(arg(i).into())),
                    ));
                }
                let pred = Term::Binary("==".into(), supply.clone(), old);
                claims.push(Claim {
                    text: format!("total_supply() == old(total_supply()){delta}"),
                    origin: ClaimOrigin::Fungible,
                    kind: ClaimKind::Predicate(pred),
                    facet: ClaimFacet::Whole,
                });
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
                "transfer_from" if schema(c, "Amount", &[("amount", Type::I128)]) => {
                    Some(arg(i).into())
                }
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
            if delegated && let Some((field, _)) = c.storage.iter().find(|(_, s)| {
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
                    kind: ClaimKind::Allowance {
                        field: field.clone(),
                        owner: arg(1).into(),
                        spender: arg(0).into(),
                        amount: arg(i).into(),
                    },
                    facet: ClaimFacet::Whole,
                });
            }
        }
        _ => return None,
    }
    Some(Profile { claims })
}

fn schema(c: &Contract, name: &str, types: &[(&str, Type)]) -> bool {
    c.records.get(name).is_some_and(|xs| {
        xs.iter()
            .map(|(n, t)| (n.as_str(), t))
            .eq(types.iter().map(|(n, t)| (*n, t)))
    })
}
