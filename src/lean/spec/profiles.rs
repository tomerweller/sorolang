//! Independent obligations selected by interface and observable schema.
//! Each clause has a review form and a proposition over the same binders.
use super::*;
use infer::Observation;

pub(super) struct Profile {
    pub name: &'static str,
    pub facts: Vec<(String, String)>,
    pub observations: Vec<(String, Observation)>,
}
impl Profile {
    fn check(&mut self, check: Observation) {
        self.observations
            .push((format!("ensures {}", self.facts.last().unwrap().0), check))
    }
    fn add(&mut self, text: impl Into<String>, prop: String) {
        self.facts.push((text.into(), prop));
    }
}

pub(super) fn select(ir: &Typed, f: &Func) -> Option<Profile> {
    if !f.public || f.output != "void" {
        return None;
    }
    let c = &ir.contract;
    let mut p = Profile {
        name: "Fungible",
        facts: vec![],
        observations: vec![],
    };
    let types = f.params.iter().map(|(_, t)| t.as_str()).collect::<Vec<_>>();
    let arg = |i: usize| f.params[i].0.as_str();
    let var = |i| format!("v_{}", id(arg(i)));
    let authority = || {
        let mut candidates = c.storage.iter().filter(|(n, s)| {
            matches!(n.as_str(), "admin" | "owner" | "next_owner")
                && s.ty == "Address"
                && s.class != 0
                && s.indices.is_empty()
        });
        let (n, _) = candidates.next()?;
        candidates.next().is_none().then_some(n)
    };
    match (f.name.as_str(), types.as_slice()) {
        ("set_admin" | "set_owner", ["Address"]) | ("upgrade", ["Bytes32"]) => {
            let owner = authority()?;
            let upgrade = f.name == "upgrade";
            p.name = if upgrade { "Upgradeable" } else { "Ownable" };
            let scope = observe(c, types[0], &var(0));
            let principal = Term::Read {
                old: true,
                name: owner.clone(),
                getter: None,
                keys: vec![],
                default: None,
            };
            let auth = format!(
                "Observation.auth s.self {} a false [{scope}]",
                quoted(&f.name)
            );
            if upgrade {
                p.add(format!("authorized(old({owner})) for invocation before upgrade"),format!("(∃ a, s.s_{owner} = some a ∧ List.Sublist [{auth}, Observation.host \"upgrade\" [.bytes \"Bytes\" {}]] (t.trace.drop s.trace.length))",var(0)));
                p.add(
                    format!("upgraded_to({})", arg(0)),
                    format!("t.installed s.self = some {}", var(0)),
                );
                p.check(Observation::Upgrade);
            } else {
                p.add(
                    format!("authorized(old({owner})) for invocation"),
                    format!("(∃ a, s.s_{owner} = some a ∧ {auth} ∈ t.trace.drop s.trace.length)"),
                );
                p.check(Observation::Auth(principal, None));
                p.add(
                    format!("{owner} == {}", arg(0)),
                    format!("t.s_{owner} = some {}", var(0)),
                );
                p.check(Observation::Store(
                    owner.clone(),
                    vec![],
                    Term::Param(arg(0).into()),
                ));
            }
        }
        ("pause" | "unpause", [] | ["Address"]) => {
            let getter = c.functions.iter().find(|g| {
                g.public && g.name == "paused" && g.params.is_empty() && g.output == "bool"
            })?;
            let [ret] = getter.body.as_slice() else {
                return None;
            };
            if ret.op != "return" || ret.args[0].op != "@read_or" {
                return None;
            }
            let read = &ret.args[0].args;
            let n = read[0].op.trim_start_matches('#');
            let storage = c.storage.get(n)?;
            if !storage.indices.is_empty() || storage.class == 0 || read[1].op != "false" {
                return None;
            }
            p.name = "Pausable";
            let next = f.name == "pause";
            let paused = |old: bool| {
                Observation::Predicate(Term::Binary(
                    "==".into(),
                    Box::new(Term::Read {
                        old,
                        name: n.into(),
                        getter: None,
                        keys: vec![],
                        default: Some(Box::new(Term::Literal("false".into()))),
                    }),
                    Box::new(Term::Literal((next != old).to_string())),
                ))
            };
            p.add(
                format!("old(paused()) == {}", !next),
                format!("s.s_{}.getD false = {}", id(n), !next),
            );
            p.check(paused(true));
            p.add(
                format!("paused() == {next}"),
                format!("t.s_{}.getD false = {next}", id(n)),
            );
            p.check(paused(false));
        }
        _ if !ir.spec.fungible => return None,
        ("transfer_from", ["Address", "Address", "Address", "i128"])
        | ("burn_from", ["Address", "Address", "i128"])
        | ("burn", ["Address", "i128"])
        | ("approve", ["Address", "Address", "i128", "u32"])
        | ("transfer", ["Address", "MuxedAddress" | "Address", "i128"])
        | ("mint", ["Address", "i128"]) => {
            let method = f.name.as_str();
            let delegated = method.ends_with("_from");
            let burn = method.starts_with("burn");
            let i = if method == "approve" {
                2
            } else {
                types.len() - 1
            };
            let amount = var(i);
            if !matches!(method, "transfer" | "mint") {
                p.add(
                    format!("authorized({})", arg(0)),
                    format!(
                        "(t.auth.drop s.auth.length).any (fun a => a.1 == {}) = true",
                        var(0)
                    ),
                );
                p.check(Observation::Predicate(Term::Authorized(
                    Box::new(Term::Param(arg(0).into())),
                    false,
                )));
            }
            p.add(format!("{} >= 0", arg(i)), format!("0 ≤ {amount}"));
            p.check(Observation::Predicate(Term::Binary(
                ">=".into(),
                Box::new(Term::Param(arg(i).into())),
                Box::new(Term::Literal("0".into())),
            )));
            if burn || delegated {
                let Term::Binary(_, supply, _) = &ir.spec.invariants[0] else {
                    return None;
                };
                let Term::Read {
                    name,
                    default: Some(d),
                    ..
                } = supply.as_ref()
                else {
                    return None;
                };
                let after = term(supply);
                let before = format!("((s.s_{}).getD {})", id(name), term(d));
                let delta = if burn {
                    format!(" - {}", arg(i))
                } else {
                    String::new()
                };
                let sub = if burn {
                    format!(" - {amount}")
                } else {
                    String::new()
                };
                p.add(
                    format!("total_supply() == old(total_supply()){delta}"),
                    format!("{after} = {before}{sub}"),
                );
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
                p.check(Observation::Predicate(Term::Binary(
                    "==".into(),
                    supply.clone(),
                    old,
                )));
            }
            let action = method.trim_end_matches("_from");
            let start = usize::from(delegated);
            let mut topics = vec![format!(".text \"Symbol\" \"{action}\"")];
            let mut labels = vec![format!("'{action}'")];
            for (j, t) in types.iter().enumerate().take(i).skip(start) {
                let proj = if *t == "MuxedAddress" { ".1" } else { "" };
                topics.push(format!(".text \"Address\" {}{proj}", var(j)));
                labels.push(if proj.is_empty() {
                    arg(j).into()
                } else {
                    format!("address({})", arg(j))
                });
            }
            let number = format!("Val.number \"i128\" {amount}");
            let data = match method {
                "mint" | "burn" | "burn_from" if schema(c, "Amount", &[("amount", "i128")]) => {
                    Some((
                        format!("Amount({})", arg(i)),
                        format!("R_Amount.toVal ⟨{amount}⟩"),
                    ))
                }
                "approve"
                    if schema(
                        c,
                        "AllowanceData",
                        &[("amount", "i128"), ("live_until_ledger", "u32")],
                    ) =>
                {
                    Some((
                        format!("AllowanceData({}, {})", arg(i), arg(3)),
                        format!("R_AllowanceData.toVal ⟨{amount},{}⟩", var(3)),
                    ))
                }
                "transfer"
                    if types[1] == "MuxedAddress"
                        && schema(
                            c,
                            "Payment",
                            &[("amount", "i128"), ("to_muxed_id", "Option<u64>")],
                        )
                        && schema(c, "Amount", &[("amount", "i128")]) =>
                {
                    Some((
                        format!("payment({}, muxed_id({}))", arg(i), arg(1)),
                        format!(
                            "if {}.2 = none then {number} else R_Payment.toVal ⟨{amount},{}.2.map Int.ofNat⟩",
                            var(1),
                            var(1)
                        ),
                    ))
                }
                "transfer_from" if schema(c, "Amount", &[("amount", "i128")]) => {
                    Some((arg(i).into(), number))
                }
                _ => None,
            };
            let payload = data.is_some();
            if let Some((label, value)) = data {
                p.add(
                    format!("single_event([{}], {label})", labels.join(", ")),
                    format!(
                        "t.events = s.events ++ [([{}], ({value}))]",
                        topics.join(", ")
                    ),
                );
            } else {
                p.add(
                    format!("single_event_topics({})", labels.join(", ")),
                    format!(
                        "(∃ data, t.events = s.events ++ [([{}], data)])",
                        topics.join(", ")
                    ),
                );
            }
            p.check(Observation::TokenEvent(start, i, payload));
            if delegated {
                allowance(c, &mut p, arg(1), arg(0), arg(i));
            }
        }
        _ => return None,
    }
    Some(p)
}

fn schema(c: &Contract, name: &str, types: &[(&str, &str)]) -> bool {
    c.records.get(name).is_some_and(|xs| {
        xs.iter()
            .map(|(n, t)| (n.as_str(), t.as_str()))
            .eq(types.iter().copied())
    })
}

// The OZ allowance is a temporary entry with a second, logical deadline.
// Check the live pre-state and the actual write, not a possibly failing view.
fn allowance(c: &Contract, p: &mut Profile, owner: &str, spender: &str, n: &str) {
    let Some((field, _)) = c.storage.iter().find(|(_, s)| {
        s.class == 0
            && s.key == "Allowance"
            && s.indices == ["AllowanceKey"]
            && s.ty == "AllowanceData"
    }) else {
        return;
    };
    if !schema(
        c,
        "AllowanceKey",
        &[("owner", "Address"), ("spender", "Address")],
    ) || !schema(
        c,
        "AllowanceData",
        &[("amount", "i128"), ("live_until_ledger", "u32")],
    ) {
        return;
    }
    let storage = field.clone();
    let field = id(field);
    p.add(format!("spends_live_allowance({owner}, {spender}, {n})"),format!("(let k : R_AllowanceKey := ⟨v_{owner},v_{spender}⟩
     let g := (s.s_{field} k).getD ⟨0,0⟩
     let live : R_AllowanceData := if expired s ⟨0,\"Allowance\",[k.toVal]⟩ || g.f_live_until_ledger < s.sequence then ⟨0,0⟩ else g
     v_{n} ≤ live.f_amount ∧ t.s_{field} k = if 0 < v_{n} then some ⟨live.f_amount - v_{n},live.f_live_until_ledger⟩ else s.s_{field} k)"));
    p.check(Observation::Allowance(storage));
}
