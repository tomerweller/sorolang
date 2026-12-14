//! Single-site mutations of the expanded contract, before type checking.
use super::*;

const LIMIT: usize = 24;
const SCOPES: [&str; 3] = ["root", "imported", "policy_guard"];

enum Edit {
    Remove,
    Replace(&'static str),
}

fn edit(stmt: &syntax::Stmt) -> Option<Edit> {
    match stmt.op.as_str() {
        "auth" | "emit" | "check" | "write" | "delete" | "extend" => Some(Edit::Remove),
        _ => Some(Edit::Replace(match stmt.args.first()?.op.as_str() {
            "+" => "-",
            "-" => "+",
            "<" => "<=",
            ">" => ">=",
            "==" => "!=",
            "!=" => "==",
            _ => return None,
        })),
    }
}

pub(super) fn run(s: &Suite, corpus: &[explore::Sequence], baseline: &Evidence) -> Result<Json> {
    let (mut source, _) = syntax::parse_suite(&s.src, s.root).map_err(err)?;
    source.tests.clear();
    let source = crate::modules::expand(source).map_err(err)?;
    let mut sites = SCOPES.map(|_| vec![]);
    for (i, f) in source.functions.iter().enumerate() {
        // Expansion prepends one check per guarded boundary, outermost first.
        let guards = source
            .boundaries
            .get(&f.name)
            .into_iter()
            .flatten()
            .filter(|(_, rule)| rule.is_some())
            .count();
        for (j, stmt) in f.body.iter().enumerate() {
            if let Some(change) = edit(stmt) {
                let scope = if j < guards {
                    2
                } else {
                    usize::from(f.imported)
                };
                sites[scope].push((i, j, change));
            }
        }
    }

    // Share the budget so a large wrapper cannot crowd out its dependencies.
    let mut rows = vec![];
    let eligible: usize = sites.iter().map(Vec::len).sum();
    let mut counts = json!({});
    for (scope, group) in SCOPES.iter().zip(&sites) {
        counts[scope] = json!({"eligible":group.len(), "attempted":0});
    }
    'sample: for index in 0..LIMIT {
        for (scope, group) in SCOPES.iter().zip(&sites) {
            let Some(&(i, j, ref change)) = group.get(index) else {
                continue;
            };
            let mut changed = source.clone();
            let body = &mut changed.functions[i].body;
            let kind = match change {
                Edit::Remove => format!("remove {}", body.remove(j).op),
                Edit::Replace(op) => {
                    let old = std::mem::replace(&mut body[j].args[0].op, (*op).into());
                    format!("{old} to {op}")
                }
            };
            let (status, detector, reason) = match evaluate(s, corpus, baseline, changed) {
                Ok(outcome) => outcome,
                Err(msg) => ("inconclusive", None, msg),
            };
            counts[scope]["attempted"] = json!(index + 1);
            rows.push(json!({"method":source.functions[i].name,"statement":j+1,
                "scope":scope,"mutation":kind,"status":status,"source":detector,"reason":reason}));
            if rows.len() == LIMIT {
                break 'sample;
            }
        }
    }
    Ok(json!({"rows":rows, "summary":{
        "eligible":eligible, "attempted":rows.len(), "limit":LIMIT,
        "truncated":eligible > LIMIT, "scopes":counts,
        "selection":"Round-robin across expanded root, imported and policy guard sites. Remove auth/emit/check/write/delete/extend, otherwise replace +, -, <, >, == or != on the first argument only.",
        "exclusions":"No nested expression search, fixture tests or external contract mutations."
    }}))
}

type Outcome = (&'static str, Option<&'static str>, String);

fn evaluate(
    s: &Suite,
    corpus: &[explore::Sequence],
    baseline: &Evidence,
    changed: syntax::Contract,
) -> Result<Outcome> {
    let ir = crate::ir::check(changed).map_err(err)?;
    let wasm = crate::backend::emit(&ir, s.protocol).map_err(err)?;
    let hash = digest(&wasm);
    if hash == baseline.hash {
        return Err("identical WASM".into());
    }
    // Keep the original requirements, including any expanded view predicates.
    // Inference normally runs first in observe(); defer it so it cannot hide
    // an authored failure on the same call or later in the suite.
    let mut p = Program {
        wasm,
        schema: ir.contract,
        spec: crate::spec::check(&s.program.schema).map_err(err)?,
        observations: Default::default(),
    };
    let evidence = || Evidence {
        hash,
        seed: baseline.seed,
        cases: baseline.cases,
        ..Default::default()
    };
    let mut e = evidence();
    if let Err(msg) = s.examples(&p, &mut e, true) {
        if e.refuted.is_some() {
            return Ok(("detected", Some("spec"), msg));
        }
        // Only classify known assertion/invocation failures. Ignore the test
        // title and shrunk bindings; neither is evidence of a failed check.
        let failure = s
            .tests
            .iter()
            .find_map(|case| msg.strip_prefix(&case.name))
            .and_then(|text| text.lines().next())
            .unwrap_or_default();
        if failure.contains("assertion failed:")
            || failure.contains(", expected ")
            || failure.contains(": Error(")
            || failure.contains("unexpected mock call")
            || failure.ends_with("unused mock expectations")
            || failure.contains("expected a failed host invocation")
        {
            return Ok(("detected", Some("test"), msg));
        }
        return Err(msg);
    }
    if (!p.spec.methods.is_empty() || !p.spec.invariants.is_empty())
        && let Err(msg) = explore::replay(s, &p, corpus, &mut e)
    {
        return if e.refuted.is_some() {
            Ok(("detected", Some("spec"), msg))
        } else {
            Err(msg)
        };
    }
    p.spec = Default::default();
    p.observations = s.program.observations.clone();
    let mut e = evidence();
    match s
        .examples(&p, &mut e, true)
        .and_then(|_| explore::replay(s, &p, corpus, &mut e))
    {
        Ok(()) => Ok(("survived", None, String::new())),
        Err(msg) if e.refuted.is_some() => Ok(("inferred_only", Some("inferred"), msg)),
        Err(msg) => Err(msg),
    }
}
