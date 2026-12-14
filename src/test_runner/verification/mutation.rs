//! Compile independent, single-site mutants in memory. Only a failed
//! assertion, rejected expected success or violated claim counts as detection.
use super::*;
pub(super) fn run(
    s: &Suite,
    corpus: &[explore::Sequence],
    baseline: &Evidence,
) -> Result<Vec<Json>> {
    let (mut source, _) = syntax::parse_suite(&s.src, s.root).map_err(err)?;
    source.tests.clear();
    let mut results = vec![];
    for (i, f) in source.functions.iter().enumerate() {
        for (j, stmt) in f.body.iter().enumerate() {
            let mut changed = source.clone();
            let body = &mut changed.functions[i].body;
            let kind = match stmt.op.as_str() {
                "auth" | "emit" | "check" | "write" | "delete" | "extend" => {
                    body.remove(j);
                    format!("remove {}", stmt.op)
                }
                _ if stmt.args.first().is_some_and(|a| {
                    matches!(a.op.as_str(), "+" | "-" | "<" | ">" | "==" | "!=")
                }) =>
                {
                    let expr = &mut body[j].args[0];
                    let old = expr.op.clone();
                    expr.op = match old.as_str() {
                        "+" => "-",
                        "-" => "+",
                        "<" => "<=",
                        ">" => ">=",
                        "==" => "!=",
                        _ => "==",
                    }
                    .into();
                    format!("{old} to {}", expr.op)
                }
                _ => continue,
            };
            let mut e = Evidence {
                seed: baseline.seed,
                cases: baseline.cases,
                ..Default::default()
            };
            let (status, reason) = match compile_contract(changed, s.protocol) {
                Err(msg) => ("inconclusive", msg),
                Ok(mut p) => {
                    p.spec = crate::spec::check(&s.program.schema).map_err(err)?;
                    p.observations = s.program.observations.clone();
                    e.hash = digest(&p.wasm);
                    if e.hash == baseline.hash {
                        ("inconclusive", "identical WASM".into())
                    } else {
                        let result = s
                            .examples(&p, &mut e, true)
                            .and_then(|_| explore::replay(s, &p, corpus, &mut e));
                        match result {
                            Ok(()) => ("survived", String::new()),
                            Err(msg)
                                if msg.contains("violated ")
                                    || msg.contains("expected")
                                    || msg.contains("assertion failed")
                                    || msg.contains("Error(")
                                    || msg.contains("changed storage") =>
                            {
                                ("detected", msg)
                            }
                            Err(msg) => ("inconclusive", msg),
                        }
                    }
                }
            };
            results.push(json!({"method":f.name,"statement":j+1,"mutation":kind,"status":status,"reason":reason}));
            if results.len() == 24 {
                return Ok(results);
            }
        }
    }
    Ok(results)
}
