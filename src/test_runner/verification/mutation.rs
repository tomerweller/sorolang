//! Single-site mutations of the expanded contract, before type checking.
use super::*;

pub(super) const LIMIT: usize = 24;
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

pub(super) struct Run {
    pub rows: Vec<Row>,
    pub scopes: BTreeMap<&'static str, Counts>,
}

#[derive(Serialize)]
pub(super) struct Counts {
    pub eligible: usize,
    pub attempted: usize,
}

#[derive(Serialize)]
pub(super) struct Row {
    method: String,
    statement: usize,
    scope: &'static str,
    mutation: String,
    #[serde(flatten)]
    pub outcome: Outcome,
    reason: String,
}

#[derive(Serialize, Clone, Copy)]
#[serde(into = "Verdict")]
pub(super) enum Outcome {
    Test,
    Spec,
    Inferred,
    Survived,
    Inconclusive,
}

#[derive(Serialize)]
struct Verdict {
    status: &'static str,
    source: Option<&'static str>,
}

impl From<Outcome> for Verdict {
    fn from(outcome: Outcome) -> Self {
        let (status, source) = match outcome {
            Outcome::Test => ("detected", Some("test")),
            Outcome::Spec => ("detected", Some("spec")),
            Outcome::Inferred => ("inferred_only", Some("inferred")),
            Outcome::Survived => ("survived", None),
            Outcome::Inconclusive => ("inconclusive", None),
        };
        Self { status, source }
    }
}

pub(super) fn run(s: &Suite, corpus: &[explore::Sequence], baseline: &Evidence) -> Result<Run> {
    let source = s
        .expanded
        .as_ref()
        .ok_or("missing expanded mutation source")?;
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
    let mut counts = sites.each_ref().map(|group| Counts {
        eligible: group.len(),
        attempted: 0,
    });
    'sample: for index in 0..LIMIT {
        for ((scope, group), count) in SCOPES.into_iter().zip(&sites).zip(&mut counts) {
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
            let (outcome, reason) = evaluate(s, corpus, baseline, changed)
                .unwrap_or_else(|msg| (Outcome::Inconclusive, msg));
            count.attempted += 1;
            rows.push(Row {
                method: source.functions[i].name.clone(),
                statement: j + 1,
                scope,
                mutation: kind,
                outcome,
                reason,
            });
            if rows.len() == LIMIT {
                break 'sample;
            }
        }
    }
    Ok(Run {
        rows,
        scopes: SCOPES.into_iter().zip(counts).collect(),
    })
}

fn evaluate(
    s: &Suite,
    corpus: &[explore::Sequence],
    baseline: &Evidence,
    changed: syntax::Contract,
) -> Result<(Outcome, String)> {
    let ir = crate::ir::check(changed).map_err(|e| s.input.diagnostic(e))?;
    let wasm = crate::backend::emit(&ir, s.protocol).map_err(|e| s.input.diagnostic(e))?;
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
        checks: s.program.checks.native_only(),
    };
    let evidence = || Evidence {
        hash,
        seed: baseline.seed,
        cases: baseline.cases,
        ..Default::default()
    };
    let mut e = evidence();
    if let Err(msg) = s.examples(&mut e, Some(&p)) {
        if e.refuted.is_some() {
            return Ok((Outcome::Spec, msg));
        }
        if e.expectation_failed {
            return Ok((Outcome::Test, msg));
        }
        return Err(msg);
    }
    if !p.checks.is_empty()
        && let Err(msg) = explore::replay(s, &p, corpus, &mut e)
    {
        return if e.refuted.is_some() {
            Ok((Outcome::Spec, msg))
        } else {
            Err(msg)
        };
    }
    p.checks = s.program.checks.derived_only();
    let mut e = evidence();
    match s
        .examples(&mut e, Some(&p))
        .and_then(|_| explore::replay(s, &p, corpus, &mut e))
    {
        Ok(()) => Ok((Outcome::Survived, String::new())),
        Err(msg) if e.refuted.is_some() => Ok((Outcome::Inferred, msg)),
        Err(msg) => Err(msg),
    }
}

#[test]
fn mutations_use_the_compiled_import_and_skip_fixture_cases() {
    let root = PathBuf::from(format!("target/mutation-import-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    let module = root.join("child.soro");
    fs::write(
        &module,
        "contract Child { pub view fn next(n: u32) -> u32 { return n + 1 } }",
    )
    .unwrap();
    let input = syntax::SuiteSource::new(
        "contract Parent {\nmodule child = \"./child\"()\nexport next from child\n}".into(),
        Some(
            r#"fixture extra { pub fn helper() -> u32 { return 7 } }
test "fixture only" with extra { assert helper() == 7 }
test "release" { assert next(2) == 3 }"#,
        ),
    )
    .unwrap();
    let ast = input.parse(&root).unwrap();
    let (suite, _, ()) = Suite::compile(&root, &input, ast, input.protocol, true, |_| ()).unwrap();
    let mut baseline = Evidence::default();
    suite.examples(&mut baseline, None).unwrap();
    assert_eq!(baseline.examples, 2);
    assert_eq!(suite.cases(Some(&suite.program)).count(), 1);
    fs::remove_file(module).unwrap();
    let data = run(&suite, &[], &baseline).unwrap();
    fs::remove_dir(root).unwrap();
    let row = &data.rows[0];
    assert_eq!(row.scope, "imported");
    assert!(matches!(row.outcome, Outcome::Test));
    assert!(row.reason.contains("release"));
}
