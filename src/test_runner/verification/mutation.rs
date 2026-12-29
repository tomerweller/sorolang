//! Single-site mutations of the expanded contract, before type checking.
use super::*;
use std::collections::BTreeSet;
use syntax::{BinaryOp, ExprKind, Stmt, StmtKind};

pub(super) const LIMIT: usize = 24;
const SCOPES: [&str; 3] = ["root", "imported", "policy_guard"];

enum Edit {
    Remove(&'static str),
    Replace(BinaryOp),
}

fn edit(stmt: &Stmt) -> Option<Edit> {
    use StmtKind::*;
    Some(match &stmt.kind {
        Auth { .. } => Edit::Remove("auth"),
        Emit { .. } => Edit::Remove("emit"),
        Check { .. } => Edit::Remove("check"),
        Write { .. } => Edit::Remove("write"),
        Delete { .. } => Edit::Remove("delete"),
        Extend { .. } => Edit::Remove("extend"),
        Let { value, .. }
        | Do(value)
        | Discard(value)
        | Return(value)
        | If {
            condition: value, ..
        } => {
            let ExprKind::Binary { op, .. } = value.kind else {
                return None;
            };
            Edit::Replace(match op {
                BinaryOp::Add => BinaryOp::Sub,
                BinaryOp::Sub => BinaryOp::Add,
                BinaryOp::Lt => BinaryOp::Le,
                BinaryOp::Gt => BinaryOp::Ge,
                BinaryOp::Eq => BinaryOp::Ne,
                BinaryOp::Ne => BinaryOp::Eq,
                _ => return None,
            })
        }
    })
}

#[derive(Clone, Copy)]
enum Arm {
    Then(usize),
    Else(usize),
}

struct Site {
    function: usize,
    statement: usize,
    path: Vec<Arm>,
    index: usize,
    edit: Edit,
}

impl Site {
    fn apply(&self, mut body: &mut Vec<Stmt>) -> String {
        for arm in &self.path {
            body = match *arm {
                Arm::Then(i) => {
                    let StmtKind::If { then_body, .. } = &mut body[i].kind else {
                        unreachable!()
                    };
                    then_body
                }
                Arm::Else(i) => {
                    let StmtKind::If {
                        else_body: Some(otherwise),
                        ..
                    } = &mut body[i].kind
                    else {
                        unreachable!()
                    };
                    otherwise
                }
            };
        }
        match self.edit {
            Edit::Remove(name) => {
                body.remove(self.index);
                format!("remove {name}")
            }
            Edit::Replace(new_op) => {
                let mut args = body[self.index].expressions_mut();
                let ExprKind::Binary { op, .. } = &mut args.next().unwrap().kind else {
                    unreachable!()
                };
                let old = std::mem::replace(op, new_op);
                format!("{} to {}", old.token(), new_op.token())
            }
        }
    }
}

// Reports count the if condition, each explicit else and each join. Only
// real statements are eligible; use a structural path to edit the clone.
fn collect(
    body: &[Stmt],
    path: &mut Vec<Arm>,
    ordinal: &mut usize,
    add: &mut impl FnMut(usize, &[Arm], usize, Edit),
) {
    for (index, stmt) in body.iter().enumerate() {
        *ordinal += 1;
        if let Some(edit) = edit(stmt) {
            add(*ordinal, path, index, edit);
        }
        if let StmtKind::If {
            then_body,
            else_body,
            ..
        } = &stmt.kind
        {
            path.push(Arm::Then(index));
            collect(then_body, path, ordinal, add);
            path.pop();
            if let Some(otherwise) = else_body {
                *ordinal += 1;
                path.push(Arm::Else(index));
                collect(otherwise, path, ordinal, add);
                path.pop();
            }
            *ordinal += 1;
        }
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

#[derive(Serialize, Clone, Copy, Debug, PartialEq)]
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

#[derive(Default)]
struct Candidates {
    eligible: usize,
    sites: Vec<Site>,
}

fn candidates(
    source: &syntax::Contract,
    reachable: &BTreeSet<String>,
) -> [Candidates; SCOPES.len()] {
    let mut groups = SCOPES.map(|_| Candidates::default());
    for (i, f) in source.functions.iter().enumerate() {
        if !reachable.contains(&f.name) {
            continue;
        }
        // Expansion prepends one check per guarded boundary, outermost first.
        let guards = source
            .boundaries
            .get(&f.name)
            .into_iter()
            .flatten()
            .filter(|(_, guarded)| *guarded)
            .count();
        collect(
            &f.body,
            &mut vec![],
            &mut 0,
            &mut |statement, path, index, edit| {
                let scope = if statement <= guards {
                    2
                } else {
                    usize::from(f.imported)
                };
                let group = &mut groups[scope];
                group.eligible += 1;
                // No scope can consume more than the entire shared budget.
                if group.sites.len() == LIMIT {
                    return;
                }
                group.sites.push(Site {
                    function: i,
                    statement,
                    path: path.to_vec(),
                    index,
                    edit,
                });
            },
        );
    }
    groups
}

#[test]
fn count_all_sites_but_keep_only_the_first_budget_per_scope() {
    let writes = "write n = 1; ".repeat(LIMIT + 5);
    let src = format!(
        "contract C {{
        instance n: u32
        pub fn first() {{ if true {{ {writes} }} }}
        pub fn second() {{ write n = 2 }}
        pub fn imported() {{ if false {{}} else {{ {writes} }} }}
    }}"
    );
    let mut source = syntax::parse(&src, std::path::Path::new(".")).unwrap();
    source.functions[2].imported = true;
    let reachable = source.functions.iter().map(|f| f.name.clone()).collect();
    let [root, imported, guards] = candidates(&source, &reachable);
    assert_eq!(root.eligible, LIMIT + 6);
    assert_eq!(imported.eligible, LIMIT + 5);
    assert_eq!(guards.eligible, 0);
    for (group, first) in [(root, 2), (imported, 3)] {
        assert_eq!(group.sites.len(), LIMIT);
        for (i, site) in group.sites.iter().enumerate() {
            assert_eq!(site.statement, first + i);
            assert_eq!(site.path.len(), 1);
        }
    }
}

#[test]
fn candidates_skip_dead_expanded_functions() {
    let writes = "write n = 1; ".repeat(LIMIT + 5);
    let src = format!(
        "contract C {{
        instance n: u32
        fn dead() {{ {writes} }}
        pub fn live() {{ write n = 2 }}
    }}"
    );
    let source = syntax::parse(&src, std::path::Path::new(".")).unwrap();
    let reachable = BTreeSet::from(["live".to_string()]);
    let [root, imported, guards] = candidates(&source, &reachable);
    assert_eq!(root.eligible, 1);
    assert_eq!(imported.eligible, 0);
    assert_eq!(guards.eligible, 0);
    assert_eq!(root.sites.len(), 1);
    assert_eq!(source.functions[root.sites[0].function].name, "live");
}

pub(super) fn run(s: &Suite, corpus: &[explore::Sequence], baseline: &Evidence) -> Result<Run> {
    let source = s
        .expanded
        .as_ref()
        .ok_or("missing expanded mutation source")?;
    let reachable = s
        .program
        .schema
        .functions
        .iter()
        .map(|f| f.name.clone())
        .collect();
    let groups = candidates(source, &reachable);

    // Share the budget so a large wrapper cannot crowd out its dependencies.
    let mut rows = vec![];
    let mut counts = groups.each_ref().map(|group| Counts {
        eligible: group.eligible,
        attempted: 0,
    });
    'sample: for index in 0..LIMIT {
        for ((scope, group), count) in SCOPES.into_iter().zip(&groups).zip(&mut counts) {
            let Some(site) = group.sites.get(index) else {
                continue;
            };
            let i = site.function;
            let mut changed = source.clone();
            let kind = site.apply(&mut changed.functions[i].body);
            // Removing a leading guard also removes its boundary marker.
            // The original obligations still come from the unmutated program.
            if scope == "policy_guard" {
                let chain = changed
                    .boundaries
                    .get_mut(&source.functions[i].name)
                    .unwrap();
                chain
                    .iter_mut()
                    .filter(|(_, guarded)| *guarded)
                    .nth(site.index)
                    .unwrap()
                    .1 = false;
            }
            let (outcome, reason) = evaluate(s, corpus, baseline, changed)
                .unwrap_or_else(|msg| (Outcome::Inconclusive, msg));
            count.attempted += 1;
            rows.push(Row {
                method: source.functions[i].name.clone(),
                statement: site.statement,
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
    let ir = crate::ir::check(changed).map_err(|e| s.input.diagnostic_in(&s.sources, e))?;
    let wasm = crate::backend::emit(&ir).map_err(|e| s.input.diagnostic_in(&s.sources, e))?;
    let hash = digest(&wasm);
    if hash == baseline.hash {
        return Err("identical WASM".into());
    }
    // Keep the original requirements, including any expanded view predicates.
    let p = Program {
        wasm,
        schema: ir.into_contract(),
        checks: s.program.checks.clone(),
    };
    let mut e = Evidence {
        hash,
        seed: baseline.seed,
        cases: baseline.cases,
        mutation: Some(MutationEvidence::default()),
        ..Default::default()
    };
    let result = s
        .examples(&mut e, Some(&p))
        .and_then(|_| explore::replay(s, &p, corpus, &mut e));
    let mutation = e.mutation.unwrap();
    if let Err(msg) = result {
        return match mutation.example {
            Some(ExampleFailure::Expectation) => Ok((Outcome::Test, msg)),
            None if e.refuted.is_some() => Ok((Outcome::Spec, msg)),
            _ => Err(msg),
        };
    }
    match mutation.inferred {
        Some(f) if f.id.is_some() => Ok((Outcome::Inferred, f.message)),
        Some(f) => Err(f.message),
        None => Ok((Outcome::Survived, String::new())),
    }
}

#[test]
fn simultaneous_refutation_preserves_test_and_evaluator_attribution() {
    let root = Path::new(".");
    for (assertion, expected) in [
        ("next(1) == 2", Outcome::Test),
        ("2 / next(1) == 1", Outcome::Inconclusive),
        ("next(1) <= 2", Outcome::Spec),
    ] {
        let input = syntax::SuiteSource::inline(format!(
            r#"contract C {{
                pub fn next(x: u32) -> u32 {{ return x + 1 }}
                spec {{ next(x) {{ ensures result == 2 }} }}
            }}
            test "next" {{ assert {assertion} }}"#
        ));
        let ast = input.parse(root).unwrap();
        let options = Options {
            mode: Mode::Deep,
            ..Default::default()
        };
        let (suite, _, ()) = Suite::compile(root, &input, ast, &options, |_, _| ()).unwrap();
        let mut baseline = Evidence::default();
        suite.examples(&mut baseline, None).unwrap();
        let data = run(&suite, &[], &baseline).unwrap();
        let row = &data.rows[0];
        assert_eq!(row.outcome, expected, "{assertion}: {}", row.reason);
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
    );
    let ast = input.parse(&root).unwrap();
    let options = Options {
        mode: Mode::Deep,
        ..Default::default()
    };
    let (suite, _, ()) = Suite::compile(&root, &input, ast, &options, |_, _| ()).unwrap();
    let mut baseline = Evidence::default();
    suite.examples(&mut baseline, None).unwrap();
    assert_eq!(baseline.examples, 2);
    assert_eq!(
        suite
            .case_results(&mut Evidence::default(), Some(&suite.program))
            .collect::<Result<Vec<_>>>()
            .unwrap(),
        ["release"]
    );
    fs::remove_file(module).unwrap();
    let data = run(&suite, &[], &baseline).unwrap();
    fs::remove_dir(root).unwrap();
    let row = &data.rows[0];
    assert_eq!(row.scope, "imported");
    assert!(matches!(row.outcome, Outcome::Test));
    assert!(row.reason.contains("release"));
}
