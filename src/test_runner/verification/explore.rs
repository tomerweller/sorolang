use super::*;

#[derive(Clone)]
struct Action {
    name: String,
    args: Vec<ScVal>,
    auth: bool,
    ledger: u32,
}
#[derive(Clone)]
pub(super) struct Sequence {
    init: Vec<ScVal>,
    steps: Vec<Action>,
    adversary: Option<&'static str>,
}

fn mismatch(a: &trace::Call, b: &trace::Call) -> Option<&'static str> {
    macro_rules! compare {
        ($($field:ident),*) => {
            $(if a.$field != b.$field {
                return Some(stringify!($field));
            })*
        };
    }
    compare!(
        deployment,
        success,
        outcome,
        before,
        before_code,
        code,
        storage,
        auth,
        events,
        upgrade
    );
    None
}

pub(super) struct Difference {
    step: usize,
    field: &'static str,
    candidate: trace::Call,
    reference: trace::Call,
}

fn same_call(a: &trace::Call, b: &trace::Call) -> bool {
    a.name == b.name && mismatch(a, b).is_none()
}

// Keep both sides of the original observation. Comparing just the field can
// swap a deletion for a different write, or a contract error for a trap.
impl PartialEq for Difference {
    fn eq(&self, other: &Self) -> bool {
        same_call(&self.candidate, &other.candidate) && same_call(&self.reference, &other.reference)
    }
}

impl Sequence {
    fn replay(
        &self,
        c: &crate::ir::Contract,
        expected: &[trace::Call],
        difference: Option<&Difference>,
    ) -> Result<String> {
        let at = |step| difference.filter(|d| d.step == step);
        let list = |args: &[ScVal]| {
            args.iter()
                .map(values::literal)
                .collect::<Vec<_>>()
                .join(", ")
        };
        let mut text = "test \"regression: generated sequence\" {\n    mock auth\n".to_string();
        if let Some(mode) = self.adversary {
            for i in 1..=4 {
                text += &format!("    env::adversary(env::address({i}), '{mode}')\n");
            }
        }
        let init = format!("env::init({})", list(&self.init));
        if let Some(reference) = expected.first().filter(|call| !call.success) {
            text += &format!(
                "    assert env::fails({init}) == {}\n",
                values::literal(&reference.outcome)
            );
            replay_observations(c, &mut text, None, reference, at(0))?;
            return Ok(text + "}\n");
        }
        text += &format!("    assert {init} == unit\n");
        if let Some(reference) = expected.first() {
            replay_observations(c, &mut text, None, reference, at(0))?;
        }
        for (i, a) in self.steps.iter().enumerate() {
            text += if a.auth {
                "    mock auth\n"
            } else {
                "    deny auth\n"
            };
            text += &format!(
                "    env::ledger({}, {}u64)\n",
                a.ledger,
                a.ledger as u64 * 5
            );
            let args = list(&a.args);
            let call = format!(
                "env::try_call('{}'{}{})",
                a.name,
                if args.is_empty() { "" } else { ", " },
                args
            );
            if let Some(reference) = expected.get(i + 1) {
                replay_observations(c, &mut text, Some(&call), reference, at(i + 1))?;
            } else {
                text += &format!("    _ = {call}\n")
            }
        }
        Ok(text + "}\n")
    }
    fn differential_replay(
        &self,
        s: &Suite,
        reference: &Program,
        difference: &Difference,
    ) -> Result<String> {
        let trace = self.execute(s, reference)?;
        let test = self.replay(&s.program.schema, &trace, Some(difference))?;
        // Validate the assertions alone. The reference WASM doesn't inherit
        // the candidate's view declarations or other native requirements.
        let input = syntax::SuiteSource::new(s.input.contract().into(), Some(&test));
        let ast = input.parse(s.root)?;
        let case = ast.tests.last().ok_or("missing replay test")?;
        let run = |t: &mut Test| {
            for step in &case.checks {
                t.step(step)?;
            }
            t.verify_mocks()
        };
        run(&mut Test::new(&reference.wasm, &reference.schema, s.root)?)?;
        let mut candidate = Test::new(&s.program.wasm, &s.program.schema, s.root)?;
        let Err(reason) = run(&mut candidate) else {
            return Err("the candidate also passed the test".into());
        };
        if candidate.expectation_failed.is_some()
            && candidate.calls.len() == difference.step + 1
            && candidate
                .calls
                .last()
                .is_some_and(|call| same_call(call, &difference.candidate))
        {
            Ok(test)
        } else {
            Err(reason)
        }
    }
    fn execute(&self, s: &Suite, p: &Program) -> Result<Vec<trace::Call>> {
        let mut t = Test::new(&p.wasm, &p.schema, s.root)?;
        let id = t.current.clone();
        t.mock_auth()?;
        if let Some(mode) = self.adversary {
            for i in 1..=4 {
                t.adversary(&fixture_contract(i), mode)?
            }
        }
        t.invoke(&id, None, &self.init, CallMode::Try)?;
        if !t.calls[0].success {
            return Ok(t.calls);
        }
        for step in &self.steps {
            if step.auth {
                t.mock_auth()?;
            } else {
                t.enforce_auth(vec![])?;
            }
            t.h.with_mut_ledger_info(|li| {
                li.sequence_number = step.ledger;
                li.timestamp = step.ledger as u64 * 5;
            })
            .map_err(err)?;
            t.invoke(&id, Some(&step.name), &step.args, CallMode::Try)?;
        }
        Ok(t.calls)
    }
    fn check(
        &self,
        s: &Suite,
        p: &Program,
        reference: Option<&Program>,
        e: &mut Evidence,
    ) -> CheckResult<bool> {
        let calls = self.execute(s, p)?;
        let deployed = calls[0].success;
        if let Some(mode) = self.adversary {
            *e.adversaries.entry(mode.into()).or_default() += 1;
        }
        e.sequences += 1;
        e.generated += calls.len() - 1;
        observe(p, &calls, e)?;
        if let Some(other) = reference {
            let trace = self
                .execute(s, other)
                .map_err(|msg| format!("reference execution: {msg}"))?;
            let same_length = calls.len() == trace.len();
            for (i, (a, b)) in calls.into_iter().zip(trace).enumerate() {
                if let Some(field) = mismatch(&a, &b) {
                    let mut message =
                        format!("differential mismatch: {} at step {i}: {field}", a.name);
                    if matches!(field, "success" | "outcome") {
                        message += &format!(
                            " {} vs {}",
                            format_scval(&a.outcome),
                            format_scval(&b.outcome)
                        );
                    }
                    return Err(Failure::new(
                        FailureId::Differential(Box::new(Difference {
                            step: i,
                            field,
                            candidate: a,
                            reference: b,
                        })),
                        message,
                    ));
                }
                e.comparisons += 1;
            }
            if !same_length {
                return Err(Failure::new(
                    FailureId::TraceLength,
                    "differential mismatch: trace length".into(),
                ));
            }
        }
        Ok(deployed)
    }
    fn minimize(&self, s: &Suite, reference: Option<&Program>, failure: &mut Failure) -> Self {
        let mut same = |seq: &Self| {
            let mut evidence = Evidence {
                hash: digest(&s.program.wasm),
                ..Default::default()
            };
            failure.accept(|| seq.check(s, &s.program, reference, &mut evidence))
        };
        let mut best = self.clone();
        for i in (0..self.steps.len()).rev() {
            let mut candidate = best.clone();
            candidate.steps.remove(i);
            if same(&candidate) {
                best = candidate
            }
        }
        let mut simplified = best.clone();
        for step in &mut simplified.steps {
            step.ledger = 1;
        }
        simplified.adversary = None;
        if same(&simplified) {
            best = simplified;
        }
        let schema = &s.program.schema;
        // Simplify the deployment last, after removing unnecessary calls.
        for i in 0..=best.steps.len() {
            let name = best.steps.get(i).map_or("__constructor", |step| &step.name);
            let Some(f) = schema.functions.iter().find(|f| f.name == name) else {
                continue;
            };
            let Ok(simple) = Seed::simplest_args(schema, &f.params) else {
                continue;
            };
            for (j, x) in simple.into_iter().enumerate() {
                let mut candidate = best.clone();
                let args = candidate
                    .steps
                    .get_mut(i)
                    .map_or(&mut candidate.init, |s| &mut s.args);
                if x != args[j] && values::no_larger(&x, &args[j]) {
                    args[j] = x;
                    if same(&candidate) {
                        best = candidate;
                    }
                }
            }
        }
        best
    }
}

fn replay_observations(
    schema: &crate::ir::Contract,
    text: &mut String,
    call: Option<&str>,
    reference: &trace::Call,
    difference: Option<&Difference>,
) -> Result<()> {
    let mut assertion = |expr: &str, field: &str| -> Result<()> {
        let project = |c: &trace::Call| match field {
            "outcome" => Ok(c.outcome.clone()),
            "auth" => auths(&c.auth, None)?.value(),
            "events" => vector(c.events.clone()),
            _ => c.observed(field),
        };
        let expected = project(reference)?;
        let value = values::literal(&expected);
        // A change of integer tags must fail the assertion, even inside
        // an event, authorization tree or ledger entry.
        if let Some(d) = difference
            && d.field == field
            && Binding::from(project(&d.candidate)?)
                .compatible_tags(expected.into(), schema)
                .is_err()
        {
            *text += &format!("    assert env::same_value({expr}, {value})\n");
        } else {
            *text += &format!("    assert {expr} == {value}\n");
        }
        Ok(())
    };
    if let Some(expr) = call {
        assertion(expr, "outcome")?;
    }
    // Keep the original mismatch ahead of any later differences. Only include
    // a ledger snapshot when that field is needed to reproduce the failure.
    if let Some(&Difference { field, .. }) = difference
        && !matches!(field, "outcome" | "auth" | "events")
    {
        assertion(&format!("env::observed('{field}')"), field)?;
    }
    assertion("auths", "auth")?;
    assertion("events", "events")
}

pub(super) fn run(
    s: &Suite,
    mode: Mode,
    reference: Option<&Program>,
    e: &mut Evidence,
) -> Result<Vec<Sequence>> {
    let c = &s.program.schema;
    let mut corpus: Vec<Sequence> = vec![];
    let mut interesting: Vec<usize> = vec![];
    let params = c
        .functions
        .iter()
        .find(|f| f.name == "__constructor")
        .map_or(&[][..], |f| &f.params);
    let seed = e.seed;
    let ctor = |row| Seed::new(seed, row, "constructor").args(c, params);
    let mut witnesses = std::mem::take(&mut e.witnesses);
    // An example may depend on a different ledger or mocks. Try it once in
    // the generated environment, then sample nonempty, zero and other inputs.
    let mut constructors = witnesses
        .remove("__constructor")
        .into_iter()
        .map(Ok)
        .chain([1, 0].into_iter().chain(2..).map(ctor));
    let mut initial: Option<Vec<ScVal>> = None;
    let mut methods = vec![];
    for f in c
        .functions
        .iter()
        .filter(|f| f.public && f.name != "__constructor")
    {
        match Seed::new(seed, 1, "probe").args(c, &f.params) {
            Ok(_) => methods.push(f),
            Err(msg) => {
                e.unsupported.insert(f.name.clone(), msg);
            }
        }
    }
    let has_remote = !c.interfaces.is_empty();
    let rows = if mode == Mode::Quick {
        e.cases.min(BOUNDARIES)
    } else {
        e.cases
    };
    // Cover each method and boundary before scheduling randomized sequences.
    for row in 0..rows {
        let adversary = if has_remote && mode != Mode::Quick {
            [
                None,
                Some("noop"),
                Some("reject"),
                Some("malformed"),
                Some("trap"),
                None,
            ][row % 6]
        } else {
            None
        };
        let sequence = Seed::new(seed, row, "sequence").with_adversary(adversary.is_some());
        let boundary = row < BOUNDARIES;
        let mut steps = vec![];
        let mut ledger = 1;
        let width = if boundary {
            methods.len()
        } else if methods.is_empty() {
            0
        } else {
            mode.random_steps()
        };
        for j in 0..width {
            let random = sequence.child("schedule", j).bits();
            let f = if boundary {
                methods[j]
            } else {
                methods[u16::from_be_bytes([random[0], random[5]]) as usize % methods.len()]
            };
            let args = if !boundary
                && random[1].is_multiple_of(4)
                && let Some(args) = witnesses.get(&f.name)
            {
                args.clone()
            } else {
                match sequence.child("step", j).args(c, &f.params) {
                    Ok(args) => args,
                    Err(msg) => {
                        e.unsupported.insert(f.name.clone(), msg);
                        continue;
                    }
                }
            };
            if !boundary && random[2].is_multiple_of(4) {
                ledger += u32::from(random[3]) + 1
            }
            steps.push(Action {
                name: f.name.clone(),
                args,
                auth: if boundary {
                    row != 5
                } else {
                    !random[4].is_multiple_of(4)
                },
                ledger,
            });
        }
        let init = match &initial {
            Some(args) if !boundary && row % 4 == 0 => ctor(row).unwrap_or_else(|_| args.clone()),
            Some(args) => args.clone(),
            None => match constructors.next().unwrap() {
                Ok(args) => args,
                Err(msg) if reference.is_some() => {
                    return Err(format!(
                        "cannot compare reference without deployment inputs: {msg}"
                    ));
                }
                Err(msg) => {
                    e.unsupported.insert("__constructor".into(), msg);
                    return Ok(corpus);
                }
            },
        };
        // Reuse a prefix of a history that exposed a new success or rejection.
        // Keep a fresh suffix and occasionally change the last authorization.
        let mut seq = Sequence {
            steps,
            init,
            adversary,
        };
        let reused = !boundary && row % 2 == 1 && !interesting.is_empty() && seq.steps.len() > 1;
        if reused {
            let random = Seed::new(seed, row, "feedback").bits();
            let prefix = &corpus[interesting[random[0] as usize % interesting.len()]].steps;
            let count = 1 + random[1] as usize % prefix.len().min(seq.steps.len() - 1);
            seq.steps[..count].clone_from_slice(&prefix[..count]);
            if random[2].is_multiple_of(2) {
                seq.steps[count - 1].auth ^= true;
            }
            let base = seq.steps[count - 1].ledger;
            for step in &mut seq.steps[count..] {
                step.ledger = step.ledger.saturating_add(base - 1);
            }
        }
        let outcomes = |e: &Evidence| {
            e.coverage
                .values()
                .map(|c| c.failures.len() + usize::from(c.success > 0))
                .sum::<usize>()
        };
        let prior = outcomes(e);
        let before = e.generated;
        let result = seq.check(s, &s.program, reference, e);
        // A rejected deployment leaves its entire method schedule unexecuted.
        let ran_methods = e.generated > before;
        if reused && ran_methods {
            e.feedback_rows += 1;
        }
        if let Err(mut failure) = result {
            // A setup error (including a failed reference upload) provides no
            // failing observation for a generated test to reproduce.
            if failure.id.is_none() {
                return Err(failure.message);
            }
            let minimal = seq.minimize(s, reference, &mut failure);
            // Reference assertions could mask a native claim violation during replay.
            let replay = match (&failure.id, reference) {
                (Some(FailureId::Differential(difference)), Some(p)) => {
                    minimal.differential_replay(s, p, difference)
                }
                (Some(FailureId::TraceLength), _) => Err("no matching reference step".into()),
                _ => minimal.replay(c, &[], None),
            };
            match replay {
                Ok(test) => e.replay = Some(test),
                Err(reason) => {
                    let history = minimal.replay(c, &[], None)?;
                    e.reference_history = Some(format!(
                        "// Input history only; requires --reference.\n{history}"
                    ));
                    failure.message +=
                        &format!("\nMinimized history requires the reference ({reason}).");
                }
            }
            return Err(failure.message);
        }
        if initial.is_none() && matches!(result, Ok(true)) {
            initial = Some(seq.init.clone());
        }
        // Only deep mode replays the full corpus on mutations. Other histories
        // are useful only as prefixes for later randomized sequences.
        let feedback = mode != Mode::Quick && ran_methods && outcomes(e) > prior;
        if feedback {
            interesting.push(corpus.len());
        }
        if feedback || mode == Mode::Deep {
            corpus.push(seq);
        }
    }
    if reference.is_some() && e.generated == 0 {
        return Err("no differential method calls executed".into());
    }
    Ok(corpus)
}

pub(super) fn replay(s: &Suite, p: &Program, corpus: &[Sequence], e: &mut Evidence) -> Result<()> {
    for seq in corpus {
        // All authored examples have run. Only a native condition can take
        // precedence over the first inferred failure now.
        if e.inferred_failure().is_some() && !p.checks.has_native() {
            break;
        }
        seq.check(s, p, None, e)
            .map_err(|failure| failure.message)?;
    }
    Ok(())
}

#[test]
fn examples_retain_the_first_success_per_method() {
    let root = Path::new(".");
    let input = syntax::SuiteSource::inline(
        r#"contract Example {
            pub fn first(n: u32) -> u32 { return n }
            pub fn last(n: u32) -> u32 { return n }
        }
        fixture extra { pub fn helper() {} }
        test "fixture" with extra { assert helper() == unit }
        test "repeated" {
            for i in 33 { assert first(i) == i }
            assert last(42) == 42
        }"#
        .into(),
    );
    let ast = input.parse(root).unwrap();
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ()).unwrap();
    let mut e = Evidence::default();
    suite.examples(&mut e, None).unwrap();
    assert_eq!(e.witnesses.len(), 3);
    assert!(e.witnesses["__constructor"].is_empty());
    assert_eq!(e.witnesses["first"], [ScVal::U32(0)]);
    assert_eq!(e.witnesses["last"], [ScVal::U32(42)]);
}

#[test]
fn mutation_corpus_keeps_each_deployment_attempt_and_reuses_the_first_success() {
    let root = Path::new(".");
    let input = syntax::SuiteSource::inline(
        "contract Example {
            errors { Bad = 1 }
            init(n: u32) { check n == 4294967295 else Bad }
            pub fn ping() {}
        }"
        .into(),
    );
    let ast = input.parse(root).unwrap();
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ()).unwrap();
    let evidence = || Evidence {
        hash: digest(&suite.program.wasm),
        cases: 4,
        ..Default::default()
    };
    let mut e = evidence();
    let corpus = run(&suite, Mode::Deep, None, &mut e).unwrap();
    assert_eq!(corpus.len(), 4);
    for (seq, n) in corpus.iter().zip([1, 0, u32::MAX, u32::MAX]) {
        assert_eq!(seq.init, [ScVal::U32(n)]);
    }
    let mut replayed = evidence();
    replay(&suite, &suite.program, &corpus, &mut replayed).unwrap();
    assert_eq!((replayed.sequences, replayed.generated), (4, 2));
}

#[test]
fn rejected_deployments_have_no_method_prefix_to_reuse() {
    let root = Path::new(".");
    let input = syntax::SuiteSource::inline(
        "contract Example { init(x: u32) { check false else trap } pub fn ping() {} }".into(),
    );
    let ast = input.parse(root).unwrap();
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ()).unwrap();
    for (mode, retained) in [(Mode::Default, 0), (Mode::Deep, 10)] {
        let mut e = Evidence {
            hash: digest(&suite.program.wasm),
            cases: 10,
            ..Default::default()
        };
        let corpus = run(&suite, mode, None, &mut e).unwrap();
        assert_eq!((e.sequences, e.generated, e.feedback_rows), (10, 0, 0));
        assert_eq!(corpus.len(), retained);
    }
}

#[test]
fn only_mutations_retain_every_history() {
    let root = Path::new(".");
    let input = syntax::SuiteSource::inline("contract Example { pub fn ping() {} }".into());
    let ast = input.parse(root).unwrap();
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ()).unwrap();
    for (mode, retained, feedback) in [
        (Mode::Quick, 0, 0),
        (Mode::Default, 1, 2),
        (Mode::Deep, 10, 2),
    ] {
        let mut e = Evidence {
            hash: digest(&suite.program.wasm),
            cases: 10,
            ..Default::default()
        };
        let corpus = run(&suite, mode, None, &mut e).unwrap();
        assert_eq!(e.generated, BOUNDARIES + 4 * mode.random_steps());
        assert_eq!(e.feedback_rows, feedback);
        assert_eq!(corpus.len(), retained);
    }
}

#[test]
fn seeded_history_reuses_a_prefix_and_replays_the_minimized_failure() {
    let source = "contract Example {
        instance started: u32
        pub fn start() { write started = ledger_sequence }
        pub fn elapsed() -> u32 { return ledger_sequence - (read started ?? ledger_sequence) }
        pub fn idle() {}
        spec { elapsed() { ensures result == 0 } }
    }";
    let root = Path::new(".");
    let input = syntax::SuiteSource::new(source.into(), None);
    let ast = input.parse(root).unwrap();
    let (suite, _, ()) = Suite::compile(root, &input, ast, &Default::default(), |_, _| ()).unwrap();
    let generate = || {
        let mut evidence = Evidence {
            hash: digest(&suite.program.wasm),
            seed: 50502,
            cases: 8,
            ..Default::default()
        };
        let error = run(&suite, Mode::Default, None, &mut evidence)
            .err()
            .unwrap();
        assert!(error.contains("violated ensures result == 0"), "{error}");
        assert_eq!(evidence.sequences, 8);
        assert_eq!(evidence.generated, 6 * 3 + 2 * 5);
        assert_eq!(evidence.feedback_rows, 1);
        evidence.replay.unwrap()
    };
    // The eighth history replaces two idle calls with start and elapsed.
    // Shrinking keeps just the start and the later elapsed after a ledger jump.
    let test = generate();
    assert_eq!(test, generate());
    assert_eq!(test.matches("env::try_call(").count(), 2, "{test}");
    assert!(test.contains("env::ledger(1, 5u64)"), "{test}");
    assert!(test.contains("env::ledger(257, 1285u64)"), "{test}");
    let error = crate::run_tests(&format!("{source}\n{test}")).unwrap_err();
    assert!(error.contains("violated ensures result == 0"), "{error}");
}
