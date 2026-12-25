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

fn mismatch(a: &meter::Call, b: &meter::Call) -> Option<&'static str> {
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

impl Sequence {
    fn replay(&self, expected: &[meter::Call]) -> String {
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
            return text + "}\n";
        }
        text += &format!("    assert {init} == unit\n");
        if let Some(reference) = expected.first() {
            replay_effects(&mut text, reference, true);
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
                text += &format!(
                    "    assert {call} == {}\n",
                    values::literal(&reference.outcome)
                );
                replay_effects(&mut text, reference, a.auth);
            } else {
                text += &format!("    _ = {call}\n")
            }
        }
        text + "}\n"
    }
    fn execute(&self, s: &Suite, p: &Program) -> Result<Vec<meter::Call>> {
        let mut t = Test::new(&p.wasm, &p.schema, s.root, s.protocol)?;
        let id = t.current.clone();
        t.h.switch_to_recording_auth(false).map_err(err)?;
        if let Some(mode) = self.adversary {
            for i in 1..=4 {
                t.adversary(&values::addr(i), mode)?
            }
        }
        t.invoke(&id, None, &self.init, CallMode::Try)?;
        if !t.calls[0].success {
            return Ok(t.calls);
        }
        for step in &self.steps {
            if step.auth {
                t.h.switch_to_recording_auth(false)
            } else {
                t.h.set_authorization_entries(vec![])
            }
            .map_err(err)?;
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
    ) -> CheckResult<()> {
        let calls = self.execute(s, p)?;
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
            for (i, (a, b)) in calls.iter().zip(&trace).enumerate() {
                if let Some(field) = mismatch(a, b) {
                    let mut message =
                        format!("differential mismatch: {} at step {i}: {field}", a.name);
                    if matches!(field, "success" | "outcome") {
                        message += &format!(" {:?} vs {:?}", a.outcome, b.outcome);
                    }
                    return Err(Failure::new(
                        FailureId::Differential {
                            method: a.name.clone(),
                            field,
                            candidate_success: a.success,
                            reference_success: b.success,
                        },
                        message,
                    ));
                }
                e.comparisons += 1;
            }
            if calls.len() != trace.len() {
                return Err(Failure::new(
                    FailureId::TraceLength,
                    "differential mismatch: trace length".into(),
                ));
            }
        }
        Ok(())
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
        for i in 0..best.steps.len() {
            let f = s
                .program
                .schema
                .functions
                .iter()
                .find(|f| f.name == best.steps[i].name)
                .unwrap();
            if let Ok(simple) = values::args(&s.program.schema, &f.params, 0, 0) {
                for (j, x) in simple.into_iter().enumerate() {
                    let mut candidate = best.clone();
                    candidate.steps[i].args[j] = x;
                    if same(&candidate) {
                        best = candidate
                    }
                }
            }
        }
        best
    }
}

fn replay_effects(text: &mut String, reference: &meter::Call, auth: bool) {
    // Preserve the comparison order if both auth and events differ.
    if auth
        && let Ok(auth) = reference
            .auth
            .iter()
            .map(|(addr, inv)| vector(vec![ScVal::Address(addr.clone()), auth_tree(inv)?]))
            .collect::<Result<Vec<_>>>()
    {
        *text += &format!(
            "    assert auths == {}\n",
            values::literal(&vector(auth).unwrap())
        );
    }
    *text += &format!(
        "    assert events == {}\n",
        values::literal(&vector(reference.events.clone()).unwrap())
    );
}

pub(super) fn run(
    s: &Suite,
    options: &Options,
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
    let ctor = |row| values::args(c, params, seed, row);
    let Some(initial) = e
        .witnesses
        .iter()
        .find(|(n, _)| n == "__constructor")
        .map(|(_, a)| a.clone())
        .or_else(|| ctor(1).ok())
    else {
        e.unsupported.insert(
            "__constructor".into(),
            "cannot generate deployment inputs".into(),
        );
        if reference.is_some() {
            return Err("cannot compare reference without deployment inputs".into());
        }
        return Ok(corpus);
    };
    let mut methods = vec![];
    for f in c
        .functions
        .iter()
        .filter(|f| f.public && f.name != "__constructor")
    {
        match values::args(c, &f.params, e.seed, 1) {
            Ok(_) => methods.push(f),
            Err(msg) => {
                e.unsupported.insert(f.name.clone(), msg);
            }
        }
    }
    let has_remote = !c.interfaces.is_empty();
    let rows = if options.quick {
        e.cases.min(BOUNDARIES)
    } else {
        e.cases
    };
    let length = if options.deep {
        DEEP_STEPS
    } else if options.quick {
        1
    } else {
        DEFAULT_STEPS
    };
    // Cover each method and boundary before scheduling randomized sequences.
    for row in 0..rows {
        let boundary = row < BOUNDARIES;
        let mut steps = vec![];
        let mut ledger = 1;
        let width = if boundary {
            methods.len()
        } else if methods.is_empty() {
            0
        } else {
            length
        };
        for j in 0..width {
            let random = values::bits(seed, row, j);
            let f = if boundary {
                methods[j]
            } else {
                methods[u16::from_be_bytes([random[0], random[5]]) as usize % methods.len()]
            };
            let witness = e.witnesses.iter().find(|(n, _)| n == &f.name);
            let args = if !boundary
                && random[1].is_multiple_of(4)
                && let Some((_, args)) = witness
            {
                args.clone()
            } else {
                match values::args(c, &f.params, seed ^ j as u64, row) {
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
        let adversary = if has_remote && !options.quick {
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
        let init = if row >= BOUNDARIES && row % 4 == 0 {
            ctor(row).unwrap_or_else(|_| initial.clone())
        } else {
            initial.clone()
        };
        // Reuse a prefix of a history that exposed a new success or rejection.
        // Keep a fresh suffix and occasionally change the last authorization.
        let mut seq = Sequence {
            steps,
            init,
            adversary,
        };
        if !boundary && row % 2 == 1 && !interesting.is_empty() && seq.steps.len() > 1 {
            let random = values::bits(seed, row, 65535);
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
            e.feedback_rows += 1;
        }
        let outcomes = |e: &Evidence| {
            e.coverage
                .values()
                .map(|c| c.failures.len() + usize::from(c.success > 0))
                .sum::<usize>()
        };
        let prior = outcomes(e);
        if let Err(mut failure) = seq.check(s, &s.program, reference, e) {
            // A setup error (including a failed reference upload) provides no
            // failing observation for a generated test to reproduce.
            if failure.id.is_none() {
                return Err(failure.message);
            }
            let minimal = seq.minimize(s, reference, &mut failure);
            // Reference assertions could mask a native claim violation during replay.
            let expected = match (&failure.id, reference) {
                (Some(FailureId::Differential { .. } | FailureId::TraceLength), Some(p)) => {
                    minimal.execute(s, p)?
                }
                _ => vec![],
            };
            e.replay = Some(minimal.replay(&expected));
            return Err(failure.message);
        }
        if outcomes(e) > prior && !seq.steps.is_empty() {
            interesting.push(corpus.len());
        }
        corpus.push(seq);
    }
    if reference.is_some() && e.generated == 0 {
        return Err("no differential method calls executed".into());
    }
    Ok(corpus)
}

pub(super) fn replay(s: &Suite, p: &Program, corpus: &[Sequence], e: &mut Evidence) -> Result<()> {
    for seq in corpus {
        seq.check(s, p, None, e)
            .map_err(|failure| failure.message)?
    }
    Ok(())
}
