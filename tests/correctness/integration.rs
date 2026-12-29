//! Three executions per scenario: Soro, the SDK 30 rebuild and the published release.
use super::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::LazyLock,
};
use xdr::{Limits, WriteXdr};

#[derive(serde::Deserialize)]
struct Scenario {
    histories: BTreeMap<String, String>,
    calls: Vec<(String, String, bool, String)>,
}

static SCENARIOS: LazyLock<BTreeMap<String, Scenario>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../conformance/integration.json")).unwrap()
});

fn roles(profile: &str) -> [&str; 3] {
    let release = match profile {
        "reference" => "upstream",
        "first" => "upstream-first",
        "second" => "upstream-second",
        _ => panic!("unknown integration profile: {profile}"),
    };
    ["soro", profile, release]
}

fn args(step: &Step) -> &ScVal {
    step.physical_args.as_ref().unwrap_or(&step.input.args)
}

// Include targets of read-only calls that leave no ledger or authorization trace.
fn scenario_digest(steps: &[Step]) -> String {
    let mut hash = Sha256::new();
    for step in steps {
        let input = &step.input;
        hash.update(input.ledger.to_be_bytes());
        hash.update(input.timestamp.to_be_bytes());
        hash.update(input.target.to_xdr(Limits::none()).unwrap());
        hash.update((input.method.len() as u32).to_be_bytes());
        hash.update(input.method);
        hash.update(args(step).to_xdr(Limits::none()).unwrap());
        hash.update([u8::from(step.trace.result.is_ok())]);
        hash.update(match &step.trace.result {
            Ok(value) => value.to_xdr(Limits::none()).unwrap(),
            Err(error) => error.to_xdr(Limits::none()).unwrap(),
        });
    }
    hex::encode(hash.finalize())
}

fn encoded(value: &impl WriteXdr) -> String {
    value.to_xdr_base64(Limits::none()).unwrap()
}

fn outcome(step: &Step) -> String {
    match &step.trace.result {
        Ok(value) => encoded(value),
        Err(error) => encoded(error),
    }
}

fn state(ledger: &LedgerState) -> Vec<(String, String, Option<u32>)> {
    ledger
        .iter()
        .map(|(key, entry, ttl)| (encoded(key), encoded(entry), *ttl))
        .collect()
}

fn observation(role: &str, step: &Step) -> Value {
    let trace = &step.trace;
    let auth: Vec<Vec<_>> = trace
        .auth
        .iter()
        .map(|frame| {
            frame
                .iter()
                .map(|(signer, invocation)| (encoded(signer), encoded(invocation)))
                .collect()
        })
        .collect();
    let events: Vec<_> = trace
        .events
        .iter()
        .map(|(event, failed)| (encoded(event), failed))
        .collect();
    json!({
        "role": role, "implementation": step.implementation.to_string(), "protocol": step.protocol,
        "ledger": step.input.ledger, "timestamp": step.input.timestamp, "target": encoded(&step.input.target),
        "method": step.input.method, "args": encoded(args(step)),
        "ok": trace.result.is_ok(), "outcome": outcome(step), "auth": auth, "events": events,
        "before": state(&step.before), "after": state(&trace.ledger), "rollback": step.rollback,
        "costs": step.costs,
    })
}

// Each execution owns its host. A missing artifact, rejected deployment or
// unusable child address stops that host alone. Retain the completed prefix.
fn executions(
    case: &str,
    profile: &str,
    failures: &mut Vec<String>,
    mut run: impl FnMut(&str, &mut Vec<Step>),
) -> [Vec<Step>; 3] {
    roles(profile).map(|role| {
        let mut log = vec![];
        if catch_unwind(AssertUnwindSafe(|| run(role, &mut log))).is_err() {
            failures.push(format!(
                "{case} {profile}: {role} stopped after {} calls",
                log.len()
            ));
        }
        log
    })
}

#[test]
fn stopped_host_preserves_observations_and_runs_other_builds() {
    let wasm = soro::compile(
        "contract C { errors { Bad = 1 } init(ok: bool) { check ok else Bad } pub fn ping() {} }",
    )
    .unwrap();
    let mut failures = vec![];
    let logs = executions("sample", "first", &mut failures, |role, log| {
        let e = env();
        let id = Step::register(&e, log, &wasm, (true,));
        Step::register(&e, log, &wasm, (role != "first",));
        log.push(Step::invoke(&e, &id, "ping", soroban_sdk::vec![&e]));
    });
    assert_eq!(logs.each_ref().map(Vec::len), [3, 1, 3]);
    assert_eq!(failures, ["sample first: first stopped after 1 calls"]);
}

pub(super) fn replay(
    case: &str,
    profile: &str,
    failures: &mut Vec<String>,
    run: impl FnMut(&str, &mut Vec<Step>),
) -> [Vec<Step>; 3] {
    let start = failures.len();
    let logs = executions(case, profile, failures, run);
    let expected = &SCENARIOS[case];
    let suite = case.split(['/', '_']).next().unwrap();
    let pins: Value = serde_json::from_str(include_str!("../../conformance/pins.json")).unwrap();
    let limits = InvocationResourceLimits::mainnet();
    let roles = roles(profile);
    for (role, log) in roles.into_iter().zip(&logs) {
        let key = if role == "soro" && !expected.histories.contains_key(role) {
            "reference"
        } else {
            role
        };
        if log.len() != expected.calls.len() || scenario_digest(log) != expected.histories[key] {
            failures.push(format!(
                "{case} {role}: unexpected invocation history ({} calls)",
                log.len()
            ));
        }
    }
    let scenario_errors = start..failures.len();
    let release_protocol = if suite == "soroswap" { 20 } else { 22 };
    for (i, (module, method, ok, result)) in expected.calls.iter().enumerate() {
        let label = format!("{case} #{i} {method}");
        let steps = logs.each_ref().map(|log| log.get(i));
        let start = failures.len();
        let mut release_excess = vec![];
        for ((role, step), protocol) in roles.into_iter().zip(steps).zip([30, 30, release_protocol])
        {
            let Some(step) = step else { continue };
            if step.protocol != protocol || step.input.method != method {
                failures.push(format!(
                    "{label}: {role} unexpected WASM protocol or method"
                ));
            }
            if step.trace.result.is_ok() != *ok || outcome(step) != *result {
                failures.push(format!(
                    "{label}: {role} unexpected result {:?}",
                    step.trace.result
                ));
            }
            if step.rollback != step.trace.result.is_err() {
                failures.push(format!("{label}: {role} rollback mismatch"));
            }
            let Some(local) = steps[0] else { continue };
            if role == "soro" {
                continue;
            }
            for (field, matches) in [
                ("input", step.input == local.input),
                ("initial ledger", step.before == local.before),
                ("final ledger", step.trace.ledger == local.trace.ledger),
                ("auth", step.trace.auth == local.trace.auth),
                ("events", step.trace.events == local.trace.events),
            ] {
                if !matches {
                    failures.push(format!("{label}: {role} {field} mismatch"));
                }
            }
            // SDK 30 supplies every ceiling. Also enforce the original release's
            // costs for calls it dispatches (PARITY.md, 27 December).
            for (j, (a, b)) in local.costs.into_iter().zip(step.costs).enumerate() {
                if a <= b {
                    continue;
                }
                let message = format!("{label} cost[{j}]: {a} > {b} ({role})");
                if role == roles[2] {
                    release_excess.push(j);
                    if protocol < 22 && method == "__constructor" {
                        eprintln!("pre-constructor release: {message}");
                        continue;
                    }
                }
                failures.push(message);
            }
        }
        if std::env::var_os("SORO_INTEGRATION_EVIDENCE").is_some() {
            // These are the host's local findings. The journal reader also
            // checks the independent per-operation pins before issuing a verdict.
            let [local, sdk, release] =
                std::array::from_fn(|j| steps[j].map(|s| observation(roles[j], s)));
            benchmark::record(
                "integration",
                json!({
                    "suite": suite, "scenario": case, "profile": profile, "ordinal": i, "module": module,
                    "revision": pins["repos"][suite][1], "host": soroban_env_host::VERSION.pkg,
                    "protocol": soro::PROTOCOL, "limits": [limits.instructions, limits.mem_bytes],
                    "method": method, "expected": [ok, result],
                    "soro": local, "sdk": sdk, "release": release, "release_excess": release_excess,
                    "host_errors": &failures[start..],
                    "scenario_errors": if i == 0 { &failures[scenario_errors.clone()] } else { &[] },
                }),
            );
        }
    }
    logs
}
