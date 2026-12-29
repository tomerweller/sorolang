//! Three executions per scenario: Soro, the SDK 30 rebuild and the published release.
use super::*;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, sync::LazyLock};
use xdr::{Limits, WriteXdr};

#[derive(serde::Deserialize)]
struct Scenario {
    histories: BTreeMap<String, String>,
    calls: Vec<(String, String, bool, String)>,
}

static SCENARIOS: LazyLock<BTreeMap<String, Scenario>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../conformance/integration.json")).unwrap()
});

pub(super) fn roles(profile: &str) -> [&str; 3] {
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

pub(super) fn compare(case: &str, profile: &str, logs: [Vec<Step>; 3], failures: &mut Vec<String>) {
    let expected = &SCENARIOS[case];
    let suite = case.split(['/', '_']).next().unwrap();
    let pins: Value = serde_json::from_str(include_str!("../../conformance/pins.json")).unwrap();
    let limits = InvocationResourceLimits::mainnet();
    let roles = roles(profile);
    let mut complete = true;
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
            complete = false;
        }
    }
    for (i, (module, method, ok, result)) in expected.calls.iter().enumerate() {
        let label = format!("{case} #{i} {method}");
        let [Some(local), Some(sdk), Some(release)] = logs.each_ref().map(|log| log.get(i)) else {
            continue;
        };
        let steps = [local, sdk, release];
        let start = failures.len();
        let release_protocol = if suite == "soroswap" { 20 } else { 22 };
        if [local.protocol, sdk.protocol, release.protocol] != [30, 30, release_protocol] {
            failures.push(format!("{label}: unexpected WASM protocol"));
        }
        for (role, step) in roles.into_iter().zip(steps) {
            for (field, matches) in [
                (
                    "input",
                    step.input == local.input && step.input.method == method,
                ),
                (
                    "result",
                    step.trace.result.is_ok() == *ok && outcome(step) == *result,
                ),
                ("initial ledger", step.before == local.before),
                ("final ledger", step.trace.ledger == local.trace.ledger),
                ("auth", step.trace.auth == local.trace.auth),
                ("events", step.trace.events == local.trace.events),
                ("rollback", step.rollback == step.trace.result.is_err()),
            ] {
                if !matches {
                    failures.push(format!("{label}: {role} {field} mismatch"));
                }
            }
        }
        // SDK 30 supplies every performance ceiling (PARITY.md, 27 December).
        // Also enforce the original release's costs for calls it dispatches.
        let excess = |other: &Step| {
            (0..local.costs.len())
                .filter(|&j| local.costs[j] > other.costs[j])
                .collect::<Vec<_>>()
        };
        let mut check = |role: &str, other: &Step, fields: &[usize]| {
            for &j in fields {
                failures.push(format!(
                    "{label} cost[{j}]: {} > {} ({role})",
                    local.costs[j], other.costs[j]
                ));
            }
        };
        check(profile, sdk, &excess(sdk));
        let release_excess = excess(release);
        if release_protocol >= 22 || method != "__constructor" {
            check(roles[2], release, &release_excess);
        } else if !release_excess.is_empty() {
            eprintln!("{label} pre-constructor release: higher Soro counters {release_excess:?}");
        }
        if std::env::var_os("SORO_INTEGRATION_EVIDENCE").is_some() {
            let matched = complete && start == failures.len();
            benchmark::record(
                "integration",
                json!({
                    "suite": suite, "scenario": case, "profile": profile, "ordinal": i, "module": module,
                    "revision": pins["repos"][suite][1], "host": soroban_env_host::VERSION.pkg,
                    "protocol": soro::PROTOCOL, "limits": [limits.instructions, limits.mem_bytes],
                    "method": method, "expected": [ok, result],
                    "soro": observation(roles[0], local), "sdk": observation(roles[1], sdk),
                    "release": observation(roles[2], release), "release_excess": release_excess,
                    "disposition": if matched { "EXACT" } else { "MISMATCH" },
                }),
            );
        }
    }
}
