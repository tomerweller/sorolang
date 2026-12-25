//! Independent stock-host evidence for the explicitly reviewed Stellar cases.
//! Keep these calls out of the exact-parity totals.
use super::*;
use serde_json::json;
use std::{fs::File, io::Write};

// Each ignored test owns one fresh file, including on a partial or failed run.
pub(super) fn journal(name: &str) -> File {
    let dir = std::env::var_os("SORO_STOCK_EVIDENCE").expect("stock evidence directory");
    File::create_new(Path::new(&dir).join(format!("{name}.jsonl"))).unwrap()
}

fn digest(value: &impl WriteXdr) -> String {
    abi::sha256(&value.to_xdr(Limits::none()).unwrap())
}

fn observation(call: &Call) -> serde_json::Value {
    let code = call
        .implementation
        .as_ref()
        .expect("missing implementation");
    let resources = call.resources.as_ref().expect("missing stock meter");
    assert_eq!(
        (call.cpu, call.memory),
        (resources.instructions, resources.mem_bytes)
    );
    assert!(call.upgrade.is_none() && call.events.is_empty());
    assert_eq!(call.code, call.before_code);
    if !call.success || call.name == "__check_auth" {
        assert_eq!(call.before, call.storage);
    }
    json!({
        "sha256": code.to_string(), "success": call.success,
        "outcome": format!("{:?}",call.outcome), "costs": costs(resources),
        "effects": {
            "ledger": call.ledger, "target": digest(&call.id),
            "auth": call.auth.iter().map(|(who, inv)| [digest(who),digest(inv)]).collect::<Vec<_>>(),
            "events": [], "upgrade": null,
            "before": state(&call.before), "after": state(&call.storage),
            "code_ttl": call.code[&None], "rollback": !call.success,
        }
    })
}

fn state(data: &Storage) -> Vec<(String, String, Option<u32>)> {
    data.iter()
        .map(|(k, (v, t))| (digest(k), digest(v), *t))
        .collect()
}

pub(super) fn emit(file: &mut File, suite: &str, case: &str, ordinal: usize, x: &Call, y: &Call) {
    assert_eq!(
        (&x.id, x.deployment, &x.name, &x.args, x.ledger),
        (&y.id, y.deployment, &y.name, &y.args, y.ledger)
    );
    assert_eq!(x.code, y.code);
    assert_eq!(x.code.len(), 1);
    let record = json!({
        "version":1, "kind":"call", "suite":suite,
        "case":case, "ordinal":ordinal, "operation":x.name,
        "input":digest(&vector(x.args.clone()).unwrap()),
        "soro":observation(x), "sdk":observation(y),
    });
    writeln!(file, "{record}").unwrap();
}

// Evaluate the same companion fixture on each host. Capture the unmodified
// result (including successful calls) before checking either side's oracle.
fn run(wasm: &[u8], root: &Path, schema: &crate::ir::Contract, checks: &[Expr]) -> Vec<Call> {
    let mut test = Test::new(wasm, schema, root, 30).unwrap();
    test.paired_meter = true;
    for step in checks {
        if step.op != "assert" {
            assert!(
                step.op.starts_with("let:")
                    || matches!(step.args[0].op.as_str(), "mock auth" | helper::reset)
            );
            test.step(step).unwrap();
            continue;
        }
        let mut call = &step.args[0].args[0];
        if call.op == helper::fails {
            call = &call.args[0];
        }
        let method = match call.op.as_str() {
            helper::init => None,
            "@add_limit" | "@__check_auth" => Some(&call.op[1..]),
            other => panic!("unexpected security operation {other}"),
        };
        let args = call
            .args
            .iter()
            .map(|arg| test.eval(arg, false).unwrap())
            .collect::<Vec<_>>();
        test.invoke(&test.current.clone(), method, &args, CallMode::Try)
            .unwrap();
    }
    test.verify_mocks().unwrap();
    test.calls
}

#[test]
#[ignore = "requires pinned Stellar account WASM; run via conformance/security.py"]
fn account_security() {
    let root = Path::new("examples/soroban-examples/account");
    let (src, protocol) = suite_source(&root.join("account.soro")).unwrap();
    assert_eq!(protocol, 30);
    let (mut contract, _) = syntax::parse_suite(&src, root).unwrap();
    let tests = std::mem::take(&mut contract.tests);
    let program = compile_contract(contract, 30).unwrap();
    let sdk = std::fs::read("target/reference/matched/account/reference.wasm").unwrap();
    for wasm in [&program.wasm, &sdk] {
        assert_eq!(wasm_protocol(wasm), Ok(30));
    }
    abi::check("account", &program, &sdk, &abi::sha256(&sdk), root, 30).unwrap();
    let cases = tests
        .iter()
        .filter(|t| t.name.trim_matches('"').starts_with("local::"))
        .collect::<Vec<_>>();
    let names = cases
        .iter()
        .map(|t| t.name.trim_matches('"'))
        .collect::<Vec<_>>();
    assert_eq!(names.join(","), std::env::var("ACCOUNT_CASES").unwrap());
    let case = std::env::var("ACCOUNT_CASE").unwrap();
    let fixture = cases[names.iter().position(|&label| label == case).unwrap()];
    let mut file = journal(case.strip_prefix("local::").unwrap());
    assert!(fixture.fixture.is_none() && fixture.params.is_empty());
    let [a, b] =
        [&program.wasm, &sdk].map(|wasm| run(wasm, root, &program.schema, &fixture.checks));
    assert_eq!(a.len(), b.len());
    for (i, (x, y)) in a.iter().zip(&b).enumerate() {
        emit(&mut file, "account", &case, i, x, y);
    }
}
