//! Independent stock-host evidence for the explicitly reviewed Stellar cases.
//! Keep these calls out of the exact-parity totals.
use super::*;
use serde_json::json;
use std::{fs::File, io::Write};

// Each ignored test owns one fresh file, including on a partial or failed run.
pub(super) fn journal(name: &str) -> File {
    let dir = std::env::var_os("SORO_STOCK_EVIDENCE").expect("stock evidence directory");
    File::create_new(repo_path(dir).join(format!("{name}.jsonl"))).unwrap()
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
fn run(wasm: &[u8], root: &Path, schema: &ir::Contract, checks: &[Expr]) -> Vec<Call> {
    let mut test = Test::new(wasm, schema, root, 30).unwrap();
    test.paired_meter = true;
    for step in checks {
        let syntax::ExprKind::Assert(cond) = &step.kind else {
            assert!(
                matches!(&step.kind, syntax::ExprKind::TestLet { .. })
                    || matches!(
                        &step.kind,
                        syntax::ExprKind::Do(inner) | syntax::ExprKind::Discard(inner)
                            if matches!(&inner.kind, syntax::ExprKind::MockAuth)
                                || matches!(
                                    &inner.kind,
                                    syntax::ExprKind::NamespacedCall {
                                        ns: syntax::Namespace::Env,
                                        name,
                                        ..
                                    } if name == helper::reset
                                )
                    )
            );
            test.step(step).unwrap();
            continue;
        };
        let syntax::ExprKind::Binary { left, .. } = &cond.kind else {
            panic!("expected equality assertion");
        };
        let call = match &left.kind {
            syntax::ExprKind::NamespacedCall {
                ns: syntax::Namespace::Env,
                name,
                args,
            } if name == helper::fails => &args[0],
            _ => left.as_ref(),
        };
        let (method, raw_args) = match &call.kind {
            syntax::ExprKind::NamespacedCall {
                ns: syntax::Namespace::Env,
                name,
                args,
            } if name == helper::init => (None, args.as_slice()),
            syntax::ExprKind::Call { name, args, .. }
                if matches!(name.as_str(), "add_limit" | "__check_auth") =>
            {
                (Some(name.as_str()), args.as_slice())
            }
            other => panic!("unexpected security operation {other:?}"),
        };
        let args = raw_args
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
    let root = repo_path("examples/soroban-examples/account");
    let input = read_suite(&root.join("account.soro")).unwrap();
    assert_eq!(input.protocol, 30);
    let suite = input.parse(&root).unwrap();
    let program = compile_contract(suite.contract, 30).unwrap();
    let sdk = std::fs::read(repo_path("target/reference/matched/account/reference.wasm")).unwrap();
    for wasm in [&program.wasm, &sdk] {
        assert_eq!(wasm_protocol(wasm), Ok(30));
    }
    abi::check("account", &program, &sdk, &abi::sha256(&sdk), &root, 30).unwrap();
    let cases = suite
        .tests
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
        [&program.wasm, &sdk].map(|wasm| run(wasm, &root, &program.schema, &fixture.checks));
    assert_eq!(a.len(), b.len());
    for (i, (x, y)) in a.iter().zip(&b).enumerate() {
        emit(&mut file, "account", &case, i, x, y);
    }
}
