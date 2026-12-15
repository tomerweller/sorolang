use soro::{Source, certora::RuleKind};
use std::path::Path;
use std::process::Command;

fn bundle_for(path: &str, protocol: u32) -> soro::certora::Bundle {
    let p = Path::new(path);
    let src = std::fs::read_to_string(p).unwrap();
    Source::new(&src, p.parent().unwrap())
        .emit_certora(protocol)
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

#[test]
fn emits_validated_certora_bundles_for_locked_contracts() {
    let cases = [
        ("examples/counter/counter.soro", 30, 0, 1, 1),
        ("examples/tallies/tallies.soro", 30, 0, 2, 2),
        ("examples/swap/swap.soro", 30, 0, 1, 0),
        ("examples/upgrade/old_contract.soro", 30, 0, 3, 0),
        ("examples/mint_lock/mint_lock.soro", 30, 0, 3, 0),
        (
            "examples/openzeppelin/fungible_pausable/fungible_pausable.soro",
            28,
            9,
            8,
            10,
        ),
    ];
    for (path, proto, min_policies, min_methods, min_invs) in cases {
        let b = bundle_for(path, proto);
        let policies = b
            .rules
            .iter()
            .filter(|r| r.kind == RuleKind::Policy)
            .count();
        let methods = b
            .rules
            .iter()
            .filter(|r| r.kind == RuleKind::Method)
            .count();
        let invs = b
            .rules
            .iter()
            .filter(|r| r.kind == RuleKind::Invariant)
            .count();
        assert!(
            policies >= min_policies,
            "{path}: expected >= {min_policies} policy rules, got {policies}"
        );
        assert!(
            methods >= min_methods,
            "{path}: expected >= {min_methods} method rules, got {methods}"
        );
        assert!(
            invs >= min_invs,
            "{path}: expected >= {min_invs} invariant rules, got {invs}"
        );
    }
}

#[test]
fn guarantees_lock_captures_explicit_and_inferred_claims() {
    let src = r#"
    contract Vault {
        instance total: u32 key 'Total'
        pub fn add(n: u32) -> u32 {
            let next = read_or(total, 0) + n
            write total = next
            return next
        }
        spec {
            invariant read_or(total, 0) >= 0
            add(n) {
                ensures result == old(read_or(total, 0)) + n
            }
        }
    }"#;
    let source = Source::new(src, Path::new("."));
    let g = source.guarantees().unwrap();
    let lock = g.render_lock();
    assert!(lock.contains("invariant read_or(total, 0) >= 0 // explicit"));
    assert!(lock.contains("ensures result == (old(read_or(total, 0)) + n) // explicit"));
    assert!(lock.contains("// obligations: sha256:"));
    let bundle = source.emit_certora(30).unwrap();
    assert!(
        bundle
            .rules
            .iter()
            .any(|r| r.name == "__certora_method_add")
    );
    assert!(bundle.rules.iter().any(|r| r.name == "__certora_inv_0_add"));
}

/// Run the real local Certora Prover JAR (pointed to by `SORO_CERTORA_JAR`) on
/// compiler-generated WASM bundles for the locked contracts plus a negative control.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn certora_prover_discharges_generated_rules() {
    let jar = std::env::var("SORO_CERTORA_JAR").expect("set SORO_CERTORA_JAR");
    let root = std::env::temp_dir().join(format!("soro-certora-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();

    let run_bundle = |tag: &str, wasm: &[u8], expected: &[(&str, bool)]| {
        let dir = root.join(tag);
        std::fs::create_dir_all(&dir).unwrap();
        let wasm_path = dir.join("check.wasm");
        std::fs::write(&wasm_path, wasm).unwrap();
        let names = expected
            .iter()
            .map(|(n, _)| *n)
            .collect::<Vec<_>>()
            .join(",");
        let out = Command::new("java")
            .args([
                "-jar",
                &jar,
                wasm_path.to_str().unwrap(),
                "-smt_useBV",
                "-t",
                "45",
                "-rule",
                &names,
            ])
            .current_dir(&dir)
            .output()
            .expect("failed to invoke java");
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let report_path = std::fs::read_dir(&dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path().join("Reports/output.json")))
            .find(|p| p.exists())
            .unwrap_or_else(|| panic!("{tag}: missing Reports/output.json\n{combined}"));
        let report: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&report_path).unwrap()).unwrap();
        let rules_map = report["rules"]
            .as_object()
            .unwrap_or_else(|| panic!("{tag}: missing rules object in {report}"));
        for &(name, expect_violation) in expected {
            let want = if expect_violation { "FAIL" } else { "SUCCESS" };
            let got = rules_map.get(name).and_then(|v| v.as_str());
            assert_eq!(
                got,
                Some(want),
                "{tag}/{name}: expected {want}, got {got:?}\n{combined}"
            );
            println!("PASS {tag}/{name}: {want}");
        }
    };

    for (tag, path, proto) in [
        ("counter", "examples/counter/counter.soro", 30),
        ("tallies", "examples/tallies/tallies.soro", 30),
        ("swap", "examples/swap/swap.soro", 30),
        ("old", "examples/upgrade/old_contract.soro", 30),
        ("mint_lock", "examples/mint_lock/mint_lock.soro", 30),
        (
            "pausable",
            "examples/openzeppelin/fungible_pausable/fungible_pausable.soro",
            28,
        ),
    ] {
        let bundle = bundle_for(path, proto);
        println!(
            "=== {tag}: {} rules, {} skipped ===",
            bundle.rules.len(),
            bundle.skipped.len()
        );
        let expected: Vec<(&str, bool)> = bundle
            .rules
            .iter()
            .map(|r| (r.name.as_str(), r.expect_violation))
            .collect();
        run_bundle(tag, &bundle.wasm, &expected);
    }

    // Negative control 1: a deliberately false explicit spec MUST be Violated.
    let broken = r#"
    contract Broken {
        instance count: u32 key 'C'
        pub fn inc(n: u32) -> u32 {
            let next = read_or(count, 0) + n
            write count = next
            return next
        }
        spec {
            inc(n) {
                ensures result == old(read_or(count, 0)) + n + 1
            }
        }
    }"#;
    let bad_bundle = Source::new(broken, Path::new("."))
        .emit_certora(30)
        .unwrap();
    run_bundle(
        "broken",
        &bad_bundle.wasm,
        &[("__certora_method_inc", true)],
    );

    // Negative control 2: a broken invariant MUST be Violated.
    let bad_inv = r#"
    contract BadInv {
        instance bal: i32 key 'B'
        pub fn sub(n: i32) {
            write bal = read_or(bal, 0i32) - n
        }
        spec {
            invariant read_or(bal, 0i32) >= 0
        }
    }"#;
    let bad_inv_bundle = Source::new(bad_inv, Path::new("."))
        .emit_certora(30)
        .unwrap();
    run_bundle(
        "bad_inv",
        &bad_inv_bundle.wasm,
        &[("__certora_inv_0_sub", true)],
    );

    // Negative control 3: a missing authorization check MUST be Violated.
    let missing_auth = r#"
    contract MissingAuth {
        instance owner: Address key 'O'
        pub fn set_owner(next: Address) {
            write owner = next
        }
        spec {
            set_owner(next) {
                ensures authorized(old(owner))
            }
        }
    }"#;
    let missing_auth_bundle = Source::new(missing_auth, Path::new("."))
        .emit_certora(30)
        .unwrap();
    run_bundle(
        "missing_auth",
        &missing_auth_bundle.wasm,
        &[("__certora_method_set_owner", true)],
    );

    let _ = std::fs::remove_dir_all(&root);
}
