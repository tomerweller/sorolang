use sha2::{Digest, Sha256};
use soro::verification::{Deployment, MAX_CASES, Mode, Options, infer_lock, verify};
use soroban_env_common::xdr::*;
use std::{fs, path::PathBuf, process::Command};

struct Project(PathBuf);
impl Project {
    fn new(name: &str, source: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("soro-{name}-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("main.soro"), source).unwrap();
        Self(dir)
    }
    fn quick(&self, args: &[&str]) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&self.0)
            .args(["verify", "--quick"])
            .args(args)
            .output()
            .unwrap()
    }
    fn check(&self, args: &[&str], success: bool) -> serde_json::Value {
        let out = self.quick(args);
        assert_eq!(out.status.success(), success, "{out:?}");
        serde_json::from_slice(
            &fs::read(self.0.join("target/verification/Example/report.json")).unwrap(),
        )
        .unwrap()
    }
    fn verify_error(&self) -> String {
        let output = self.quick(&[]);
        assert!(!output.status.success());
        String::from_utf8(output.stderr).unwrap().trim().to_owned()
    }
    fn replay(&self, src: &str) -> String {
        let test = fs::read_to_string(
            self.0
                .join("target/verification/Example/counterexample.test.soro"),
        )
        .unwrap();
        soro::run_tests(&format!("{src}\n{test}")).unwrap_err()
    }
}
impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const ID: &str = "contract Example { pub fn value(n: u32) -> u32 { return n } }";

#[test]
fn direct_try_requires_a_public_method_but_symbol_calls_remain_dynamic() {
    let source = r#"contract Example {
        errors { Bad = 1 }
        fn hidden() {}
        pub fn ping() { hidden() }
        pub fn reject() { check false else Bad }
    }"#;
    let project = Project::new("direct-try", source);
    let path = project.0.join("main.soro");
    let tests = path.with_extension("test.soro");
    for name in ["pign", "hidden", "reset"] {
        fs::write(
            &tests,
            format!(r#"test "case" {{ assert try {name}() != unit }}"#),
        )
        .unwrap();
        let error = soro::run_test_file(&path).unwrap_err();
        assert!(
            error.contains(&format!("unknown public method `{name}`")),
            "{error}"
        );
        assert_eq!(project.check(&["--cases", "1"], false)["errors"][0], error);
    }
    fs::write(
        &tests,
        r#"test "case" {
        assert try ping() == unit
        assert try reject() == error(Bad)
        assert try_call('pign') != unit
        assert env::try_call('hidden') != unit
    }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 1);
    assert_eq!(
        project.check(&["--cases", "1"], true)["runs"]["examples"],
        1
    );
}

#[test]
fn a_mock_response_must_be_representable_even_when_the_caller_catches_errors() {
    let project = Project::new(
        "mock-response",
        r#"contract Example {
        interface Peer { fn ping() }
        pub fn caught(peer: Address) { _ = try call Peer(peer).ping() }
    }"#,
    );
    let path = project.0.join("main.soro");
    // A missing XDR vector body is invalid as a Val, even inside another vector.
    for (response, invocation) in [
        (
            r#"xdr("0000001000000000")"#,
            "assert fails(invoke_at(peer, 'ping')) != unit",
        ),
        (
            r#"[xdr("0000001000000000")]"#,
            "assert try caught(peer) == unit",
        ),
    ] {
        let case = format!(
            r#"test "case" {{
            let peer = address(1)
            mock(peer, 'ping', [], {response})
            {invocation}
        }}"#
        );
        fs::write(path.with_extension("test.soro"), case).unwrap();
        let error = soro::run_test_file(&path).unwrap_err();
        assert!(error.contains("invalid mock response for ping"), "{error}");
        assert_eq!(project.check(&["--cases", "1"], false)["errors"][0], error);
    }
}

#[test]
fn quick_checks_authorized_accounts_even_with_interfaces() {
    let key = "GAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAC6PV";
    let candidate = format!(
        r#"contract Example {{
        interface Peer {{ fn ping() }}
        pub fn checkit(a: Address) -> bool {{
            auth a
            return a == address("{key}")
        }}
    }}"#
    );
    let reference = candidate.replace(&format!("a == address(\"{key}\")"), "false");
    let project = Project::new("authorized-account", &candidate);
    fs::write(
        project.0.join("ref.wasm"),
        soro::compile(&reference).unwrap(),
    )
    .unwrap();
    let report = project.check(&["--reference", "ref.wasm"], false);
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("Bool(true) vs Bool(false)"),
        "{report}"
    );
    assert!(project.replay(&candidate).contains("Bool(true)"));
}

#[test]
fn denial_requires_valid_arguments_and_empty_enforcing_auth() {
    let project = Project::new(
        "auth-denial",
        r#"contract Example {
            pub fn use_it(who: Address, value: u32) -> u32 { auth who; return value }
        }
        test "auth modes" {
            init()
            _ = fails(use_it(address(1), 7))
            mock auth
            assert use_it(address(1), 7) == 7
            deny auth
            _ = fails(use_it(address(1), false))
            _ = fails(use_it(address(1)))
            _ = fails(use_it(address(1), 8))
        }"#,
    );
    for (budget, observations) in [("1", 2), ("6", 3)] {
        let report = project.check(&["--cases", budget], true);
        let denial = report["claims"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["scope"] == "rejects")
            .unwrap();
        assert_eq!(denial["host"], "tested");
        assert_eq!(denial["observations"], observations);
        assert_eq!(denial["method"], "use_it");
    }
}

#[test]
fn constructor_can_authorize_the_source_account() {
    for request in ["auth who", "auth who for (7u32)"] {
        let source = format!(
            r#"contract Example {{
                init(who: Address) {{ {request} }}
                pub fn ping() {{}}
            }}
            test "deployer" {{
                mock auth
                assert init(address("GD7777777777777777777777777777777777777777777777777773DB")) == unit
            }}"#
        );
        soro::run_tests(&source).unwrap();
        let report = Project::new("constructor-source", &source).check(&["--cases", "1"], true);
        let claim = report["claims"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                row["claim"]
                    .as_str()
                    .unwrap()
                    .starts_with("ensures authorized(who)")
            })
            .unwrap();
        assert_eq!(claim["observations"], 2, "{claim}");
    }
}

#[test]
fn wrapped_constructor_errors_do_not_establish_or_refute_denial() {
    let source = r#"contract Example {
        init(who: Address) { auth who }
        pub fn ping() {}
    }
    test "denied" {
        assert fails(init_at(address(2), address(1))) != unit
    }"#;
    soro::run_tests(source).unwrap();
    let report = Project::new("constructor-denial", source).check(&[], true);
    let denial = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["scope"] == "rejects")
        .unwrap();
    assert_eq!(denial["host"], "not observed");
    assert_eq!(denial["observations"], 0);
    assert_eq!(
        report["coverage"]["__constructor"]["rejections"]["Error(Context(InvalidAction))"],
        1
    );
}

#[test]
fn lock_line_endings_are_visible_in_diagnostics() {
    let p = Project::new("lock-newlines", ID);
    let (_, lock) = soro::Source::new(ID, &p.0).audit_with_baseline().unwrap();
    for changed in [lock.replace('\n', "\r\n"), lock.trim_end().to_owned()] {
        fs::write(p.0.join("main.audit.lock"), changed).unwrap();
        assert!(p.verify_error().contains("lock line endings changed"));
    }
}

#[cfg(unix)]
#[test]
fn a_dangling_lock_is_not_an_absent_baseline() {
    let p = Project::new("dangling-lock", ID);
    std::os::unix::fs::symlink("missing", p.0.join("main.audit.lock")).unwrap();
    let report = p.check(&[], false);
    assert_eq!(report["audit_lock"], "not checked");
    let audit = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&p.0)
        .arg("audit")
        .arg(p.0.canonicalize().unwrap().join("main.soro"))
        .output()
        .unwrap();
    assert!(!audit.status.success());
    assert_eq!(
        String::from_utf8(audit.stderr).unwrap().trim(),
        report["errors"][0]
    );
}

#[test]
fn public_verification_validates_settings_before_opening_inputs() {
    let missing = std::path::Path::new("missing.soro");
    assert_eq!(Options::default().mode, Mode::Default);
    for cases in [0, MAX_CASES + 1] {
        let settings = Options {
            mode: Mode::Quick,
            cases: Some(cases),
            ..Default::default()
        };
        assert!(
            verify(missing, &settings)
                .unwrap_err()
                .contains("cases must be")
        );
    }
    let id = ContractId(Hash([7; 32]));
    let snapshot = Deployment::new("entry.xdr", &id.to_string()).unwrap();
    assert_eq!(snapshot.path, std::path::Path::new("entry.xdr"));
    assert_eq!(snapshot.contract_id, id);
    assert!(
        Deployment::new("entry.xdr", "bad")
            .unwrap_err()
            .contains("invalid contract ID")
    );
}

#[test]
fn audit_and_verify_reject_old_locks_even_when_the_body_matches() {
    let reviewed = "contract Example {
        instance sequence: u32
        pub view fn value() -> u32 { return read sequence ?? ledger_sequence }
    }";
    let changed = reviewed.replace("ledger_sequence", "0");
    // The original format collapsed both reads into read(sequence).
    let legacy = r#"audit Example {
    instance sequence[]: u32 key "sequence"

    view value {
        may { read(sequence), trap(decode) }
        read sequence
    }
}
"#;
    let project = Project::new("legacy-audit", &changed);
    let lock = project.0.join("main.audit.lock");
    let source = project.0.join("main.soro");
    let audit = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&project.0)
            .arg("audit")
            .args(args)
            .output()
            .unwrap()
    };
    let header = "// soro-audit-lock v4\n";
    let baseline = soro::Source::new(&changed, &project.0)
        .audit_with_baseline()
        .unwrap()
        .1;
    assert_eq!(baseline.strip_prefix(header), Some(legacy));
    for old in [
        legacy.to_owned(),
        format!("// soro-audit-lock v3\n{legacy}"),
        format!("// soro-audit-lock v2\n{legacy}"),
    ] {
        fs::write(&lock, &old).unwrap();
        let result = audit(&[]);
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("unsupported audit lock format"));
        let report = project.check(&[], false);
        assert_eq!(report["audit_lock"], "changed");
        assert!(
            report["errors"][0]
                .as_str()
                .unwrap()
                .contains("unsupported audit lock format")
        );
        assert_eq!(fs::read_to_string(&lock).unwrap(), old);
    }

    fs::write(&source, reviewed).unwrap();
    assert!(audit(&["--lock"]).status.success());
    let regenerated = fs::read_to_string(&lock).unwrap();
    assert!(regenerated.starts_with(header));
    assert!(regenerated.contains("env(ledger_sequence), read(sequence)"));
    assert!(audit(&[]).status.success());
    assert_eq!(project.check(&[], true)["audit_lock"], "matched");

    fs::write(&source, changed).unwrap();
    let result = audit(&[]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("static effects changed"));
    assert_eq!(project.check(&[], false)["audit_lock"], "changed");
    assert_eq!(fs::read_to_string(lock).unwrap(), regenerated);
}

#[test]
fn quick_verification_detects_a_change_of_ledger_read() {
    let src = "contract Example { pub view fn value() -> u32 { return ledger_sequence } }";
    let project = Project::new("ledger-read", src);
    let lock = soro::Source::new(src, &project.0)
        .audit_with_baseline()
        .unwrap()
        .1;
    fs::write(project.0.join("main.audit.lock"), lock).unwrap();
    assert_eq!(project.check(&[], true)["audit_lock"], "matched");
    fs::write(
        project.0.join("main.soro"),
        src.replace("ledger_sequence", "max_live_until_ledger"),
    )
    .unwrap();
    let changed = project.check(&[], false);
    assert_eq!(changed["audit_lock"], "changed");
    assert!(
        changed["audit"]
            .as_str()
            .unwrap()
            .contains("env(max_live_until_ledger)")
    );
}

#[test]
fn quick_mode_observes_wide_increments_and_deduplicates_checks() {
    let project = Project::new(
        "inferred-checks",
        "contract Example {
            instance total: u128
            pub fn bump(x: u32) {
                check x > 0 else trap
                write total = (read total ?? 0u128) + 1u128
            }
            spec { bump(x) { ensures x > 0 } }
        }",
    );
    let report = project.check(&[], true);
    let rows = report["claims"].as_array().unwrap();
    let contains = |s: &str| {
        rows.iter()
            .filter(|r| r["claim"].as_str().unwrap().contains(s))
            .collect::<Vec<_>>()
    };
    assert_eq!(contains("x > 0").len(), 1, "{rows:?}");
    let increases = contains("> old(");
    assert_eq!(increases.len(), 1, "{rows:?}");
    assert_eq!(increases[0]["channel"], "runtime");
    assert_eq!(increases[0]["host"], "tested");
    let invariants = contains("invariant ");
    assert_eq!(invariants.len(), 1);
    let inv = invariants[0];
    assert_eq!(inv["channel"], "runtime");
    assert_eq!(inv["proof"], "not applicable");
    assert_eq!(inv["host"], "tested");
    // Each sequence starts with a fresh deployment, even without an init method.
    let deployments = report["runs"]["sequences"].as_u64().unwrap();
    let bumps = report["coverage"]["bump"]["success"].as_u64().unwrap();
    assert_eq!(inv["observations"], deployments + bumps);
}

#[test]
fn inferred_invariants_count_valid_transitions_without_claiming_universal_coverage() {
    let src = r#"contract Example {
        instance total: i32 key "total"
        persistent n: u32
        persistent counts[a: Address]: u256 key a
        pub fn bump() { write total = (read total ?? 0) + 1 }
        pub fn inc() { write n = (read n ?? 0) + 1 }
        pub fn add(a: Address) { write counts[a] = (read counts[a] ?? 0u256) + 1u256 }
        pub fn ping() -> bool { return true }
    }"#;
    let report = Project::new("invariant-witnesses", src).check(&["--cases", "4"], true);
    let successes: u64 = report["coverage"]
        .as_object()
        .unwrap()
        .values()
        .map(|method| method["success"].as_u64().unwrap())
        .sum();
    let snapshots = successes + report["runs"]["sequences"].as_u64().unwrap();
    let rows = report["claims"].as_array().unwrap();
    for (predicate, channel, count) in [
        ("read_or(total, 0)", "runtime", snapshots),
        ("read_or(n, 0)", "formal", snapshots),
        ("forall account", "runtime", 0),
    ] {
        let row = rows
            .iter()
            .find(|row| {
                row["scope"] == "invariant" && row["claim"].as_str().unwrap().contains(predicate)
            })
            .unwrap();
        assert_eq!(row["channel"], channel, "{row}");
        assert_eq!(row["observations"], count, "{row}");
    }
    assert!(successes > 0);
}

#[test]
fn inferred_invariants_require_a_valid_starting_state() {
    let src = "contract Example {
        persistent total: i32 key 'total'
        pub fn bump() { write total = (read total ?? 0) + 1 }
    }";
    let p = Project::new("seeded-negative", src);
    fs::write(
        p.0.join("old.soro"),
        "contract Old {
            persistent total: i32 key 'total'
            pub fn debit() { write total = -5 }
            pub fn migrate(hash: Bytes32) { upgrade hash }
        }",
    )
    .unwrap();
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "seeded" {
            init()
            setup total = -5
            bump()
            assert inspect(total) == -4i32
            setup total = 0i32
            bump()
            assert inspect(total) == 1i32
        }
        test "migrated" {
            deploy(self, "old.soro")
            debit()
            migrate(wasm_hash("main.soro"))
            bump()
            assert inspect(total) == -4i32
        }"#,
    )
    .unwrap();
    let main = p.0.join("main.soro");
    assert_eq!(soro::run_test_file(&main).unwrap(), 2);
    let report = p.check(&["--cases", "1"], true);
    let invariant = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["scope"] == "invariant")
        .unwrap();
    // A fresh deployment and bump in both the seeded test and exploration.
    // Neither negative pre-state supplies an observation.
    assert_eq!(report["coverage"]["bump"]["success"], 4);
    assert_eq!(invariant["observations"], 4);

    let explicit = src.replace("pub fn", "spec { invariant read total ?? 0 >= 0 } pub fn");
    fs::write(&main, explicit).unwrap();
    let err = soro::run_test_file(&main).unwrap_err();
    assert!(
        err.contains("violated invariant read_or(total, 0) >= 0"),
        "{err}"
    );
}

#[test]
fn migrated_storage_must_have_the_declared_type_to_witness_preservation() {
    let src = "contract Example {
        persistent total: i32 key 'total'
        pub fn bump() { write total = (read total ?? 0) + 1 }
        pub fn ping() -> bool { return true }
    }";
    let p = Project::new("migrated-type", src);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "migrated" {
            deploy(self, "old.soro")
            migrate(wasm_hash("main.soro"))
            assert ping()
        }"#,
    )
    .unwrap();
    for (ty, value, observations) in [("i32", "5", 4), ("u32", "5", 3), ("Symbol", "'old'", 3)] {
        fs::write(
            p.0.join("old.soro"),
            format!(
                "contract Old {{
                persistent total: {ty} key 'total'
                init() {{ write total = {value} }}
                pub fn migrate(hash: Bytes32) {{ upgrade hash }}
            }}"
            ),
        )
        .unwrap();
        let report = p.check(&["--cases", "1"], true);
        let invariant = report["claims"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["scope"] == "invariant")
            .unwrap();
        // Exploration covers deployment, bump and ping. The migrated ping
        // supplies another observation only when the old value was an i32.
        assert_eq!(report["coverage"]["ping"]["success"], 2);
        assert_eq!(invariant["observations"], observations, "{ty}");
    }
    let main = p.0.join("main.soro");
    let explicit = src.replacen(
        "pub fn",
        "spec { invariant read total ?? 0 >= 0 } pub fn",
        1,
    );
    fs::write(&main, explicit).unwrap();
    let err = soro::run_test_file(&main).unwrap_err();
    assert!(err.contains("expected i32 in total"), "{err}");
}

#[test]
fn a_getter_cannot_supply_evidence_for_a_host_counter() {
    let p = Project::new(
        "counter-getter",
        r#"contract Example {
            instance n: u32
            pub view fn auth_count() -> u32 { return read n ?? 0 }
            pub fn ping() {}
            spec { ping() { ensures auth_count() == 0 } }
        }
        test "ping" { assert ping() == unit }"#,
    );
    let report = p.check(&["--cases", "1"], true);
    let claims = report["claims"].as_array().unwrap();
    let matching: Vec<_> = claims
        .iter()
        .filter(|r| r["method"] == "ping" && r["claim"] == "ensures auth_count() == 0")
        .collect();
    assert_eq!(matching.len(), 2);
    for row in matching {
        assert_eq!(row["channel"], "formal");
        match row["source"].as_str().unwrap() {
            "explicit" => {
                assert_eq!(row["host"], "tested");
                assert!(row["observations"].as_u64().unwrap() > 0);
            }
            "inferred" => {
                assert_eq!(row["host"], "not observed");
                assert_eq!(row["observations"], 0);
            }
            _ => panic!("{row}"),
        }
    }
}

#[test]
fn a_refuted_return_value_does_not_refute_a_successful_write() {
    let p = Project::new(
        "storage-result",
        r#"contract Example {
            instance result: u32
            pub fn ping() -> u32 { write result = 0; return 1 }
            spec { ping() { ensures result == 0 } }
        }
        test "ping" { assert ping() == 1 }"#,
    );
    let report = p.check(&["--cases", "1"], false);
    let claims = report["claims"].as_array().unwrap();
    let status = |claim| claims.iter().find(|r| r["claim"] == claim).unwrap()["host"].clone();
    assert_eq!(status("ensures result == 0"), "refuted");
    assert_eq!(status("ensures storage.result == 0"), "tested");
}

#[test]
fn failing_assertions_retain_call_evidence_and_the_original_diagnostic() {
    let project = Project::new(
        "assertion-evidence",
        r#"contract Example {
            pub fn value(x: u32) -> u32 { return x }
            spec { value(x) { ensures result == 0 } }
        }
        test "first" { assert value(0) == 0 }
        test "second" { assert value(1) == 0 }"#,
    );
    let report = project.check(&[], false);
    let error = report["errors"][0].as_str().unwrap();
    assert!(
        error.contains("@value returned U32(1), expected U32(0)"),
        "{error}"
    );
    assert_eq!(report["coverage"]["value"]["success"], 2);
    let claim = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["claim"] == "ensures result == 0")
        .unwrap();
    assert_eq!(claim["host"], "refuted");
    assert_eq!(claim["observations"], 1);
}

#[test]
fn quick_mode_separates_runtime_evidence_from_proof_status() {
    let project = Project::new("channels", ID);
    let report = project.check(&[], true);
    assert_eq!(report["mode"], "quick");
    assert_eq!(report["cases"], Mode::Quick.default_cases());
    assert_eq!(report["assumptions"], "Certora Prover skipped (--quick)");
    assert_eq!(
        report["certora"],
        serde_json::json!({
            "release_sha256": report["compiled_sha256"], "rules": {}, "skipped": []
        })
    );
    assert!(report.get("host_auth").is_none());
    assert!(
        report["host_observation_scope"]
            .as_str()
            .unwrap()
            .contains("enforce credentials or use recording authorization")
    );
    let html =
        fs::read_to_string(project.0.join("target/verification/Example/report.html")).unwrap();
    assert!(html.contains("do not prove signature"), "{html}");
    let rows = report["claims"].as_array().unwrap();
    assert_eq!(report["claim_summary"]["formal"], 4);
    assert_eq!(report["claim_summary"]["runtime"], 1);
    assert_eq!(report["claim_summary"]["proven"], 0);
    for row in rows {
        match row["channel"].as_str().unwrap() {
            "formal" => assert_eq!(row["proof"], "not run"),
            "runtime" => assert_eq!(row["proof"], "not applicable"),
            other => panic!("unexpected channel {other}"),
        }
    }
    let events = rows
        .iter()
        .find(|r| r["claim"] == "ensures event_count() == 0")
        .unwrap();
    assert_eq!(events["host"], "tested");
    let external = rows
        .iter()
        .find(|r| r["claim"] == "ensures external_calls() == 0")
        .unwrap();
    assert_eq!(external["host"], "not observed");
}

#[test]
fn failed_stages_preserve_evidence_and_skip_unearned_lock_checks() {
    let p = Project::new("stage-errors", ID);
    fs::write(p.0.join("main.audit.lock"), "// soro-audit-lock v4\nstale").unwrap();
    fs::write(p.0.join("main.spec.lock"), "stale").unwrap();
    fs::write(p.0.join("bad.wasm"), "invalid").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&p.0)
        .env("SORO_CERTORA_JAR", p.0.join("missing.jar"))
        .args(["verify", "--deep", "--reference", "bad.wasm"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let dir = p.0.join("target/verification/Example");
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.join("report.json")).unwrap()).unwrap();
    assert_eq!(report["mode"], "deep");
    assert_eq!(report["cases"], Mode::Deep.default_cases());
    assert_eq!(report["audit_lock"], "changed");
    assert_eq!(report["artifacts"]["wasm"], "validated");
    assert_eq!(report["reference"], "incomplete");
    assert!(report.get("reference_sha256").is_none());
    assert_eq!(report["host"], "not run");
    assert_eq!(report["mutation_status"], "not run");
    assert!(report.get("mutation_summary").is_none());
    assert_eq!(report["mutations"], serde_json::json!([]));
    assert_eq!(report["proof"], "incomplete");
    assert_eq!(report["spec_lock"], "not checked");
    assert_eq!(report["certora"]["rules"], serde_json::json!({}));
    assert_eq!(
        report["certora"]["entries"]["value"]["postconditions"][0],
        "__certora_method_value"
    );
    assert!(
        report["assumptions"]
            .as_str()
            .unwrap()
            .contains("i128_domain:")
    );
    let errors = report["errors"].as_array().unwrap();
    assert_eq!(errors.len(), 3, "{errors:?}");
    assert!(
        errors[0]
            .as_str()
            .unwrap()
            .contains("static effects changed")
    );
    assert!(errors[2].as_str().unwrap().contains("missing.jar"));
    assert!(
        fs::read_to_string(dir.join("report.html"))
            .unwrap()
            .contains("Example · Failed")
    );
}

#[test]
fn generated_event_topics_are_observed_on_the_host() {
    let project = Project::new(
        "event-topic",
        "contract Example {
        pub fn publish(n: u32) { emit(topics: ['done'], data: n) }
    }",
    );
    let report = project.check(&[], true);
    let topic = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| {
            row["claim"]
                .as_str()
                .unwrap()
                .contains("single_event_topics")
        })
        .unwrap();
    assert_eq!(topic["channel"], "formal");
    assert_eq!(topic["host"], "tested");
    assert_eq!(topic["proof"], "not run");
}

#[test]
fn companion_contributes_only_to_the_suite_hash() {
    let source = "contract Example { pub fn double(n: u32) -> u32 { return n + n } }";
    let project = Project::new("suite-hash", source);
    let test = r#"test "double" { assert double(2) == 4 }"#;
    fs::write(project.0.join("main.test.soro"), test).unwrap();
    let report = project.check(&[], true);
    let release = soro::compile(source).unwrap();
    assert_eq!(report["protocol"], 30);
    assert_eq!(
        report["compiled_sha256"],
        format!("{:x}", Sha256::digest(release))
    );
    assert_eq!(
        report["suite_sha256"],
        format!("{:x}", Sha256::digest(format!("{source}\n{test}")))
    );
    assert_eq!(
        report["audit"],
        soro::Source::new(source, &project.0).audit().unwrap()
    );
}

#[test]
fn unrelated_verifications_can_create_the_report_root_together() {
    let project = &Project::new("parallel-reports", ID);
    let mut jobs = Vec::new();
    for i in 0..8 {
        let contract = format!("Example{i}");
        let file = format!("{contract}.soro");
        fs::write(project.0.join(&file), ID.replace("Example", &contract)).unwrap();
        jobs.push((file, format!("target/verification/{contract}/report.json")));
    }
    let start = &std::sync::Barrier::new(jobs.len());
    std::thread::scope(|scope| {
        for (file, report) in jobs {
            scope.spawn(move || {
                start.wait();
                let output = project.quick(&[&file]);
                assert!(output.status.success(), "{output:?}");
                assert!(project.0.join(report).is_file());
            });
        }
    });
}

#[test]
fn suite_paths_reject_directory_suffixes_before_normalization() {
    let project = Project::new(
        "directory-suffix",
        &format!("{ID}\ntest \"ok\" {{ assert true }}"),
    );
    for path in ["main.soro/", "main.soro/.", "main.soro//./"] {
        let error = soro::run_test_file(&project.0.join(path)).unwrap_err();
        assert!(error.contains("expected a contract file"), "{error}");
        let output = project.quick(&[path]);
        assert!(!output.status.success(), "{path}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("expected a contract file"));
    }
    assert!(!project.0.join("target").exists());
}

#[cfg(unix)]
#[test]
fn non_utf8_parent_preserves_unrelated_reports() {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};
    let project = Project::new("non-utf8-owner", ID);
    project.check(&[], true);
    let output = project.0.join("target/verification/Example");
    let files = ["report.json", "report.html"];
    let snapshot = || files.map(|name| fs::read(output.join(name)).unwrap());
    let before = snapshot();

    let dir = project.0.join(std::ffi::OsStr::from_bytes(b"parent-\xff"));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("main.soro"), ID).unwrap();
    symlink(&dir, project.0.join("alias")).unwrap();
    let result = project.quick(&["alias/main.soro"]);
    assert!(!result.status.success(), "{result:?}");
    assert!(String::from_utf8_lossy(&result.stderr).contains("UTF-8 source path"));
    assert_eq!(snapshot(), before);
}

#[test]
fn invalid_input_clears_only_its_own_prior_evidence() {
    let project = Project::new("broken-suite", ID);
    let run = |file: &str| project.quick(&[file]);
    let output = project.0.join("target/verification/Example");
    let other = project.0.join("other.soro");
    fs::write(&other, ID).unwrap();
    assert!(run("other.soro").status.success());
    let companion = project.0.join("main.test.soro");
    fs::write(&companion, "test \"broken\" { assert").unwrap();
    assert!(!run("main.soro").status.success());
    assert!(output.join("report.json").exists());
    fs::remove_file(&companion).unwrap();
    fs::create_dir(project.0.join("subdir")).unwrap();
    assert!(run("subdir/../main.soro").status.success());
    fs::remove_dir(project.0.join("subdir")).unwrap();
    fs::remove_file(project.0.join("main.soro")).unwrap();
    assert!(!run("main.soro").status.success());
    assert!(!output.join("report.json").exists());
    fs::write(project.0.join("main.soro"), ID).unwrap();
    for (file, broken) in [
        ("main.test.soro", "test \"broken\" { assert"),
        ("main.test.soro", "protocol 30"),
        ("main.soro", "/*"),
    ] {
        project.check(&[], true);
        fs::write(output.join("counterexample.test.soro"), "old replay").unwrap();
        fs::write(project.0.join(file), broken).unwrap();
        assert!(!run("./main.soro").status.success());
        for name in ["report.json", "report.html", "counterexample.test.soro"] {
            assert!(!output.join(name).exists(), "{file}: {name}");
        }
        if file == "main.test.soro" {
            fs::remove_file(&companion).unwrap();
        }
    }
}

#[test]
fn a_companion_cannot_claim_another_contracts_report() {
    let project = Project::new("empty-source-owner", ID);
    let reports = project.0.join("target/verification");
    for name in ["A", "B"] {
        let file = format!("{name}.soro");
        fs::write(project.0.join(&file), ID.replace("Example", name)).unwrap();
        assert!(project.quick(&[&file]).status.success());
    }
    let previous = fs::read(reports.join("A/report.json")).unwrap();
    assert!(reports.join("B/report.json").is_file());
    fs::write(project.0.join("B.soro"), "").unwrap();
    fs::copy(project.0.join("A.soro"), project.0.join("B.test.soro")).unwrap();
    let out = project.quick(&["B.soro"]);
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("incomplete contract before companion"),
        "{out:?}"
    );
    assert!(!reports.join("B/report.json").exists());
    assert_eq!(fs::read(reports.join("A/report.json")).unwrap(), previous);
}

#[test]
fn renamed_contract_invalidates_old_name_even_when_compilation_fails() {
    let project = Project::new("renamed-suite", ID);
    let source = project.0.join("main.soro");
    let reports = project.0.join("target/verification");
    let renamed = ID.replace("Example", "Renamed");
    project.check(&[], true);
    fs::write(&source, &renamed).unwrap();
    assert!(project.quick(&[]).status.success());
    assert!(!reports.join("Example/report.json").exists());

    // An unrelated source owns the destination name when compilation fails.
    fs::write(project.0.join("other.soro"), ID).unwrap();
    project.check(&["other.soro"], true);
    let other = reports.join("Example/report.json");
    let previous = fs::read(&other).unwrap();
    fs::write(
        reports.join("Renamed/counterexample.test.soro"),
        "old replay",
    )
    .unwrap();
    fs::write(&source, ID.replace("return n", "return missing")).unwrap();
    assert!(project.verify_error().contains("unknown value"));
    for file in ["report.json", "report.html", "counterexample.test.soro"] {
        assert!(!reports.join("Renamed").join(file).exists());
    }
    assert_eq!(fs::read(&other).unwrap(), previous);
}

#[cfg(unix)]
#[test]
fn companion_links_must_stay_in_the_contract_directory() {
    let project = Project::new("outside-companion", ID);
    let outside = Project::new("other-contract", ID);
    let target = outside.0.join("other.soro");
    fs::write(&target, r#"test "outside title" { assert false }"#).unwrap();
    std::os::unix::fs::symlink(&target, project.0.join("main.test.soro")).unwrap();
    for error in [
        soro::run_test_file(&project.0.join("main.soro")).unwrap_err(),
        project.verify_error(),
    ] {
        assert!(error.contains("within the contract directory"), "{error}");
        assert!(!error.contains("outside title"));
    }
}

#[cfg(unix)]
#[test]
fn read_replay_companion_before_cleanup_and_reject_dangling_link() {
    let project = Project::new("replay-link", ID);
    let companion = project.0.join("main.test.soro");
    fs::write(
        &companion,
        r#"test "wrong" (n: u32) { assert value(n) != n }"#,
    )
    .unwrap();
    project.check(&[], false);
    let output = project.0.join("target/verification/Example");
    let replay = output.join("counterexample.test.soro");
    assert!(replay.is_file());
    fs::remove_file(&companion).unwrap();
    std::os::unix::fs::symlink(&replay, &companion).unwrap();

    let report = project.check(&[], false);
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("regression: wrong")
    );
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("restore the original companion")
    );
    assert!(!replay.exists());
    assert!(project.verify_error().contains("main.test.soro"));
    assert!(!output.join("report.json").exists());
    assert!(!output.join("report.html").exists());
    let path = project.0.join("main.soro");
    assert!(
        soro::run_test_file(&path)
            .unwrap_err()
            .contains("main.test.soro")
    );
    assert!(
        infer_lock(&path, false, false)
            .unwrap_err()
            .contains("main.test.soro")
    );
}

#[cfg(unix)]
#[test]
fn verification_locks_the_resolved_source_before_reading_its_contract_name() {
    use std::{io::Write, os::unix::fs::symlink, process::Stdio, sync::mpsc, time::Duration};

    let project = Project::new("verify-source-lock", ID);
    let source = project.0.join("main.soro");
    let alias = project.0.join("current");
    symlink(".", &alias).unwrap();
    fs::create_dir(project.0.join("other")).unwrap();
    fs::write(project.0.join("child.soro"), ID.replace("Example", "Child")).unwrap();
    fs::write(
        project.0.join("main.test.soro"),
        "test \"ok\" { assert value(1) == 1 }",
    )
    .unwrap();
    fs::write(project.0.join("other/main.audit.lock"), "stale").unwrap();

    // Opening the FIFO for writing synchronizes with the verifier's read.
    // No report or contract writer exists yet.
    fs::remove_file(&source).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&source)
            .status()
            .unwrap()
            .success()
    );
    let first = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&project.0)
        .args(["verify", "--quick", "current/main.soro"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // Bound the wait if the child exits before opening its input.
    let (tx, rx) = mpsc::channel();
    let fifo = source.clone();
    std::thread::spawn(move || {
        let _ = tx.send(fs::File::options().write(true).open(fifo));
    });
    let mut writer = rx.recv_timeout(Duration::from_secs(10)).unwrap().unwrap();
    fs::remove_file(&alias).unwrap();
    symlink("other", &alias).unwrap();
    fs::remove_file(&source).unwrap();
    fs::write(&source, ID.replace("Example", "Renamed")).unwrap();
    let competing = project.quick(&[]);
    let original = br#"contract Example {
        module child = "./child"()
        policy child { always: value }
        export value from child
    }"#;
    writer.write_all(original).unwrap();
    drop(writer);
    let finished = first.wait_with_output().unwrap();
    assert!(finished.status.success(), "{finished:?}");
    assert!(!competing.status.success(), "{competing:?}");
    assert!(String::from_utf8_lossy(&competing.stderr).contains("cannot lock verification source"));
    let reports = project.0.join("target/verification");
    assert!(!reports.join("Renamed").exists());
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(reports.join("Example/report.json")).unwrap()).unwrap();
    assert_eq!(report["protocol"], 30);
    assert_eq!(report["runs"]["examples"], 1);
    assert_eq!(report["audit_lock"], "absent");
    assert!(project.quick(&[]).status.success());
    assert!(!reports.join("Example/report.json").exists());
    assert!(reports.join("Renamed/report.json").exists());
}

#[cfg(unix)]
#[test]
fn report_owner_resolves_directory_symlinks_once_and_keeps_the_filename() {
    use std::os::unix::fs::symlink;
    let project = Project::new("owner-links", ID);
    let alias = project.0.join("current");
    let original = project.0.join("original");
    fs::create_dir(&original).unwrap();
    symlink("original", &alias).unwrap();
    symlink("../main.soro", original.join("entry.soro")).unwrap();
    let report = project.check(&["current/entry.soro"], true);
    assert_eq!(
        report["source"],
        original
            .canonicalize()
            .unwrap()
            .join("entry.soro")
            .to_str()
            .unwrap()
    );

    let output = project.0.join("target/verification/Example/report.json");
    fs::remove_file(&alias).unwrap();
    symlink(".", &alias).unwrap();
    assert!(!project.quick(&["current/entry.soro"]).status.success());
    assert!(output.exists());
    fs::remove_file(original.join("entry.soro")).unwrap();
    symlink("missing.soro", original.join("entry.soro")).unwrap();
    assert!(!project.quick(&["original/entry.soro"]).status.success());
    assert!(!output.exists());
}

#[test]
fn test_and_verify_require_a_complete_root_file() {
    let project = Project::new("suite-boundary", ID);
    let path = project.0.join("main.soro");
    let root = ID.strip_suffix('}').unwrap();
    fs::write(&path, root).unwrap();
    fs::write(
        path.with_extension("test.soro"),
        "test \"valid\" { assert true }",
    )
    .unwrap();
    let expected = format!("1:{}: incomplete contract before companion", root.len() + 1);
    assert_eq!(soro::run_named_tests(&path).unwrap_err(), expected);
    assert_eq!(project.verify_error(), expected);
    for (root, companion, expected) in [
        (
            ID.strip_suffix('}').unwrap().to_owned(),
            "} test \"extra\" { assert value(1) == 1 }",
            "incomplete contract before companion",
        ),
        (
            format!("{ID}\ntest \"inline\" {{ assert value(1) == 1"),
            "}",
            "incomplete contract before companion",
        ),
        (
            format!("{ID} /* unfinished"),
            "*/ test \"extra\" { assert value(1) == 1 }",
            "unterminated block comment",
        ),
        (
            format!("{ID}\nfixture changed {{ pub fn value(n: u32) -> u32 {{ return 2 }} }}"),
            "test \"extra\" with changed { assert value(1) == 2 }",
            "unexpected tokens after contract",
        ),
    ] {
        // Each concatenation is a valid in-memory suite.
        assert_eq!(soro::run_tests(&format!("{root}\n{companion}")).unwrap(), 1);
        fs::write(&path, root).unwrap();
        fs::write(path.with_extension("test.soro"), companion).unwrap();
        let error = soro::run_named_tests(&path).unwrap_err();
        assert!(error.contains(expected), "{error}");
        assert_eq!(project.verify_error(), error);
    }
}

#[test]
fn parse_errors_respect_writer_locks_and_unknown_owners() {
    let project = Project::new("broken-locked", ID);
    project.check(&[], true);
    let output = project.0.join("target/verification/Example");
    let report = output.join("report.json");
    let run = |args: &[&str]| {
        let out = project.quick(args);
        assert!(!out.status.success());
        String::from_utf8(out.stderr).unwrap()
    };
    assert!(run(&["--contract-id", "bad"]).contains("supplied together"));
    assert!(run(&["--deployment", "file"]).contains("supplied together"));
    assert!(run(&["--cases", "0"]).contains("cases must be"));
    assert!(run(&["--contract-id", "bad", "--deployment", "file"]).contains("invalid contract ID"));
    assert!(report.exists());
    let lock = fs::File::options()
        .write(true)
        .open(output.join(".writer"))
        .unwrap();
    lock.try_lock().unwrap();
    fs::write(project.0.join("main.soro"), "/*").unwrap();
    assert!(run(&[]).contains("cannot lock verification output"));
    assert!(report.exists());
    drop(lock);
    let legacy = r#"{"source":"main.soro","contract":"Example"}"#;
    fs::write(&report, legacy).unwrap();
    run(&[]);
    assert_eq!(fs::read_to_string(&report).unwrap(), legacy);
    fs::write(&report, "{").unwrap();
    run(&[]);
    assert_eq!(fs::read_to_string(report).unwrap(), "{");
}

#[test]
fn proof_only_commands_validate_the_companion_path_without_reading_its_contents() {
    let project = Project::new("proof-only-companion", ID);
    fs::write(project.0.join("main.test.soro"), [0xff]).unwrap();
    assert!(project.verify_error().contains("main.test.soro"));
    for option in ["--infer", "--lock"] {
        let output = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&project.0)
            .args(["verify", "main.soro", option])
            .env("SORO_CERTORA_JAR", "missing.jar")
            .output()
            .unwrap();
        assert!(!output.status.success());
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains("missing.jar"), "{error}");
        assert!(!error.contains("main.test.soro"), "{error}");
    }
}

#[test]
fn fixture_cases_count_without_contributing_release_observations() {
    let project = Project::new(
        "suite-routing",
        &format!("{ID}\ntest \"base\" {{ assert value(1) == 1 }}"),
    );
    let path = project.0.join("main.soro");
    let baseline = project.check(&[], true);
    let companion = r#"test "changed" with changed { assert value(1) == 2 }
test "property" (n: u32) with changed { assert value(n) == 2 }
fixture changed { pub fn value(n: u32) -> u32 { return 2 } }"#;
    fs::write(path.with_extension("test.soro"), companion).unwrap();
    assert_eq!(
        soro::run_named_tests(&path).unwrap(),
        ["base", "changed", "property"]
    );
    let report = project.check(&[], true);
    assert_eq!(report["runs"]["examples"], 2);
    assert_eq!(report["runs"]["property_cases"], 6);
    assert_eq!(report["claims"], baseline["claims"]);
    assert_eq!(report["coverage"], baseline["coverage"]);
    fs::write(
        path.with_extension("test.soro"),
        companion.replace("== 2", "== 3"),
    )
    .unwrap();
    let errors = soro::run_test_file(&path).unwrap_err();
    assert!(errors.find("\"changed\"").unwrap() < errors.find("\"property\"").unwrap());
}

#[test]
fn compilation_errors_use_original_source_coordinates() {
    let broken = ID.replace("return n", "\n    return missing");
    let project = Project::new("suite-diagnostics", &broken);
    let path = project.0.join("main.soro");
    let error = soro::compile(&broken).unwrap_err();
    assert_eq!(soro::run_test_file(&path).unwrap_err(), error);
    assert_eq!(soro::run_tests(&broken).unwrap_err(), error);

    fs::write(&path, ID).unwrap();
    assert_eq!(
        soro::run_test_file(&path).unwrap_err(),
        "no test blocks found"
    );
    project.check(&[], true);
    let companion = format!(
        "// companion\n\n\n{}",
        broken.replace("contract Example", "fixture changed")
    );
    fs::write(path.with_extension("test.soro"), companion).unwrap();
    let error = soro::run_test_file(&path).unwrap_err();
    assert!(
        error.starts_with("companion:5:12: unknown value"),
        "{error}"
    );
    assert_eq!(project.verify_error(), error);
    assert!(
        !project
            .0
            .join("target/verification/Example/report.json")
            .exists()
    );
    fs::write(path.with_extension("test.soro"), "\n  @").unwrap();
    assert_eq!(
        soro::run_test_file(&path).unwrap_err(),
        "companion:2:3: unexpected character"
    );
}

#[test]
fn suite_diagnostics_stay_with_the_declaration_that_failed() {
    let project = Project::new("suite-declarations", ID);
    let path = project.0.join("main.soro");
    for (root, companion, expected) in [
        (
            format!("{ID}\ntest \"empty\" {{}}"),
            "test \"valid\" { assert value(1) == 1 }",
            "2:6: test needs an assertion",
        ),
        (
            ID.to_owned(),
            "\nfixture good {}\n  fixture bad { group G { missing } }",
            "companion:3:17: invalid member `missing` in group `G`",
        ),
    ] {
        fs::write(&path, root).unwrap();
        fs::write(path.with_extension("test.soro"), companion).unwrap();
        assert_eq!(soro::run_test_file(&path).unwrap_err(), expected);
        assert_eq!(project.verify_error(), expected);
    }
}

#[test]
fn failed_assertions_use_the_original_companion_line_and_column() {
    let project = Project::new("suite-assertion", &format!("\n\n\n\n{ID}\n"));
    fs::write(
        project.0.join("main.test.soro"),
        "// test suite\n\n\ntest \"wrong\" {\n    assert value(1) == 2\n}",
    )
    .unwrap();
    let error = soro::run_test_file(&project.0.join("main.soro")).unwrap_err();
    assert!(error.starts_with("\"wrong\" companion:5:5: "), "{error}");
    assert_eq!(project.check(&[], false)["errors"][0], error);
}

#[test]
fn failed_compilation_cannot_leave_a_previous_success_for_the_same_contract() {
    let project = Project::new("report-owner", ID);
    let first = project.check(&[], true);
    fs::write(
        project.0.join("main.test.soro"),
        "test \"one\" { assert value(1) == 1 }",
    )
    .unwrap();
    let second = project.check(&[], true);
    assert_eq!(first["compiled_sha256"], second["compiled_sha256"]);
    assert_ne!(first["suite_sha256"], second["suite_sha256"]);
    let dir = project.0.join("target/verification/Example");
    let owner = fs::File::options()
        .write(true)
        .open(dir.join(".writer"))
        .unwrap();
    owner.try_lock().unwrap();
    let run = || project.quick(&[]);
    let busy = run();
    assert!(!busy.status.success());
    assert!(String::from_utf8_lossy(&busy.stderr).contains("cannot lock verification output"));
    assert!(dir.join("report.json").exists());
    drop(owner);
    // A companion cannot finish a release contract. The failed production
    // check must invalidate earlier evidence.
    fs::write(project.0.join("main.soro"), ID.strip_suffix('}').unwrap()).unwrap();
    fs::write(project.0.join("main.test.soro"), "}").unwrap();
    assert!(!run().status.success());
    assert!(!dir.join("report.json").exists());
    fs::write(project.0.join("main.soro"), ID).unwrap();
    fs::remove_file(project.0.join("main.test.soro")).unwrap();
    project.check(&[], true);
    fs::write(dir.join("counterexample.test.soro"), "old replay").unwrap();
    fs::write(
        project.0.join("main.soro"),
        ID.replace("return n", "return unknown"),
    )
    .unwrap();
    let broken = run();
    assert!(!broken.status.success());
    assert!(String::from_utf8_lossy(&broken.stderr).contains("unknown value"));
    for name in ["report.json", "report.html", "counterexample.test.soro"] {
        assert!(!dir.join(name).exists());
    }
}

#[cfg(unix)]
#[test]
fn verification_report_paths_reject_symlinks() {
    use std::os::unix::fs::symlink;

    let project = Project::new("report-symlinks", ID);
    let target = project.0.join("target");
    let outside = project.0.join("outside");
    fs::create_dir_all(&target).unwrap();
    fs::create_dir_all(&outside).unwrap();
    symlink(&outside, target.join("verification")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&project.0)
        .args(["verify", "--quick"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("symlink"),
        "{out:?}"
    );
    assert!(!outside.join("Example").exists());
    fs::remove_file(target.join("verification")).unwrap();

    fs::create_dir_all(target.join("verification/Example")).unwrap();
    let protected = outside.join("protected.txt");
    fs::write(&protected, "unchanged").unwrap();
    symlink(&protected, target.join("verification/Example/report.json")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&project.0)
        .args(["verify", "--quick"])
        .output()
        .unwrap();
    assert!(!out.status.success(), "{out:?}");
    assert_eq!(fs::read_to_string(&protected).unwrap(), "unchanged");
}

#[test]
fn repeated_obligations_count_each_invocation_once() {
    let src = "contract Example {
        spec { value(n) { ensures result == n; ensures result == n } }
        pub fn value(n: u32) -> u32 { return n }
    }";
    let report = Project::new("witnesses", src).check(&[], true);
    let successes = report["coverage"]["value"]["success"].as_u64().unwrap();
    assert!(successes > 0);
    let mut matching = 0;
    for row in report["claims"].as_array().unwrap() {
        if row["method"] == "value" {
            let hits = row["observations"].as_u64().unwrap();
            assert!(hits <= successes, "{row}");
            if row["claim"] == "ensures result == n" {
                assert_eq!(hits, successes);
                assert_eq!(row["source"], "explicit");
                matching += 1;
            }
        }
    }
    assert_eq!(matching, 1);
}

#[test]
fn inferred_ordering_is_observable_even_when_symbolic_support_is_partial() {
    for op in ["<", "<=", ">", ">="] {
        let src = format!(
            "contract Example {{
            pub fn flags(a: bool, b: bool) -> bool {{ return a {op} b }}
            pub fn accounts(a: Address, b: Address) -> bool {{ return a {op} b }}
            pub fn signed(a: i64, b: i64) -> bool {{ return a {op} b }}
            pub fn unsigned(a: u64, b: u64) -> bool {{ return a {op} b }}
        }}"
        );
        let report = Project::new("ordering", &src).check(&[], true);
        let claim = format!("ensures result == (a {op} b)");
        for method in ["flags", "accounts", "signed", "unsigned"] {
            let successes = report["coverage"][method]["success"].as_u64().unwrap();
            assert!(successes > 0);
            assert!(
                report["claims"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["method"] == method
                        && r["claim"] == claim
                        && r["observations"] == successes),
                "{report}"
            );
        }
        let bundle = soro::emit_certora(&src).unwrap();
        assert!(
            bundle
                .rules()
                .iter()
                .any(|r| r.name == "__certora_method_flags")
        );
        assert!(
            bundle
                .requirements()
                .iter()
                .any(|r| r.id.method == "accounts"
                    && r.id.statement() == claim
                    && r.channel.label() == "runtime"
                    && r.reason == Some("Address ordering requires host tests"))
        );
        for method in ["accounts", "signed", "unsigned"] {
            let proved = bundle
                .rules()
                .iter()
                .flat_map(|r| &r.claims)
                .any(|id| id.method == method && id.statement() == claim);
            assert_eq!(proved, method != "accounts");
        }
    }
}

#[test]
fn wide_calls_observe_indexed_storage_frames_across_key_layouts() {
    let src = "contract Example {
        persistent bare[a: Address]: u256 key a
        persistent wrapped[a: Address]: u256 key [a]
        instance tagged[a: Address]: u256 key ['K', a]
        instance raw[a: Address]: u256 key a
        temporary untouched[a: Address]: u256 key a
        persistent numbers[i: u64]: u32 key i
        pub fn first(a: Address, n: u256) { write bare[a] = n }
        pub fn second(a: Address, n: u256) { write wrapped[a] = n }
        pub fn third(a: Address, n: u256) { write tagged[a] = n }
        pub fn fourth(a: Address, n: u256) { write raw[a] = n }
    }";
    let report = Project::new("indexed-frames", src).check(&["--cases", "4"], true);
    let frames: Vec<_> = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| {
            row["claim"]
                .as_str()
                .unwrap()
                .starts_with("ensures unchanged")
        })
        .collect();
    assert_eq!(frames.len(), 4 * 6);
    for row in frames {
        let name = row["method"].as_str().unwrap();
        assert_eq!(row["channel"], "runtime");
        assert_eq!(row["host"], "tested", "{row}");
        assert_eq!(row["observations"], report["coverage"][name]["success"]);
    }
}

#[test]
fn writing_a_singleton_does_not_change_indexed_entries_with_the_same_tag() {
    let src = "contract Example {
        persistent singleton: u32 key ['K']
        persistent indexed[user: Address]: u32 key ['K', user]
        pub fn put(n: u32) { write singleton = n }
    }";
    let report = Project::new("singleton", src).check(&[], true);
    let successes = report["coverage"]["put"]["success"].as_u64().unwrap();
    assert!(successes > 0);
    let claim = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["claim"] == "ensures unchanged(indexed)")
        .unwrap();
    assert_eq!(claim["observations"], successes);
}

#[test]
fn reads_use_the_state_after_the_index_is_evaluated() {
    let src = r#"contract Example {
        persistent x[account: Address]: u32 key ['x', account]
        persistent y[account: Address]: Address key ['y', account]
        fn seed(a: Address) -> Address { write x[a] = 1; return a }
        fn set(a: Address) -> Address { write y[a] = a; return a }
        pub fn get(a: Address) -> u32 { return read x[seed(a)] ?? 0 }
        pub fn lookup(a: Address) -> Address { return read y[set(a)] else trap }
    }
    test "initializing keys" {
        let a = env::address(1)
        assert get(a) == 1
        assert lookup(a) == a
    }"#;
    soro::run_tests(src).unwrap();
    let report = Project::new("indices", src).check(&[], true);
    assert_eq!(report["partial"], serde_json::json!(["get", "lookup"]));
}

#[test]
fn evaluated_operands_cannot_hide_helper_writes() {
    let src = r#"contract Example {
        interface Other { fn send(n: u32) }
        persistent x: u32
        fn bump() -> u32 { write x = 1; return 1 }
        pub fn publish() { emit(topics: ['done'], data: bump()) }
        pub fn send(to: Address) { call Other(to).send(bump() + 1) }
        pub fn renew() {
            if exists x { extend x to 100 threshold bump() }
        }
        pub fn replace() { write x = bump() + 1 }
    }
    test "exercise operands" {
        assert publish() == unit
        let other = env::address(2)
        env::mock(other, 'send', [2], unit)
        assert send(other) == unit
        assert renew() == unit
        assert replace() == unit
        assert env::read('Persistent', 'x') == 2
    }"#;
    soro::run_tests(src).unwrap();
    let report = Project::new("operands", src).check(&[], true);
    for name in ["publish", "send", "renew", "replace"] {
        assert!(
            report["partial"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v == name),
            "{name}"
        );
    }
}

#[test]
fn present_storage_skips_the_overflowing_default() {
    let src = r#"contract Example {
        instance x: u32
        init() { write x = 1 }
        pub fn value(n: u32) -> u32 { return read x ?? n + 1 }
    }
    test "present" { assert value(4294967295) == 1 }"#;
    soro::run_tests(src).unwrap();
    let report = Project::new("lazy", src).check(&[], true);
    assert_eq!(report["partial"][0], "value");
}

#[test]
fn reserved_calls_cannot_redeploy_or_supply_constructor_coverage() {
    let source = r#"contract Example {
        instance x: u32
        init(n: u32) { write x = n }
        pub fn get() -> u32 { return read x ?? 0 }
    }
    test "reserved" {
        assert env::init(7) == unit
        assert env::try_call('__constructor', 8) != unit
        _ = env::fails(env::invoke_at(self, '__constructor', 9))
        assert get() == 7
    }"#;
    let report = Project::new("reserved", source).check(&["--cases", "1"], true);
    let ctor = &report["coverage"]["__constructor"];
    assert_eq!(ctor["success"], 2);
    assert_eq!(ctor["rejections"], serde_json::json!({}));
}

#[test]
fn exhausted_calls_keep_costs_rollback_and_limits_for_the_next_call() {
    let src = r#"contract Example {
        instance count: u32
        view fn inc(n: u32, i: u32) -> u32 { return n + 1 }
        pub fn slow(n: u32) -> u32 {
            write count = n
            return repeat(n, 0, inc)
        }
        pub fn get() -> u32 { return read count ?? 0 }
    }
    test "budget" {
        let exhausted = env::xdr("000000020000000700000005")
        assert env::fails(slow(10000000)) == exhausted
        assert get() == 0
        assert slow(3) == 3
        assert env::try_call('slow', 10000000) == exhausted
        assert get() == 3
    }"#;
    let report = Project::new("exhausted", src).check(&["--cases", "1"], true);
    let slow = &report["coverage"]["slow"];
    assert_eq!(
        slow["rejections"]["Error(Budget(ExceededLimit))"], 2,
        "{slow}"
    );
    // The VM can run out of fuel just before the next instruction block.
    // Its actual charge (99,999,975 here) must survive the budget reset.
    assert!(slow["max_cpu"].as_i64().unwrap() > 99_000_000, "{slow}");
}

#[test]
fn explicit_calls_check_other_instances_of_the_same_code() {
    let src = r#"contract Example {
        spec { value(n) { ensures result == n } }
        pub fn value(n: u32) -> u32 { return n + 1 }
    }
    test "second instance" {
        let other = env::address(2)
        env::deploy(other, "self")
        assert env::invoke_at(other, 'value', 1) == 2
    }"#;
    let error = soro::run_tests(src).unwrap_err();
    assert!(error.contains("violated ensures result == n"), "{error}");
}

#[test]
fn call_results_use_the_executed_implementation_for_record_fields() {
    let source = "contract Example {
        struct Item { length: u32 }
        event Value('value') single { item: Item }
        pub fn value() -> Item { return Item(length: 12) }
        pub fn log(user: Address, item: Item) { auth user; emit Value(item) }
        pub fn install(hash: Bytes32) -> Item {
            upgrade hash
            emit Value(Item(length: 21))
            return Item(length: 21)
        }
    }";
    let p = Project::new("call-result-schema", source);
    fs::write(
        p.0.join("other.soro"),
        "contract Other {
            event Value('value') single { table: [Symbol: u32] }
            pub fn value() -> [Symbol: u32] { return ['length': 99] }
            pub fn log(user: Address, table: [Symbol: u32]) { auth user; emit Value(table) }
        }",
    )
    .unwrap();
    let test = r#"test "address and implementation" {
        let root = self
        let other = address(2)
        let peer = address(3)
        init()
        deploy(peer, "self")
        deploy(other, "other.soro")
        assert invoke_at(peer, 'value').length == 12
        mock auth
        invoke_at(peer, 'log', address(1), ['length': 12])
        assert events[0][2].length == 12
        assert auths[0][1][2][1].length == 12
        invoke_at(other, 'log', address(1), ['length': 99])
        assert events[0][2].length == 1
        assert auths[0][1][2][1].length == 1
        target(other)
        assert value().length == 1
        assert try_call('value')['length'] == 99
        assert invoke_at(root, 'value').length == 12
        target(root)
        assert install(wasm_hash("other.soro")).length == 21
        assert events[0][2].length == 21
        assert value().length == 1
        log(address(1), ['length': 99])
        assert events[0][2].length == 1
        assert auths[0][1][2][1].length == 1
    }"#;
    fs::write(p.0.join("main.test.soro"), test).unwrap();
    assert_eq!(soro::run_test_file(&p.0.join("main.soro")).unwrap(), 1);
}

#[test]
fn sparse_record_bindings_preserve_declared_fields_and_optional_absence() {
    let source = "contract Sparse {
        struct Row { length: u32, tag: u32? }
        event Seen('seen') single { r: Row }
        pub fn log(who: Address, r: Row) { auth who; emit Seen(r) }
        pub fn measure(r: Row) -> u32 { return r.length }
    }
    test \"sparse observations\" {
        mock auth
        log(address(1), ['length': 42, 'extra': 7])
        assert events[0][2].length == 42
        assert auths[0][1][2][1].length == 42
        assert measure(['length': 42]) == 42
        let row: Row = ['length': 42]
        let updated: Row = row.with('length', 43)
        assert updated.length == 43
    }";
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    let unknown = "contract Sparse {
        struct Row { length: u32, tag: u32? }
        pub fn noop() {}
    }
    test \"unknown update\" {
        let row: Row = ['length': 42]
        let bad: Row = row.with('extra', 1)
        assert bad.length == 42
    }";
    let error = soro::run_tests(unknown).unwrap_err();
    assert!(error.contains("expected Row"), "{error}");

    let exact = "contract Exact {
        struct Row { length: u32, tag: u32? }
        pub fn same(a: Row, b: Row) -> bool { return a == b }
    }
    test \"exact arguments\" {
        let row: Row = ['length': 1]
        assert same(row, row)
    }";
    let error = soro::run_tests(exact).unwrap_err();
    assert!(error.contains("expected Row"), "{error}");
}

#[test]
fn guarded_storage_observations_only_evaluate_live_keys() {
    let src = "contract Example {
        persistent n[id: u32]: u32 key ['n', id]
        pub fn put(x: u32) { if x > 0 { write n[x - 1] = 1 } }
        spec { put(x) {
            ensures x == 0 || exists n[x - 1]
            ensures (x > 0 && exists n[x - 1]) == (x > 0)
        } }
    }";
    let tests = r#"test "guarded" { assert put(0) == unit; assert put(1) == unit }"#;
    assert_eq!(soro::run_tests(&format!("{src}\n{tests}")).unwrap(), 1);
    let p = Project::new("guarded-keys", src);
    assert_eq!(p.check(&[], true)["coverage"]["put"]["success"], 6);
    for (change, expected) in [
        (src.replace("|| exists", "|| !exists"), "violated ensures"),
        (src.replace("&& exists", "&& !exists"), "violated ensures"),
        (
            src.replace("x == 0 || ", ""),
            "key outside wire range for u32: -1",
        ),
    ] {
        let error = soro::run_tests(&format!("{change}\n{tests}")).unwrap_err();
        assert!(
            error.contains(expected) && error.contains("put:"),
            "{error}"
        );
        fs::write(p.0.join("main.soro"), &change).unwrap();
        let error = p.verify_error();
        assert!(
            error.contains(expected) && error.contains("put:"),
            "{error}"
        );
    }
}

#[test]
fn shrink_a_stateful_failure_without_losing_its_setup() {
    let source = "contract Example {
        instance enabled: bool
        spec { status() { ensures !result } }
        pub fn unrelated() -> u32 { return 1 }
        pub fn enable() { write enabled = true }
        pub fn status() -> bool { return read enabled ?? false }
    }";
    let p = Project::new("shrink", source);
    p.check(&[], false);
    let test = fs::read_to_string(p.0.join("target/verification/Example/counterexample.test.soro"))
        .unwrap();
    assert!(!test.contains("unrelated"));
    assert!(test.contains("enable") && test.contains("status"));
    assert!(p.replay(source).contains("violated ensures"));
}

#[test]
fn replay_companions_reproduce_property_and_native_claim_failures() {
    let native = "contract Example {
        spec { value(n) { ensures result != n } }
        pub fn value(n: u32) -> u32 { return n }
    }";
    for (source, companion, failure) in [
        (
            ID,
            r#"test "wrong" (n: u32) { assert value(n) != n }"#,
            "assertion failed",
        ),
        (native, "", "violated ensures"),
    ] {
        let p = Project::new("replay-claims", source);
        let path = p.0.join("main.test.soro");
        fs::write(&path, companion).unwrap();
        let report = p.check(&[], false);
        let test =
            fs::read_to_string(p.0.join(report["counterexample"].as_str().unwrap())).unwrap();
        assert!(test.starts_with("test "), "{test}");
        fs::write(path, test).unwrap();
        let error = soro::run_test_file(&p.0.join("main.soro")).unwrap_err();
        assert!(error.contains(failure), "{error}");
    }
}

#[test]
fn replay_preserves_record_fields_named_length() {
    let source = "contract Example {
        struct Item { length: u32 }
        pub fn value(row: Item) -> u32 { return row.length }
    }";
    let p = Project::new("replay-record", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "zero length" (row: Item) { assert row.length != 0 }"#,
    )
    .unwrap();
    p.check(&[], false);
    let error = p.replay(source);
    assert!(error.contains("assertion failed"), "{error}");
}

#[test]
fn quick_checks_only_the_static_baseline() {
    let p = Project::new("audit", ID);
    fs::write(p.0.join("main.spec.lock"), "not a valid proof").unwrap();
    let report = p.check(&[], true);
    assert_eq!(report["spec_lock"], "not checked");
    fs::write(p.0.join("main.audit.lock"), "out of date").unwrap();
    let report = p.check(&[], false);
    assert_eq!(report["audit_lock"], "changed");
}

#[test]
fn property_types_are_checked_before_sampling_against_the_selected_fixture() {
    let p = Project::new("property-types", ID);
    let companion = p.0.join("main.test.soro");
    for ty in ["Unit?", "Any?", "[Missing]"] {
        let property = format!(r#"test "bad" (x: {ty}) {{ assert x == x }}"#);
        fs::write(&companion, &property).unwrap();
        let error = soro::run_tests(&format!("{ID}\n{property}")).unwrap_err();
        assert!(
            error.contains("invalid type for test parameter x"),
            "{error}"
        );
        let report = p.check(&["--cases", "1"], false);
        assert_eq!(report["errors"][0], error);
        assert!(report["counterexample"].is_null());
    }
    let property = r#"fixture extra { struct Item { amount: u32 } }
        test "fixture" (x: Item) with extra { assert x.amount == x.amount }"#;
    fs::write(companion, property).unwrap();
    assert_eq!(soro::run_tests(&format!("{ID}\n{property}")).unwrap(), 1);
    assert_eq!(
        p.check(&["--cases", "1"], true)["runs"]["property_cases"],
        1
    );
}

#[test]
fn recursive_values_work_in_properties_and_automatic_exploration() {
    let source = "contract Example {
        struct Node { next: Node? }
        struct Row { nodes: [Row], by_id: [u32: Row] }
        union Tree { Pair(Tree, Tree), Leaf(u32) }
        init(n: Node) {}
        pub fn echo(x: Row) -> Row { return x }
        pub fn tree(t: Tree) -> Tree { return t }
    }";
    let p = Project::new("recursive-values", source);
    let report = p.check(&[], true);
    assert_eq!(report["unsupported"], serde_json::json!({}));
    for name in ["echo", "tree"] {
        assert_eq!(report["coverage"][name]["success"], 6);
    }
    let companion = p.0.join("main.test.soro");
    let property = r#"test "recursive" (n: Node, x: Row, t: Tree) {
        init(n)
        assert echo(x) == x
        assert tree(t) == t
    }"#;
    fs::write(&companion, property).unwrap();
    let options = ["--seed", "42", "--cases", "32"];
    assert_eq!(p.check(&options, true)["runs"]["property_cases"], 32);
    fs::write(
        &companion,
        property.replace("tree(t) == t", "n.next == unit"),
    )
    .unwrap();
    let report = p.check(&options, false);
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("seed 42 case 1")
    );
    assert_eq!(report["errors"], p.check(&options, false)["errors"]);
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("let t: Tree = ['Leaf', 0]")
    );
    assert!(p.replay(source).contains("expected Void"));
}

#[test]
fn shrinking_a_sequence_uses_the_smallest_recursive_variant() {
    let source = "contract Example {
        union Tree { Pair(Tree, Tree), Leaf(u32) }
        init(tree: Tree) {}
        pub fn check(t: Tree, n: u32) -> bool { return n != 1 }
        spec { check(t, n) { ensures result } }
    }";
    let p = Project::new("shrink-tree", source);
    let report = p.check(&[], false);
    let test = fs::read_to_string(p.0.join(report["counterexample"].as_str().unwrap())).unwrap();
    assert!(test.contains("env::init(['Leaf', 0])"), "{test}");
    assert!(test.contains("'check', ['Leaf', 0], 1"), "{test}");
    assert!(p.replay(source).contains("check: violated ensures result"));
}

#[test]
fn unsupported_shrink_candidates_keep_the_failing_property_input() {
    let source = "contract Example {
        union Choice { Both(u32, u32), Pair(u32, u32), Small(Bytes65537) }
        pub fn ping() {}
    }";
    let p = Project::new("shrink-unsupported", source);
    for (ty, original) in [("Choice", "['Both', 0, 0]"), ("Bytes65537?", "unit")] {
        fs::write(
            p.0.join("main.test.soro"),
            format!(r#"test "fail" (arg: {ty}) {{ assert false }}"#),
        )
        .unwrap();
        let report = p.check(&["--cases", "1"], false);
        let message = report["errors"][0].as_str().unwrap();
        assert!(
            message.contains(&format!("let arg: {ty} = {original}")),
            "{message}"
        );
        assert!(p.replay(source).contains("assertion failed"));
    }
}

#[test]
fn generator_reserves_later_fields_and_reports_impossible_inputs() {
    let source = "contract Example {
        struct Block {
            a: [[[u32]]], b: [[[u32]]], c: [[[u32]]], d: [[[u32]]],
            e: [[[u32]]], f: [[[u32]]], g: [[[u32]]], h: [[[u32]]]
        }
        struct Loop { next: Loop }
        pub fn identity(x: [Block], y: Block) -> Block { return y }
        pub fn impossible(x: Loop) {}
    }";
    let p = Project::new("generator-budget", source);
    let path = p.0.join("main.test.soro");
    fs::write(
        &path,
        r#"test "wide" (x: [Block], y: Block) { assert identity(x, y) == y }"#,
    )
    .unwrap();
    let report = p.check(&["--cases", "64"], true);
    assert_eq!(report["runs"]["property_cases"], 64);
    assert_eq!(report["coverage"]["identity"]["success"], 70);
    let reason = report["unsupported"]["impossible"].as_str().unwrap();
    assert!(
        reason.contains("cannot generate x: Loop") && reason.contains("512 nodes"),
        "{reason}"
    );
    let bad = r#"test "no base case" (x: Loop) { assert x == x }"#;
    fs::write(&path, bad).unwrap();
    let error = soro::run_tests(&format!("{source}\n{bad}")).unwrap_err();
    assert_eq!(error, format!("\"no base case\": {reason}"));
    let report = p.check(&[], false);
    assert_eq!(report["errors"][0], error);
    assert!(report["counterexample"].is_null());
}

#[test]
fn generated_record_fields_vary_independently_of_later_arguments() {
    let source = "contract Example {
        struct Item { amount: u32 }
        pub fn amount(item: Item) -> u32 { return item.amount }
    }";
    let p = Project::new("record-property", source);
    let companion = p.0.join("main.test.soro");
    let property = r#"test "independent" (item: Item, other: u32) {
        assert amount(item) == other
    }"#;
    fs::write(&companion, property).unwrap();

    // The first five unsigned rows deliberately use the same boundary everywhere.
    assert_eq!(
        p.check(&["--cases", "5"], true)["runs"]["property_cases"],
        5
    );
    let options = ["--seed", "42", "--cases", "32"];
    let report = p.check(&options, false);
    let error = report["errors"][0].as_str().unwrap();
    assert!(
        error.contains("seed 42 case ") && error.contains("@amount returned"),
        "{error}"
    );
    assert_eq!(p.check(&options, false)["errors"], report["errors"]);
    assert!(p.replay(source).contains("@amount returned"));

    fs::write(&companion, property.replace("== other", "== item.amount")).unwrap();
    assert_eq!(p.check(&options, true)["runs"]["property_cases"], 32);
}

#[test]
fn generated_choices_and_collection_lengths_can_differ() {
    let source = "contract Example {
        enum Color { Red, Blue }
        enum Code: u32 { Low = 1, High = 42 }
        union Change { Clear, Set(u32) }
        pub fn ping() {}
    }";
    for (ty, equality) in [
        ("Symbol", "a == b"),
        ("u32?", "(a == unit) == (b == unit)"),
        ("Color", "a == b"),
        ("Code", "a == b"),
        ("Change", "a[0] == b[0]"),
        ("[u32]", "a.length == b.length"),
        ("[Symbol: u32]", "a.length == b.length"),
        ("Bytes", "a.length == b.length"),
        ("String", "a == b"),
    ] {
        let property = format!(r#"test "equal" (a: {ty}, b: {ty}) {{ assert {equality} }}"#);
        let error = soro::run_tests(&format!("{source}\n{property}")).expect_err(&property);
        assert!(
            error.contains(" returned ") && error.contains(", expected "),
            "{property}: {error}"
        );
    }
    // Choosing one symbol per row collapsed every nonempty map to a single key.
    let property = r#"test "singleton" (m: [Symbol: u32]) { assert m.length <= 1 }"#;
    let error = soro::run_tests(&format!("{source}\n{property}")).unwrap_err();
    assert!(error.contains("assertion failed: Bool(false)"), "{error}");
}

#[test]
fn generated_cases_are_replayable_and_require_a_witness() {
    let p = Project::new("properties", ID);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "identity" (n: u32) {
        assume n > 0
        assert value(n) == 0
    }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    assert!(report["errors"][0].as_str().unwrap().contains("case 1"));
    let err = p.replay(ID);
    assert!(err.contains("expected U32(0)"), "{err}");
    assert!(
        soro::run_tests(&format!(
            "{ID}\ntest \"empty\" (x: u32) {{ assume x != x\n assert true }}"
        ))
        .unwrap_err()
        .contains("discarded")
    );
}

#[test]
fn property_replay_only_rewrites_assumption_statements() {
    let p = Project::new("assumption-replay", ID);
    let path = p.0.join("main.test.soro");
    fs::write(
        &path,
        r#"test "a quoted \"name\"" (assume: u32) {
            assume assume > 0
            assume assume < 10
            for i in 1 { assert value(assume) == 0 }
        }
        test "unrelated" { assert true }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    let replay = fs::read_to_string(p.0.join(report["counterexample"].as_str().unwrap())).unwrap();
    assert!(
        replay.contains(r#"test "regression: a quoted \"name\"""#),
        "{replay}"
    );
    assert_eq!(replay.matches("assert assume").count(), 2, "{replay}");
    assert!(!replay.contains("unrelated"));
    let error = p.replay(ID);
    assert!(
        error.contains("@value returned U32(1), expected U32(0)"),
        "{error}"
    );

    fs::write(path, replay.replace("== 0", "== 1")).unwrap();
    assert_eq!(
        soro::run_named_tests(&p.0.join("main.soro")).unwrap(),
        [r#"regression: a quoted \"name\""#]
    );
}

#[test]
fn shrinking_preserves_the_failing_assertion_on_one_line_and_in_loops() {
    let p = Project::new("assertion-site", ID);
    for body in [
        "assert a == b; assert a != 4294967295",
        "for i in 2 { assert a == b; assert a != 4294967295 }",
    ] {
        fs::write(
            p.0.join("main.test.soro"),
            format!(r#"test "property" (a: u32, b: u32) {{ {body} }}"#),
        )
        .unwrap();
        let report = p.check(&[], false);
        let msg = report["errors"][0].as_str().unwrap();
        assert!(msg.contains("let a: u32 = 4294967295"), "{msg}");
        assert!(msg.contains("let b: u32 = 4294967295"), "{msg}");
        let replay = p.replay(ID);
        for error in [msg, &replay] {
            assert!(error.contains("assertion failed: Bool(false)"), "{error}");
        }
    }
}

#[test]
fn shrinking_preserves_assertions_over_call_errors_and_updates_the_message() {
    let source = "contract Example {
        errors { Denied = 1 }
        pub fn value(n: u32) -> u32 { check n == 4294967295 else Denied; return n }
    }";
    let p = Project::new("assertion-kind", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "property" (a: u32, b: u32, c: u32) {
            assume c == 4294967295
            for i in 2 {
                assert value(a) == b % 2
            }
        }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(msg.contains("let a: u32 = 4294967295"), "{msg}");
    assert!(msg.contains("let b: u32 = 0"), "{msg}");
    let replay = p.replay(source);
    for error in [msg, &replay] {
        assert!(
            error.contains("i=0: @value returned U32(4294967295), expected U32(0)"),
            "{error}"
        );
    }
}

#[test]
fn shrinking_cannot_move_a_rejection_to_another_call_in_the_assertion() {
    let source = "contract Example {
        errors { Denied = 1 }
        pub fn value(n: u32) -> u32 { check n != 4294967295 else Denied; return n }
    }";
    let p = Project::new("invocation-site", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "property" (a: u32, b: u32) { assert value(a) == value(b) }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(
        msg.contains("let a: u32 = 4294967295") && msg.contains("let b: u32 = 0"),
        "{msg}"
    );
    assert!(p.replay(source).contains("value: Error(Contract"));
}

#[test]
fn dependencies_reject_fixtures_in_the_contract_file() {
    let project = Project::new("dependency-fixture", ID);
    let child = project.0.join("child.soro");
    let contract = "contract Child { init() {} }";
    let fixture = "fixture extra { pub fn helper() {} }";
    fs::write(&child, format!("{contract}\n{fixture}")).unwrap();
    let check = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&project.0)
        .args(["check", "child.soro"])
        .output()
        .unwrap();
    assert!(!check.status.success());
    let diagnostic = String::from_utf8(check.stderr).unwrap();
    assert_eq!(
        diagnostic.trim(),
        "child.soro:2:1: unexpected tokens after contract"
    );
    let main = project.0.join("main.soro");
    fs::write(
        main.with_extension("test.soro"),
        r#"test "upload" { _ = wasm_hash("child.soro"); assert true }
           test "deploy" { deploy(address(2), "child.soro"); assert true }"#,
    )
    .unwrap();
    let errors = soro::run_test_file(&main).unwrap_err();
    assert_eq!(errors.matches(diagnostic.trim()).count(), 2, "{errors}");

    fs::write(&child, contract).unwrap();
    fs::write(child.with_extension("test.soro"), fixture).unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 2);
}

#[test]
fn foreign_deployments_replace_observations_without_claiming_root_coverage() {
    let project = Project::new(
        "dependency-observations",
        r#"contract Example {
            event Started('start') { who: Address }
            pub fn start(who: Address) { auth who; emit Started(who) }
        }
        test "child constructors" {
            let who = account(1)
            let hash = wasm_hash("child.soro")
            mock auth
            start(who)
            assert auths == [who authorizes self.start(who)]
            assert events == [Started(who)]
            deploy(address(2), "child.soro", 0)
            assert events == []
            assert auths == []
            assert observed('deployment') && observed('success')
            let code = observed('code')
            assert code[0][0] == unit && code[1][0] == hash
            deploy(address(3), "child.soro", 7)
            assert events == [[address(3), ['child'], ['n': 7]]]
            // The host wraps constructor rejection as Context/InvalidAction.
            assert fails(deploy(address(4), "child.soro", 8)) == xdr("000000020000000200000006")
            assert observed('deployment') && !observed('success')
            assert observed('before') == observed('storage')
            assert events == [] && auths == []
        }"#,
    );
    fs::write(
        project.0.join("child.soro"),
        "contract Child {
            errors { Denied = 1 }
            event Created('child') { n: u32 }
            init(n: u32) {
                if n > 0 { emit Created(n) }
                check n < 8 else Denied
            }
        }",
    )
    .unwrap();
    assert_eq!(
        soro::run_test_file(&project.0.join("main.soro")).unwrap(),
        1
    );
    let report = project.check(&["--cases", "1"], true);
    assert_eq!(report["runs"]["foreign_calls_skipped"], 3);
}

#[test]
fn dependency_constructors_enforce_mocks_at_the_deploy_expression() {
    let project = Project::new("constructor-mock", ID);
    let path = project.0.join("main.soro");
    let child = project.0.join("child.soro");
    let companion = path.with_extension("test.soro");
    let source = "contract Child {
        interface Peer { fn bar() }
        init(peer: Address) { call Peer(peer).bar() }
    }";
    fs::write(&child, source).unwrap();
    let test = r#"
test "deploy" {
    let peer = env::address(1)
    env::mock(peer, 'foo', [], unit)
    _ = env::fails(env::deploy(env::address(2), "./child.soro", peer))
    assert true
}"#;
    fs::write(&companion, test).unwrap();
    let error = soro::run_test_file(&path).unwrap_err();
    assert!(
        error.starts_with("\"deploy\" companion:5:20: unexpected mock call"),
        "{error}"
    );
    assert!(error.contains("bar"), "{error}");
    assert_eq!(project.check(&[], false)["errors"][0], error);

    // A matched mock may intentionally fail the constructor.
    fs::write(
        &companion,
        test.replace("'foo', [], unit", "'bar', [], env::error(7)"),
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 1);
    for args in [&[][..], &["main.soro"], &["./main.soro"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&project.0)
            .arg("test")
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(project.check(args, true)["runs"]["examples"], 1);
    }
}

#[test]
fn shrinking_preserves_mock_declarations_and_methods_at_reset_and_completion() {
    let p = Project::new("mock-site", ID);
    let queued = "env::mock(peer, 'foo', [], unit)
                  env::mock(peer, 'foo', [], unit)
                  assert a != 4294967295 || env::invoke_at(peer, 'foo') == unit";
    for (setup, call, reason) in [
        (queued, "", "unused mock"),
        (
            queued,
            "_ = env::fails(env::invoke_at(peer, 'bar'))",
            "unexpected mock",
        ),
        (queued, "_ = env::invoke_at(peer, 'bar')", "unexpected mock"),
        (
            "env::mock(peer, 'foo', [], unit)",
            "_ = if a == 4294967295 { env::fails(env::invoke_at(peer, 'bar')) } else { env::fails(env::invoke_at(peer, 'bar')) }",
            "unexpected mock",
        ),
        ("env::mock(peer, method, [], unit)", "", "unused mock"),
        (
            "env::mock(peer, 'foo', [], unit)",
            "_ = env::fails(env::invoke_at(peer, method))",
            "unexpected mock",
        ),
    ] {
        for reset in ["", "env::reset()"] {
            let test = format!(
                r#"test "property" (a: u32, b: u32) {{
                assume b == 4294967295
                let peer = env::address(1)
                let method = if a == 4294967295 {{ 'bar' }} else {{ 'baz' }}
                {setup}
                {call}
                {reset}
                assert true
            }}"#
            );
            fs::write(p.0.join("main.test.soro"), &test).unwrap();
            let report = p.check(&[], false);
            let msg = report["errors"][0].as_str().unwrap();
            assert!(
                msg.contains(reason) && msg.contains("let a: u32 = 4294967295"),
                "{test}\n{msg}"
            );
            let replay = p.replay(ID);
            assert!(replay.contains(reason), "{test}\n{replay}");
        }
    }
}

#[test]
fn property_shrinking_preserves_errors_on_both_sides_of_comparisons() {
    let source = "contract Example {
        errors { Bad = 8 }
        pub fn ping(x: u32) -> u32 {
            check x != 4294967295 else Bad
            return 1 / x
        }
    }";
    let p = Project::new("property-error-comparison", source);
    for (comparison, diagnostic) in [
        (
            "fails(ping(a)) == error(7)",
            "returned Error(Contract(8)), expected Error(Contract(7))",
        ),
        (
            "error(7) == fails(ping(a))",
            "returned Error(Contract(7)), expected Error(Contract(8))",
        ),
        (
            "fails(ping(a)) != fails(ping(a))",
            "both sides equal Error(Contract(8))",
        ),
    ] {
        fs::write(
            p.0.join("main.test.soro"),
            format!(
                r#"test "error" (a: u32, b: u32) {{
                    assume b == 4294967295
                    assert {comparison}
                }}"#
            ),
        )
        .unwrap();
        let report = p.check(&[], false);
        let error = report["errors"][0].as_str().unwrap();
        assert!(error.contains("let a: u32 = 4294967295"), "{error}");
        for message in [error, &p.replay(source)] {
            assert!(message.contains(diagnostic), "{comparison}: {message}");
        }
    }
}

#[test]
fn property_shrinking_preserves_nested_and_previously_bound_rejections() {
    let source = "contract Example {
        errors { Bad = 8 }
        pub fn ping(x: u32) -> u32 {
            check x != 4294967295 else Bad
            return 1 / x
        }
        pub fn other() { check false else Bad }
    }";
    let p = Project::new("nested-rejections", source);
    for body in [
        "assert [fails(ping(a))] == [error(7)]",
        "assert !(fails(ping(a)) != error(7))",
        "assert same_value(try_call('ping', a), error(7))",
        "let caught = fails(ping(a)); assert same_value(caught, error(7))",
        "let caught = if a == 4294967295 { fails(ping(a)) } else { fails(other()) }
         assert caught == error(7)",
        "let expected = if a == 4294967295 { error(7) } else { error(6) }
         assert fails(other()) == expected",
        "init_at(address(5))
         let caught = if a == 4294967295 { fails(init_at(address(5))) } else { error(1) }
         assert caught == error(2) && true",
    ] {
        fs::write(
            p.0.join("main.test.soro"),
            format!(
                r#"test "nested" (a: u32, b: u32, c: u32) {{
                    assume b == 4294967295
                    {body}
                }}"#
            ),
        )
        .unwrap();
        let report = p.check(&[], false);
        let error = report["errors"][0].as_str().unwrap();
        assert!(error.contains("let a: u32 = 4294967295"), "{body}: {error}");
        assert!(error.contains("let c: u32 = 0"), "{body}: {error}");
        let replay = p.replay(source);
        assert!(!replay.contains("ArithDomain"), "{body}: {replay}");
    }
}

#[test]
fn shrinking_keeps_rejections_at_the_same_call_site() {
    let source = "contract Example {
        errors { Bad = 1 }
        pub fn f(n: u32) -> u32 { check n == 0 else Bad; return n }
    }";
    let p = Project::new("rejection-site", source);
    for body in [
        "let first = try_call('f', a); let second = try_call('f', 1 - a)
         assert [first, second] == [0, 0]",
        "assert [try_call('f', a), try_call('f', 1 - a)] == [0, 0]",
    ] {
        fs::write(
            p.0.join("main.test.soro"),
            format!(
                r#"test "same method" (a: u32, b: u32, c: u32) {{
                assume b == 1
                {body}
            }}"#
            ),
        )
        .unwrap();
        let report = p.check(&[], false);
        let message = report["errors"][0].as_str().unwrap();
        assert!(message.contains("let a: u32 = 1"), "{message}");
        assert!(message.contains("let c: u32 = 0"), "{message}");
        let replay = p.replay(source);
        assert!(replay.contains("Error(Contract(1)), U32(0)"), "{replay}");
    }
}

#[test]
fn property_shrinking_preserves_claim_status_alongside_a_failed_assertion() {
    for (op, status) in [("!=", "refuted"), ("==", "tested")] {
        let claim = format!("ensures result {op} 4294967295");
        let source = format!(
            "contract Example {{
                spec {{ value(n) {{ {claim} }} }}
                pub fn value(n: u32) -> u32 {{ return n }}
            }}"
        );
        let p = Project::new("property-assertion-claim", &source);
        let companion = p.0.join("main.test.soro");
        fs::write(
            &companion,
            r#"test "property" (a: u32, b: u32) {
                assume b == 4294967295
                assert value(a) == 7
            }"#,
        )
        .unwrap();
        let original = p.check(&[], false);
        fs::copy(
            p.0.join(original["counterexample"].as_str().unwrap()),
            companion,
        )
        .unwrap();
        for report in [original, p.check(&[], false)] {
            let error = report["errors"][0].as_str().unwrap();
            assert!(
                error.contains("@value returned U32(4294967295), expected U32(7)"),
                "{error}"
            );
            let row = report["claims"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["claim"] == claim)
                .unwrap();
            assert_eq!(row["host"], status);
        }
    }
}

#[test]
fn property_shrinking_preserves_the_invariant_method_alongside_a_failed_assertion() {
    let source = "contract Example {
        instance n: u32
        spec { invariant (read n ?? 0) != 2 }
        pub fn first() { write n = 2 }
        pub fn second() { write n = 2 }
    }";
    let p = Project::new("property-assertion-invariant", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "property" (a: u32, b: u32) {
            assume b == 4294967295
            _ = if a == 4294967295 { first() } else { second() }
            assert false
        }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    let error = report["errors"][0].as_str().unwrap();
    assert!(error.contains("let a: u32 = 4294967295"), "{error}");
    for message in [error, &p.replay(source)] {
        assert!(
            message.contains("assertion failed") && message.contains("violated invariant"),
            "{message}"
        );
    }
}

#[test]
fn property_shrinking_keeps_inputs_when_an_observation_cannot_be_evaluated() {
    let source = "contract Example {
        persistent n: u32
        spec { invariant (read n ?? 0) != 2 }
        pub fn ping() {}
    }";
    let p = Project::new("property-observation-error", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "property" (a: u32, b: u32) {
            assume b == 4294967295
            init()
            store('Persistent', 'n', true)
            ping()
            assert a == 7
        }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    for message in [report["errors"][0].as_str().unwrap(), &p.replay(source)] {
        assert!(
            message.contains("U32(4294967295), expected U32(7)"),
            "{message}"
        );
        assert!(message.contains("ping: cannot evaluate"), "{message}");
    }
}

#[test]
fn property_shrinking_preserves_the_claim_on_the_same_method() {
    let source = "contract Example {
        spec { value(n) { ensures result > 1; ensures result != 4294967295 } }
        pub fn value(n: u32) -> u32 { return n }
    }";
    let p = Project::new("property-claim", source);
    fs::write(
        p.0.join("main.test.soro"),
        r#"test "property" (a: u32, b: u32) {
            assume b == 4294967295
            assert value(a) == a
        }"#,
    )
    .unwrap();
    let report = p.check(&[], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(msg.contains("let a: u32 = 4294967295"), "{msg}");
    let replay = p.replay(source);
    for error in [msg, &replay] {
        assert!(
            error.contains("violated ensures result != 4294967295"),
            "{error}"
        );
    }
}

#[test]
fn shrinking_keeps_the_method_that_violated_an_invariant_even_with_a_reference() {
    let source = "contract Example {
        instance n: u32
        spec { invariant (read n ?? 0) != 2 }
        pub fn setup() { write n = 1 }
        pub fn prepare() {
            if (read n ?? 0) == 0 { write n = 2 } else { write n = 3 }
        }
        pub fn finish() -> u32 {
            if (read n ?? 0) == 3 { write n = 2 }
            return 0
        }
    }";
    let p = Project::new("invariant-method", source);
    let reference = source.replace("return 0", "return 1");
    fs::write(
        p.0.join("reference.wasm"),
        soro::compile(&reference).unwrap(),
    )
    .unwrap();
    let report = p.check(&["--reference", "reference.wasm"], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(msg.contains("violated invariant"), "{msg}");
    let test = fs::read_to_string(p.0.join("target/verification/Example/counterexample.test.soro"))
        .unwrap();
    assert!(
        test.contains("'setup'") && test.contains("'finish'"),
        "{test}"
    );
    let replay = p.replay(source);
    assert!(replay.contains("violated invariant"), "{replay}");
}

#[test]
fn differential_shrinking_keeps_the_field_and_reports_the_replay_step() {
    let source = "contract Example {
        instance enabled: bool
        pub fn unrelated() {}
        pub fn enable() { write enabled = true }
        pub fn value(n: u32) -> u32 {
            if read enabled ?? false { return n }
            return 0
        }
    }";
    let reference = source
        .replace("return n", "return n + 1")
        .replace("return 0", "emit(topics: ['off'], data: n); return 0");
    let p = Project::new("differential-field", source);
    fs::write(
        p.0.join("reference.wasm"),
        soro::compile(&reference).unwrap(),
    )
    .unwrap();
    let report = p.check(&["--reference", "reference.wasm"], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(
        msg.contains("value at step 2") && msg.contains("outcome"),
        "{msg}"
    );
    let replay = p.replay(source);
    assert!(replay.contains("expected U32(1)"), "{replay}");
}

#[test]
fn differential_shrinking_cannot_reverse_which_contract_rejects() {
    let source = "contract Example {
        errors { Denied = 1 }
        instance enabled: bool
        pub fn enable() { write enabled = true }
        pub fn value() -> u32 { check (read enabled ?? false) else Denied; return 7 }
    }";
    let reference = source.replace("check (", "check !(");
    let p = Project::new("differential-direction", source);
    fs::write(
        p.0.join("reference.wasm"),
        soro::compile(&reference).unwrap(),
    )
    .unwrap();
    let report = p.check(&["--reference", "reference.wasm"], false);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(
        msg.contains("value at step 2: success U32(7) vs Error("),
        "{msg}"
    );
    let replay = p.replay(source);
    assert!(
        replay.contains("returned U32(7), expected Error("),
        "{replay}"
    );
}

#[test]
fn differential_shrinking_preserves_the_original_deletion_and_rejection() {
    let reference = "contract Example {
        errors { Denied = 7 }
        temporary flag: Unit
        persistent other: u32
        pub fn setup() { write flag = unit }
        pub fn change() {}
    }";
    for (original, unrelated, field) in [
        (
            "if exists flag { delete flag }",
            "else { write other = 1 }",
            "storage",
        ),
        (
            "check !exists flag else Denied",
            "; check false else trap",
            "success",
        ),
    ] {
        let change =
            |body: &str| reference.replace("change() {}", &format!("change() {{ {body} }}"));
        let source = change(&format!("{original} {unrelated}"));
        let p = Project::new("replay-original", &source);
        fs::write(
            p.0.join("reference.wasm"),
            soro::compile(reference).unwrap(),
        )
        .unwrap();
        let report = p.check(&["--reference", "reference.wasm"], false);
        let error = report["errors"][0].as_str().unwrap();
        assert!(
            error.contains(&format!("change at step 2: {field}")),
            "{error}"
        );
        if field == "success" {
            assert!(error.contains("Error(Contract(7))"), "{error}");
        }
        let test =
            fs::read_to_string(p.0.join(report["counterexample"].as_str().unwrap())).unwrap();
        assert!(test.contains("'setup'"));
        // Repairing only the other branch must leave the saved failure intact.
        assert_eq!(p.replay(&source), p.replay(&change(original)));
        soro::run_tests(&format!("{reference}\n{test}")).unwrap();
    }
}

#[test]
fn reference_upload_error_does_not_publish_a_candidate_only_replay() {
    let p = Project::new("reference-upload", ID);
    fs::write(p.0.join("reference.wasm"), b"\0asm\x01\0\0\0").unwrap();
    let report = p.check(&["--reference", "reference.wasm"], false);
    assert!(report["runs"]["generated_calls"].as_u64().unwrap() > 0);
    assert_eq!(report["runs"]["differential_calls"], 0);
    let msg = report["errors"][0].as_str().unwrap();
    assert!(
        msg.contains("reference execution") && msg.contains("missing metadata"),
        "{msg}"
    );
    assert!(report.get("counterexample").is_none(), "{report}");
    assert!(
        !p.0.join("target/verification/Example/counterexample.test.soro")
            .exists()
    );
}

#[test]
fn successful_calls_refute_native_claims_and_rejections_are_not_witnesses() {
    let source = "contract Example { spec { value(n) { ensures result == n } }
        pub fn value(n: u32) -> u32 { return n + 1 } }";
    let p = Project::new("claims", source);
    let report = p.check(&[], false);
    assert!(
        report["claims"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row["host"] == "refuted" && row["source"] == "explicit")
    );
    let err = p.replay(source);
    assert!(err.contains("violated ensures result == n"), "{err}");
    fs::write(
        p.0.join("main.soro"),
        "contract Example { errors { Denied = 1 } pub fn stop() { check false else Denied } }",
    )
    .unwrap();
    let report = p.check(&[], true);
    assert_eq!(report["no_success_observed"][0], "stop");
    assert_eq!(report["proof"], "not run");
}

#[test]
fn quick_retries_rejected_constructors_within_the_sequence_budget() {
    let source = "contract Example {
        errors { Bad = 1 }
        init(x: u32) { check x == 0 else Bad }
        pub fn value() -> u32 { return 1 }
    }";
    let p = Project::new("retry-init", source);
    let one = p.check(&["--cases", "1"], true);
    assert_eq!(one["runs"]["sequences"], 1);
    assert_eq!(one["runs"]["generated_calls"], 0);
    fs::write(p.0.join("ref.wasm"), soro::compile(source).unwrap()).unwrap();
    let report = p.check(&["--reference", "ref.wasm"], true);
    assert_eq!(report["runs"]["sequences"], 6);
    assert_eq!(report["coverage"]["__constructor"]["success"], 5);
    assert_eq!(report["runs"]["generated_calls"], 5);
    assert_eq!(report["runs"]["differential_calls"], 11);

    let reference = source.replace("return 1", "return 2");
    fs::write(p.0.join("ref.wasm"), soro::compile(&reference).unwrap()).unwrap();
    let report = p.check(&["--reference", "ref.wasm"], false);
    assert_eq!(report["runs"]["sequences"], 2);
    assert!(p.replay(source).contains("expected U32(2)"));

    let bad = source.replace("pub fn", "spec { value() { ensures result == 0 } } pub fn");
    fs::write(p.0.join("main.soro"), &bad).unwrap();
    let report = p.check(&[], false);
    assert_eq!(report["runs"]["sequences"], 2);
    assert!(p.replay(&bad).contains("violated ensures result == 0"));
}

#[test]
fn constructor_witness_must_work_in_the_generated_environment() {
    let source = r#"contract Example {
        errors { Bad = 1 }
        init(n: u32) { check n == ledger_sequence else Bad }
        pub fn ping() -> u32 { return 2 }
        spec { ping() { ensures result == 1 } }
    }
    test "late" {
        env::ledger(7, 35u64)
        assert init(7) == unit
    }"#;
    let p = Project::new("retry-example", source);
    // The fresh host starts at ledger zero. The example and the first
    // nonempty boundary both reject before the zero boundary succeeds.
    let first = p.check(&["--cases", "2"], true);
    assert_eq!(first["runs"]["generated_calls"], 0);
    let report = p.check(&["--cases", "3"], false);
    assert_eq!(report["runs"]["sequences"], 3);
    assert_eq!(report["runs"]["generated_calls"], 1);
    assert!(p.replay(source).contains("violated ensures result == 1"));
}

#[test]
fn differential_replay_checks_constructor_rejection_and_events() {
    let project = Project::new("init-replay", ID);
    for (body, expected) in [
        ("check false else Denied", "succeeded, expected failure"),
        ("emit(topics: ['ready'], data: 1)", "events returned"),
    ] {
        let reference = format!(
            "contract Example {{
            errors {{ Denied = 1 }}
            init() {{ {body} }}
            pub fn value(n: u32) -> u32 {{ return n }}
        }}"
        );
        fs::write(
            project.0.join("reference.wasm"),
            soro::compile(&reference).unwrap(),
        )
        .unwrap();
        let report = project.check(&["--reference", "reference.wasm"], false);
        assert!(
            report["errors"][0]
                .as_str()
                .unwrap()
                .contains("__constructor at step 0")
        );
        let err = project.replay(ID);
        assert!(err.contains(expected), "{err}");
        let test = fs::read_to_string(
            project
                .0
                .join("target/verification/Example/counterexample.test.soro"),
        )
        .unwrap();
        soro::run_tests(&format!("{reference}\n{test}")).unwrap();
    }
}

#[test]
fn differential_replay_checks_the_reference_ledger_without_the_reference_wasm() {
    let deletion = "contract Example {
        temporary flag: Unit
        pub fn unrelated() {}
        pub fn set() { write flag = unit }
        pub fn clear() { delete flag }
    }";
    let retained = deletion.replace("delete flag", "");
    for (reference, candidate, mismatch) in [
        (
            "contract Example { instance n: u32 init() { write n = 7 } pub fn unrelated() {} }",
            "contract Example { instance n: u32 init() { write n = 8 } pub fn unrelated() {} }",
            "__constructor at step 0: storage",
        ),
        (
            "contract Example { persistent n[a: Address]: u32 key ['N', a]
                pub fn put(a: Address) { auth a; write n[a] = 7 } }",
            "contract Example { persistent n[a: Address]: u32 key ['N', a]
                pub fn put(a: Address) { auth a; write n[a] = 8 } }",
            "put at step 1: storage",
        ),
        (deletion, &retained, "clear at step 2: storage"),
        (&retained, deletion, "clear at step 2: storage"),
        (
            "contract Example { persistent n: u32 pub fn touch() { write n = 1 } }",
            "contract Example { persistent n: u32 pub view fn touch() {} }",
            "touch at step 1: storage",
        ),
        (
            "contract Example { persistent n: u32
                pub fn put() { write n = 1; extend n to 9000 threshold 5000 } }",
            "contract Example { persistent n: u32
                pub fn put() { write n = 1; extend n to 8000 threshold 5000 } }",
            "put at step 1: storage",
        ),
        (
            "contract Example { pub fn renew() { extend instance to 9000 threshold 5000 } }",
            "contract Example { pub fn renew() { extend instance to 8000 threshold 5000 } }",
            "renew at step 1: code",
        ),
    ] {
        let project = Project::new("replay-ledger", candidate);
        let wasm = project.0.join("reference.wasm");
        fs::write(&wasm, soro::compile(reference).unwrap()).unwrap();
        let report = project.check(&["--reference", "reference.wasm"], false);
        assert!(
            report["errors"][0].as_str().unwrap().contains(mismatch),
            "{report}"
        );
        fs::remove_file(wasm).unwrap();
        let path = project.0.join("main.soro");
        let test =
            fs::read_to_string(project.0.join(report["counterexample"].as_str().unwrap())).unwrap();
        assert!(!test.contains("unrelated"));
        assert_eq!(test.matches("assert env::observed(").count(), 1, "{test}");
        let calls = 1 + test.matches("assert env::try_call(").count();
        assert_eq!(test.matches("assert auths ==").count(), calls);
        assert_eq!(test.matches("assert events ==").count(), calls);
        let field = mismatch.split_once(": ").unwrap().1;
        assert!(
            test.contains(&format!("assert env::observed('{field}')")),
            "{test}"
        );
        fs::write(path.with_extension("test.soro"), test).unwrap();
        let error = soro::run_test_file(&path).unwrap_err();
        assert!(error.contains("@env::observed returned"), "{error}");
        fs::write(&path, reference).unwrap();
        assert_eq!(soro::run_test_file(&path).unwrap(), 1);
    }
}

#[test]
fn nested_tag_differences_replay_as_exact_observations() {
    for (body, field) in [
        ("pub fn f() -> [u32] { return [7u32] }", "outcome"),
        (
            "pub fn f() { emit(topics: ['set'], data: [7u32]) }",
            "events",
        ),
        ("pub fn f(who: Address) { auth who for (7u32) }", "auth"),
        ("persistent n: u32 pub fn f() { write n = 7u32 }", "storage"),
    ] {
        let source = format!("contract Example {{ {body} }}");
        let reference = source.replace("u32", "u64");
        let project = Project::new("nested-tag-replay", &source);
        let wasm = project.0.join("reference.wasm");
        fs::write(&wasm, soro::compile(&reference).unwrap()).unwrap();
        let report = project.check(&["--reference", "reference.wasm"], false);
        assert!(
            report["errors"][0]
                .as_str()
                .unwrap()
                .contains(&format!("f at step 1: {field}")),
            "{report}"
        );
        let test =
            fs::read_to_string(project.0.join(report["counterexample"].as_str().unwrap())).unwrap();
        assert!(test.contains("env::same_value"), "{test}");
        fs::remove_file(wasm).unwrap();
        assert!(
            project
                .replay(&source)
                .contains("assertion failed: Bool(false)")
        );
        soro::run_tests(&format!("{reference}\n{test}")).unwrap();
    }
}

#[test]
fn incompatible_outcome_types_replay_with_exact_host_equality() {
    let source = "contract Example {
        pub fn unrelated() {}
        pub fn read_n() -> u32 { return 1 }
    }";
    let reference = source.replace("u32 { return 1", "u64 { return 1u64");
    let project = Project::new("replay-history", source);
    let wasm = "reader's reference.wasm";
    fs::write(project.0.join(wasm), soro::compile(&reference).unwrap()).unwrap();
    let report = project.check(
        &["--seed", "42", "--cases", "3", "--reference", wasm],
        false,
    );
    assert!(report.get("reference_history").is_none());
    let message = report["errors"][0].as_str().unwrap();
    assert!(message.contains("read_n at step 1: outcome"), "{message}");
    let test =
        fs::read_to_string(project.0.join(report["counterexample"].as_str().unwrap())).unwrap();
    assert!(test.contains("env::same_value") && !test.contains("unrelated"));
    let error = project.replay(source);
    assert!(error.contains("assertion failed: Bool(false)"), "{error}");
    soro::run_tests(&format!("{reference}\n{test}")).unwrap();
}

#[cfg(unix)]
#[test]
fn unavailable_import_during_replay_validation_keeps_a_reproducible_reference_history() {
    let source = r#"contract Example {
        use "./settings"
        pub fn unrelated() {}
        pub fn value() -> u32 { return BASE }
    }"#;
    let p = Project::new("replay-missing-import", source);
    let reference = source.replace(r#"use "./settings""#, "const BASE = 2");
    let wasm = "reader's reference.wasm";
    fs::write(p.0.join(wasm), soro::compile(&reference).unwrap()).unwrap();
    // The compiler can read the import, but clearing the previous run removes
    // its target before the generated test is parsed.
    let settings = p.0.join("settings.soro");
    let replay =
        p.0.join("target/verification/Example/counterexample.test.soro");
    let contents = "const BASE = 1\n";
    fs::create_dir_all(replay.parent().unwrap()).unwrap();
    fs::write(&replay, contents).unwrap();
    std::os::unix::fs::symlink(&replay, &settings).unwrap();
    let report = p.check(
        &["--seed", "42", "--cases", "3", "--reference", wasm],
        false,
    );
    let history = report["reference_history"].as_str().unwrap();
    assert!(history.contains("'value'") && !history.contains("unrelated"));
    assert!(report.get("counterexample").is_none() && !replay.exists());
    let message = report["errors"][0].as_str().unwrap();
    assert!(
        message.contains("requires the reference") && message.contains("cannot resolve"),
        "{message}"
    );
    let command = message.lines().last().unwrap();
    assert!(command.contains("--quick --seed 42 --cases 3"), "{command}");

    // Restore the original input and run the exact command from the report.
    fs::remove_file(&settings).unwrap();
    fs::write(settings, contents).unwrap();
    let bin = std::path::Path::new(env!("CARGO_BIN_EXE_soro"))
        .parent()
        .unwrap();
    let result = Command::new("/bin/sh")
        .current_dir(&p.0)
        .env("PATH", bin)
        .args(["-c", command])
        .output()
        .unwrap();
    assert!(!result.status.success());
    let mismatch = "differential mismatch: value at step 1: outcome U32(1) vs U32(2)";
    assert!(message.contains(mismatch), "{message}");
    assert!(
        String::from_utf8_lossy(&result.stderr).contains(mismatch),
        "{result:?}"
    );
    assert!(fs::read_to_string(replay).unwrap().starts_with("test "));
}

#[test]
fn upgrade_authority_follows_the_request_even_with_an_unrelated_owner() {
    let src = r#"contract Example {
        instance owner: Address
        instance governor: Address
        init(a: Address, b: Address) { write owner = a; write governor = b }
        pub fn upgrade(hash: Bytes32) {
            auth (read governor else trap)
            upgrade hash
        }
    }
    test "governor upgrades" {
        init(address(1), address(2))
        mock auth
        let hash = env::wasm_hash("next.soro")
        assert upgrade(hash) == unit
        assert env::observed('upgrade') == hash
    }"#;
    let project = Project::new("governor-upgrade", src);
    fs::write(project.0.join("next.soro"), ID).unwrap();
    assert_eq!(
        soro::run_test_file(&project.0.join("main.soro")).unwrap(),
        1
    );
    let lock = soro::Source::new(src, &project.0)
        .guarantees()
        .unwrap()
        .render_lock();
    assert!(lock.contains("ensures authorized(old(governor))"), "{lock}");
    assert!(lock.contains("ensures upgraded_to(hash)"), "{lock}");
    assert!(!lock.contains("authorized(old(owner))"), "{lock}");
}

#[test]
fn observations_include_the_upgrade_target_and_both_ledger_boundaries() {
    let project = Project::new(
        "observed-upgrade",
        r#"contract Example {
        pub fn replace(version: u32, hash: Bytes32) { upgrade hash }
    }
    test "upgrade" {
        let hash = env::wasm_hash("next.soro")
        assert env::init() == unit
        assert env::observed('upgrade') == unit
        let storage = env::observed('storage')
        let code = env::observed('code')
        assert replace(2, hash) == unit
        assert env::observed('before') == storage
        assert env::observed('before_code') == code
        assert env::observed('upgrade') == hash
    }"#,
    );
    fs::write(project.0.join("next.soro"), ID).unwrap();
    assert_eq!(
        soro::run_test_file(&project.0.join("main.soro")).unwrap(),
        1
    );
    let reset = r#"test "reset" {
        assert env::init() == unit
        assert env::observed('deployment')
        env::reset()
        _ = env::observed('storage')
    }"#;
    let error = soro::run_tests(&format!("{ID}\n{reset}")).unwrap_err();
    assert!(error.contains("no recorded invocation"), "{error}");
}

#[test]
fn compare_compiled_artifacts_and_snapshot_identity() {
    let p = Project::new("artifacts", ID);
    let wasm = soro::compile(ID).unwrap();
    let id = ContractId(Hash([7; 32]));
    let entry = LedgerEntry {
        last_modified_ledger_seq: 22,
        ext: LedgerEntryExt::V0,
        data: LedgerEntryData::ContractData(ContractDataEntry {
            ext: ExtensionPoint::V0,
            contract: ScAddress::Contract(id.clone()),
            key: ScVal::LedgerKeyContractInstance,
            durability: ContractDataDurability::Persistent,
            val: ScVal::ContractInstance(ScContractInstance {
                executable: ContractExecutable::Wasm(Hash(Sha256::digest(&wasm).into())),
                storage: None,
            }),
        }),
    };
    fs::write(
        p.0.join("instance.xdr"),
        entry.to_xdr(Limits::none()).unwrap(),
    )
    .unwrap();
    fs::write(p.0.join("code.wasm"), wasm).unwrap();
    let report = p.check(
        &[
            "--artifact",
            "code.wasm",
            "--reference",
            "code.wasm",
            "--deployment",
            "instance.xdr",
            "--contract-id",
            &id.to_string(),
        ],
        true,
    );
    assert_eq!(report["artifacts"]["deployment"]["last_modified"], 22);
    assert!(report["runs"]["differential_calls"].as_u64().unwrap() > 0);
    p.check(
        &[
            "--deployment",
            "instance.xdr",
            "--contract-id",
            &ContractId(Hash([8; 32])).to_string(),
        ],
        false,
    );
    fs::write(
        p.0.join("code.wasm"),
        soro::compile(&ID.replace("return n", "return n + 1")).unwrap(),
    )
    .unwrap();
    let report = p.check(&["--artifact", "code.wasm"], false);
    assert!(report.get("artifacts").is_none());
    let report = p.check(
        &["--artifact", "code.wasm", "--reference", "code.wasm"],
        false,
    );
    assert_eq!(report["reference"], "incomplete");
    assert!(report.get("reference_sha256").is_none());
    assert_eq!(report["host"], "not run");
    let report = p.check(&["--reference", "code.wasm"], false);
    assert_eq!(report["host"], "incomplete");
    assert_eq!(report["reference"], "incomplete");
    assert!(report["reference_sha256"].is_string());
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("differential mismatch")
    );
    let err = p.replay(ID);
    assert!(err.contains("expected U32(1)"), "{err}");
}
