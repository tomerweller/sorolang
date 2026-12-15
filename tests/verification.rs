use sha2::{Digest, Sha256};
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
    fn check(&self, args: &[&str], success: bool) -> serde_json::Value {
        let out = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&self.0)
            .args(["verify", "--quick"])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), success, "{out:?}");
        serde_json::from_slice(
            &fs::read(self.0.join("target/verification/Example/report.json")).unwrap(),
        )
        .unwrap()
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
fn interface_checks_the_private_record_arena() {
    let src = "contract C {
        local struct Pair { x: u32, y: u32 }
        pub fn value(n: u32) -> u32 { let p = Pair(x: n, y: 1); return p.x }
    }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let mut wasm = soro::compile(src).unwrap();
    soro::verification::check_interface(&source, &wasm).unwrap();
    let offset = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .find_map(|section| match section.unwrap() {
            wasmparser::Payload::GlobalSection(gs) => Some(gs.original_position() as usize),
            _ => None,
        })
        .unwrap();
    // A misaligned pointer still validates as WASM.
    assert_eq!(&wasm[offset..offset + 4], &[0x7f, 1, 0x41, 0]);
    wasm[offset + 3] = 1;
    let error = soro::verification::check_interface(&source, &wasm).unwrap_err();
    assert!(error.contains("arena global"), "{error}");
}

#[test]
fn interface_binds_public_indices_and_schema_but_not_behavior() {
    let src = "contract Example {
        pub fn first(n: u32) -> u32 { return n }
        pub fn other(n: u32) -> u32 { return 7 }
    }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let check = |bytes: &[u8]| soro::verification::check_interface(&source, bytes);
    let mut wasm = soro::compile(src).unwrap();
    let report = check(&wasm).unwrap();
    assert_eq!(
        report["exports"],
        serde_json::json!([["first", 0, 1], ["other", 1, 1]])
    );
    // Changing just the implementation must not be reported as a proof of
    // behavior. It is expected to pass this narrower interface check.
    let changed = soro::compile(&src.replace("return 7", "return 8")).unwrap();
    assert_ne!(report["sha256"], check(&changed).unwrap()["sha256"]);
    let renamed = soro::compile(&src.replace("other(n:", "other(x:")).unwrap();
    assert!(check(&renamed).unwrap_err().contains("custom sections"));
    let first = wasm.windows(7).position(|w| w == b"first\0\0").unwrap();
    let other = wasm.windows(7).position(|w| w == b"other\0\x01").unwrap();
    wasm.swap(first + 6, other + 6);
    assert!(check(&wasm).unwrap_err().contains("export directory"));
}

#[test]
fn certified_build_fails_closed_before_writing_output() {
    let project = Project::new(
        "uncertified",
        "contract Example { pub fn value(n: String) -> String { return n } }",
    );
    for args in [vec![], vec!["--protocol", "28"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&project.0)
            .args(["build", "--prove-translation"])
            .args(args)
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("translation proof"));
        assert!(!project.0.join("main.wasm").exists());
        assert!(!project.0.join("main.wasm.lean").exists());
    }
}

#[test]
fn reads_use_the_state_after_the_index_is_evaluated() {
    let src = r#"contract Example {
        persistent x[Address]: u32
        persistent y[Address]: Address
        fn seed(a: Address) -> Address { write x[a] = 1; return a }
        fn set(a: Address) -> Address { write y[a] = a; return a }
        pub fn get(a: Address) -> u32 { return read_or(x[seed(a)], 0) }
        pub fn lookup(a: Address) -> Address { return require y[set(a)] else trap }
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
            if present(x) { extend x(threshold: bump(), to: 100) }
        }
        pub fn replace() { write x = bump() + 1 }
    }
    test "exercise operands" {
        assert publish() == unit
        let other = env::address(2)
        env::mock(other, 'send', env::vec(2), unit)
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
        pub fn value(n: u32) -> u32 { return read_or(x, n + 1) }
    }
    test "present" { assert value(4294967295) == 1 }"#;
    soro::run_tests(src).unwrap();
    let report = Project::new("lazy", src).check(&[], true);
    assert_eq!(report["partial"][0], "value");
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
fn shrink_a_stateful_failure_without_losing_its_setup() {
    let source = "contract Example {
        instance enabled: bool
        spec { status() { ensures !result } }
        pub fn unrelated() -> u32 { return 1 }
        pub fn enable() { write enabled = true }
        pub fn status() -> bool { return read_or(enabled, false) }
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
        "contract Example { error Denied = 1 pub fn stop() { check false else Denied } }",
    )
    .unwrap();
    let report = p.check(&[], true);
    assert_eq!(report["no_success_observed"][0], "stop");
    assert_eq!(report["proof"], "not run");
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
    p.check(&["--artifact", "code.wasm"], false);
    let report = p.check(&["--reference", "code.wasm"], false);
    assert!(
        report["errors"][0]
            .as_str()
            .unwrap()
            .contains("differential mismatch")
    );
    let err = p.replay(ID);
    assert!(err.contains("expected U32(1)"), "{err}");
}
