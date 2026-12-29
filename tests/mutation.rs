use serde_json::Value;
use std::{fs, path::Path, process::Command};
#[path = "support/scratch.rs"]
mod scratch;
use scratch::Scratch;

fn deep(name: &str, source: &str) -> Value {
    deep_with_files(name, source, "2", &[])
}

fn deep_with_files(name: &str, source: &str, cases: &str, files: &[(&str, &str)]) -> Value {
    // Keep the repository's packages/ discoverable from the scratch project.
    let target = Path::new(env!("CARGO_MANIFEST_DIR")).join("target");
    let dir = Scratch::new_in(&target, &format!("mutation-{name}"));
    fs::write(dir.join("main.soro"), source).unwrap();
    for (path, content) in files {
        fs::write(dir.join(path), content).unwrap();
    }
    // Exercise the host report independently of installed proof tools.
    // With an empty PATH, the separate proof stage must fail closed.
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&dir)
        .env("PATH", &*dir)
        .args(["verify", "--deep", "--cases", cases])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let base = dir.join("target/verification").join(name);
    let data: Value = serde_json::from_slice(
        &fs::read(base.join("report.json")).unwrap_or_else(|_| panic!("{out:?}")),
    )
    .unwrap();
    let html = fs::read_to_string(base.join("report.html")).unwrap();
    assert_eq!(data["mutation_status"], "completed", "{out:?}");
    let summary = &data["mutation_summary"];
    assert_eq!(summary["spec_lock"], data["spec_lock"]);
    let stdout = String::from_utf8(out.stdout).unwrap();
    for key in ["selection", "exclusions", "interpretation"] {
        let text = summary[key].as_str().unwrap();
        assert!(stdout.contains(text));
        assert!(html.contains(&text.replace('<', "&lt;").replace('>', "&gt;")));
    }
    assert!(stdout.contains(&format!("limit 24, truncated: {}", summary["truncated"])));
    data
}

#[test]
fn inference_is_not_an_authored_detection() {
    let data = deep(
        "Bare",
        "contract Bare {
        pub fn next(n: u32) -> u32 { return n + 1 }
        pub fn same(n: u32) -> u32 { return n + 0 }
    }",
    );
    let summary = &data["mutation_summary"];
    assert_eq!(summary["test"], 0);
    assert_eq!(summary["spec"], 0);
    assert_eq!(summary["inferred"], 1);
    assert_eq!(summary["survived"], 1);
    assert_eq!(summary["truncated"], false);
    let rows = &data["mutations"];
    assert_eq!(rows[0]["status"], "inferred_only");
    assert_eq!(rows[0]["source"], "inferred");
    assert_eq!(rows[1]["status"], "survived");
    assert!(rows[1]["source"].is_null());
}

#[test]
fn nested_sites_keep_source_order_and_report_numbers() {
    let data = deep(
        "Branches",
        r#"contract Branches {
            instance value: u32
            pub fn go(n: u32) -> u32 {
                if n < 1 { write value = 1 }
                else if n == 1 { write value = 2 }
                else { write value = 3 }
                return (read value ?? 0) + 1
            }
        }
        test "all paths" {
            assert go(0) == 2
            assert go(1) == 3
            assert go(2) == 4
        }"#,
    );
    let rows = data["mutations"].as_array().unwrap();
    let sites = rows
        .iter()
        .map(|row| {
            assert_eq!(row["status"], "detected", "{row}");
            (
                row["statement"].as_u64().unwrap(),
                row["mutation"].as_str().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        sites,
        [
            (1, "< to <="),
            (2, "remove write"),
            (4, "== to !="),
            (5, "remove write"),
            (7, "remove write"),
            (10, "+ to -"),
        ]
    );
}

#[test]
fn authored_checks_take_precedence_over_inference() {
    let data = deep(
        "Authored",
        r#"contract Authored {
        pub fn next(n: u32) -> u32 { return n + 1 }
        pub fn more(n: u32) -> u32 { return n + 1 }
        spec { more(n) { ensures n != 1 || result > n } }
    }
    test "weak" { assert next(2) > 0; assert more(2) > 0 }
    test "strong" { assert next(2) == 3 }"#,
    );
    let rows = &data["mutations"];
    assert_eq!(rows[0]["status"], "detected");
    assert_eq!(rows[0]["source"], "test");
    assert!(rows[0]["reason"].as_str().unwrap().contains("strong"));
    assert_eq!(rows[1]["status"], "detected");
    assert_eq!(rows[1]["source"], "spec");
    // The weak example only refutes inference. A generated call with n=1
    // must still run and find the authored postcondition.
    assert!(
        rows[1]["reason"]
            .as_str()
            .unwrap()
            .contains("violated ensures")
    );
    assert_eq!(data["mutation_summary"]["inferred"], 0);
}

#[test]
fn mutant_properties_stop_at_the_original_failing_case() {
    let data = deep(
        "Property",
        r#"contract Property { pub fn next(n: u32) -> u32 { return n + 1 } }
        test "next" (n: u32) {
            assume n > 0
            assert next(n) == n + 1
        }"#,
    );
    let row = &data["mutations"][0];
    assert_eq!(row["source"], "test");
    let reason = row["reason"].as_str().unwrap();
    assert!(reason.contains("case 1:"), "{reason}");
    assert!(!reason.contains("let n:"), "{reason}");
}

#[test]
fn storage_failure_expectations_detect_removed_deletes() {
    let data = deep(
        "Gone",
        r#"contract Gone {
        persistent x: u32
        pub fn go() { write x = 1; delete x }
    }
    test "must delete" {
        assert go() == unit
        _ = env::fails(env::ttl('Persistent', 'x'))
    }"#,
    );
    let row = &data["mutations"][1];
    assert_eq!(row["mutation"], "remove delete");
    assert_eq!(row["status"], "detected");
    assert_eq!(row["source"], "test");
}

#[test]
fn evaluator_errors_are_not_test_detections() {
    let data = deep(
        "BrokenOracle",
        r#"contract BrokenOracle {
        pub fn next(n: u32) -> u32 { return n + 1 }
    }
    test "unexpected mock call" {
        assert 2 / next(1) == 1
    }"#,
    );
    let row = &data["mutations"][0];
    assert_eq!(row["status"], "inconclusive");
    assert!(row["reason"].as_str().unwrap().contains("division by zero"));
}

#[test]
fn discarded_properties_are_not_detections() {
    let data = deep(
        "Discarded",
        r#"contract Discarded { pub fn next(n: u32) -> u32 { return n + 1 } }
        test "edge, expected values" (n: u32) {
            assume next(2) == 3
            assert n == n
        }"#,
    );
    let row = &data["mutations"][0];
    assert_eq!(row["status"], "inconclusive");
    assert!(
        row["reason"]
            .as_str()
            .unwrap()
            .contains("discarded by assume")
    );
}

#[test]
fn fungible_requirements_detect_each_transfer_edit_as_a_spec_violation() {
    let data = deep_with_files(
        "Standard",
        r#"contract Standard {
            module token = "./token"()
            policy token { always: transfer }
            export SEP41 from token
            instance supply: i128
            init() {}
            pub view fn total_supply() -> i128 { return read supply ?? 0 }
        }"#,
        "6",
        &[(
            "token.soro",
            r#"contract Token {
            group SEP41 { transfer }
            event Transfer('transfer') single { topic from: Address, topic to: Address, amount: i128 }
            pub fn transfer(from: Address, to: Address, amount: i128) {
                auth from
                check amount >= 0 else trap
                emit Transfer(from, to, amount)
            }
        }"#,
        )],
    );
    let rows = data["mutations"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for (row, edit) in rows
        .iter()
        .zip(["remove auth", "remove check", "remove emit"])
    {
        assert_eq!(row["mutation"], edit);
        assert_eq!(row["status"], "detected", "{row}");
        assert_eq!(row["source"], "spec", "{row}");
    }
}

#[test]
fn unreachable_helpers_do_not_spend_the_mutation_budget() {
    let checks = "check true else trap; ".repeat(25);
    let source = format!(
        "contract Reach {{
            fn dead() {{ {checks} }}
            pub fn live(n: u32) -> u32 {{ return n + 1 }}
        }}
        test \"live\" {{ assert live(2) == 3 }}"
    );
    let data = deep("Reach", &source);
    let summary = &data["mutation_summary"];
    assert_eq!(summary["eligible"], 1);
    assert_eq!(summary["attempted"], 1);
    let rows = data["mutations"].as_array().unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["method"], "live");
    assert_eq!(rows[0]["status"], "detected");
    assert_eq!(rows[0]["source"], "test");
}

#[test]
fn composed_contract_shares_the_budget_with_guards_and_module_bodies() {
    let data = deep_with_files(
        "PausableToken",
        include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro"),
        "2",
        &[(
            "main.test.soro",
            include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.test.soro"),
        )],
    );
    let summary = &data["mutation_summary"];
    assert_eq!(summary["attempted"], 24);
    assert_eq!(summary["limit"], 24);
    assert_eq!(summary["truncated"], true);
    assert!(summary["eligible"].as_u64().unwrap() > 24);
    let rows = data["mutations"].as_array().unwrap();
    assert_eq!(rows.len(), 24);
    for scope in ["root", "imported", "policy_guard"] {
        let selected: Vec<_> = rows.iter().filter(|row| row["scope"] == scope).collect();
        assert_eq!(summary["scopes"][scope]["attempted"], selected.len());
        assert!(selected.iter().any(|row| row["source"] == "test"));
        if scope == "policy_guard" {
            assert!(selected.iter().all(|row| row["mutation"] == "remove check"));
        }
    }
}
