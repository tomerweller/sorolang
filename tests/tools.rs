#[test]
fn verify_rejects_conflicting_inputs_before_opening_the_contract() {
    for options in [
        "--reference first.wasm --reference second.wasm",
        "--artifact first.wasm --artifact second.wasm",
        "--deployment a --contract-id id --deployment b",
        "--deployment a --contract-id id --contract-id other",
        "--seed 0 --seed 1",
        "--cases 1 --cases 2",
        "--seed 0 --infer",
        "--lock --seed 0",
    ] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_soro"))
            .args(["verify", "missing.soro"])
            .args(options.split_whitespace())
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("usage:"),
            "{options}"
        );
    }
}

#[test]
fn tests_execute_isolated_wasm_and_do_not_ship() {
    let src = include_str!("../examples/soroban-examples/counter/counter.soro");
    let test = format!(
        "{src}\ntest \"a\" {{ assert increment() == 1; assert increment() == 2 }}\ntest \"b\" {{ assert increment() == 1 }}"
    );
    assert_eq!(soro::compile(src), soro::compile(&test));
    assert_eq!(soro::run_tests(&test).unwrap(), 2);
    assert!(soro::run_tests(&test.replace("== 2", "== 3")).is_err());
}

#[test]
fn fixture_exports_are_scoped_and_tokenized() {
    let suite = r#"contract C {
        fn hidden() -> u32 { return 7 }
        pub fn value() -> u32 { return hidden() }
    }
    test "override" with changed { assert value() == 9 }
    test "expose" with inspect { assert hidden() == 7 }
    test "base" { assert value() == 7 }
    fixture changed { fn hidden() -> u32 { return 9 } }
    fixture inspect { /* expose missing */ expose hidden; }
    "#;
    assert_eq!(soro::run_tests(suite).unwrap(), 3);
    assert!(
        soro::run_tests(&suite.replace("expose hidden", "expose missing"))
            .unwrap_err()
            .contains("unknown test export")
    );
}

#[test]
fn failed_expectations_cannot_pass_as_contract_errors() {
    let src = include_str!("../examples/soroban-examples/counter/counter.soro");
    for check in [
        "assert env::fails(increment()) == env::error(1)",
        "assert env::fails(env::error(1)) == env::error(1)",
        "assert env::fails(env::get([env::error(1)], 0)) == env::error(1)",
        "assert env::fails(env::store('Persistent', 'k')) == env::error(0)",
        "assert env::fails(env::read('Persistent', 'k', 1)) == env::error(0)",
        "env::mock(env::address(1), 'foo', [], unit); assert increment() == 1",
        "env::mock(env::address(1), 'foo', [2], unit); assert env::fails(env::invoke_at(env::address(1), 'foo', 3)) == env::error(1)",
        "for i in 0 { assert false }",
    ] {
        let test = format!("{src}\ntest \"negative\" {{ {check} }}");
        assert!(soro::run_tests(&test).is_err(), "{check}");
    }
}

#[test]
fn formatter_preserves_literals_and_comments() {
    let src = "contract C {\n// }\n/*\n  keep  spacing\n}\n*/\npub fn s() -> String {\nreturn \"{  // \"\n}\n}";
    let text = soro::format_source(src).unwrap();
    assert!(text.contains("    // }\n"));
    assert!(text.contains("  keep  spacing\n}\n"));
    assert!(text.contains("        return \"{  // \""));
    assert_eq!(soro::format_source(&text).unwrap(), text);
}

#[test]
fn test_runner_try_call_tuple_structs_and_resources() {
    let src = r#"contract Runner {
        errors { Bad = 7 }
        struct Pair(u32, bool)
        init(ok: bool) {
            check ok else Bad
        }
        pub fn ping(p: Pair) -> u32 {
            emit(topics: ['ping'], data: get(p, 0))
            return get(p, 0)
        }
    }
    test "runner fixes" {
        assert env::fails(env::init(false)) != unit
        env::init(true)
        assert env::fails(env::init(false)) != unit
        assert env::try_call('ping', Pair(42, true)) == 42
        assert env::len(events) == 1
        let before = env::resources('disk_read_bytes')
        assert env::has('Persistent', 'missing') == false
        assert env::resources('disk_read_bytes') == before
        let other = env::address(99)
        env::target(other)
        assert self == other
        env::reset()
        assert self != other
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
}
