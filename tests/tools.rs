#[test]
fn verify_rejects_conflicting_inputs_before_opening_the_contract() {
    for options in [
        "--quick --deep",
        "--deep --quick",
        "--quick --quick",
        "--deep --deep",
        "--infer --quick",
        "--deep --lock",
        "--artifact --deep",
        "--reference --quick",
        "--deployment --quick",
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
fn cli_rejects_protocol_overrides_before_opening_the_contract() {
    for command in ["build", "emit-certora", "verify"] {
        for version in ["28", "30"] {
            let output = std::process::Command::new(env!("CARGO_BIN_EXE_soro"))
                .args([command, "missing.soro", "--protocol", version])
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(!output.status.success(), "{command} --protocol {version}");
            assert!(stderr.contains("usage:"), "{command}: {stderr}");
            assert!(!stderr.contains("--protocol"), "{command}: {stderr}");
        }
    }
}

#[test]
fn wasm_outputs_reject_option_names_as_paths() {
    for command in ["build", "emit-certora"] {
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_soro"))
            .args([command, "missing.soro", "--out", "--foo.wasm"])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("usage:"),
            "{command}"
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
fn instance_ttl_is_a_catchable_storage_operation() {
    let source = r#"contract Live { pub fn ping() {} }
        test "instance" {
            assert env::fails(env::ttl()) != unit
            ping()
            assert env::ttl() > 0
        }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    let live = source.replace(
        "assert env::ttl() > 0",
        "assert env::fails(env::ttl()) != unit",
    );
    assert!(soro::run_tests(&live).unwrap_err().contains("succeeded"));
}

#[test]
fn failed_expectations_cannot_pass_as_contract_errors() {
    let src = include_str!("../examples/soroban-examples/counter/counter.soro");
    for check in [
        "assert env::fails(increment()) == env::error(1)",
        "assert env::fails(env::error(1)) == env::error(1)",
        "assert env::fails([env::error(1)][0]) == env::error(1)",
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
fn caught_mock_mismatches_fail_at_the_first_invocation() {
    let source = r#"contract Caller {
    interface Peer { fn bar() fn baz() }
    pub fn run(peer: Address) {
        _ = try call Peer(peer).bar()
        _ = try call Peer(peer).baz()
    }
}
test "caught" {
    let peer = env::address(1)
    env::mock(peer, 'foo', [], unit)
    _ = env::try_call('run', peer)
    assert false
}"#;
    let error = soro::run_tests(source).unwrap_err();
    assert!(
        error.starts_with("\"caught\" 11:9: unexpected mock call"),
        "{error}"
    );
    assert!(error.contains("bar"), "{error}");
}

#[test]
fn mock_failures_follow_call_order_across_addresses() {
    let source = r#"contract Caller {
    interface Peer { fn first() fn second() }
    pub fn run(low: Address, high: Address) {
        _ = try call Peer(high).first()
        _ = try call Peer(low).second()
    }
}
test "order" {
    let low = address(1)
    let high = address(2)
    env::mock(low, 'expected', [], unit)
    env::mock(high, 'expected', [], unit)
    run(low, high)
    assert true
}"#;
    let error = soro::run_tests(source).unwrap_err();
    assert!(
        error.contains("unexpected mock call") && error.contains("first"),
        "{error}"
    );
    assert!(!error.contains("second"), "{error}");
}

#[test]
fn public_inspect_and_storage_inspection_are_distinct() {
    let source = r#"contract Example {
        instance count: u32
        pub fn inspect(n: u32) -> u32 { write count = n; return n + 1 }
    }
    test "inspect" {
        assert inspect(2) == 3
        assert env::inspect(count) == 2
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn line_comments_end_at_cr_lf_or_crlf() {
    let src = "contract C {\r\n// comment\rpub fn ok() {}\n}";
    let text = soro::format_source(src).unwrap();
    assert!(text.contains("// comment\n    pub fn ok()"), "{text}");
    let error = soro::format_source(&src.replace("pub", "@")).unwrap_err();
    assert!(error.starts_with("3:1:"), "{error}");
}

#[test]
fn test_titles_reject_raw_controls() {
    for control in ['\x1b', '\x07', '\u{9b}', '\t'] {
        let src = format!(
            "contract C {{ pub fn ok() {{}} }} test \"bad{control}title\" {{ assert false }}"
        );
        let error = soro::run_tests(&src).unwrap_err();
        assert!(
            error.contains("control character in test title"),
            "{error:?}"
        );
        assert!(!error.contains(control));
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
            emit(topics: ['ping'], data: p[0])
            return p[0]
        }
    }
    test "runner fixes" {
        assert env::fails(env::init(false)) != unit
        env::init(true)
        assert env::fails(env::init(false)) != unit
        assert env::try_call('ping', Pair(42, true)) == 42
        assert events.length == 1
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

#[test]
fn dependency_paths_stay_within_the_project() {
    use std::fs;

    let root = std::env::temp_dir().join(format!("soro-dependency-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let project = root.join("project");
    fs::create_dir_all(&project).unwrap();
    fs::write(root.join("outside.soro"), "contract Outside { init() {} }").unwrap();
    fs::write(project.join("dep.soro"), "contract Dep { init() {} }").unwrap();
    fs::write(project.join("main.soro"), "contract Main { init() {} }").unwrap();
    let main = project.join("main.soro");
    let test = project.join("main.test.soro");

    fs::write(
        &test,
        "test \"local\" { assert init() == unit; _ = wasm_hash(\"dep.soro\") }",
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);

    let outside = root.join("outside.soro");
    let cases = [
        ("../outside.soro", "escapes project root"),
        (outside.to_str().unwrap(), "invalid dependency path"),
    ];
    for (path, expected) in cases {
        fs::write(
            &test,
            format!("test \"local\" {{ assert init() == unit; _ = wasm_hash(\"{path}\") }}"),
        )
        .unwrap();
        let err = soro::run_test_file(&main).unwrap_err();
        assert!(err.contains(expected), "{path}: {err}");
    }

    #[cfg(unix)]
    {
        let link = project.join("linked.soro");
        std::os::unix::fs::symlink(&outside, &link).unwrap();
        fs::write(
            &test,
            "test \"local\" { assert init() == unit; _ = wasm_hash(\"linked.soro\") }",
        )
        .unwrap();
        let err = soro::run_test_file(&main).unwrap_err();
        assert!(err.contains("symlink"), "{err}");
    }
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn test_helpers_reject_deeply_nested_xdr() {
    use soroban_env_host::xdr::{Limits, ScVal, WriteXdr};

    let mut nested = ScVal::Void;
    for _ in 0..510 {
        let items = std::vec![nested];
        nested = ScVal::Vec(Some(items.try_into().unwrap()));
    }
    let bytes = nested.to_xdr(Limits::none()).unwrap();
    let hex = hex::encode(bytes);
    let source = format!(
        "contract Main {{ init() {{}} }}\ntest \"local\" {{ assert init() == unit; _ = env::xdr(\"{hex}\") }}"
    );
    let err = soro::run_tests(&source).unwrap_err();
    let err_lower = err.to_lowercase();
    assert!(
        err_lower.contains("depth") || err_lower.contains("limit"),
        "unexpected error: {err}"
    );
}
