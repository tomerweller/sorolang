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
fn instance_entry_ttl_uses_the_instance_lifetime() {
    let source = r#"contract Live {
        instance n: u32 key 'n'
        init() { write n = 1; extend instance to 100 threshold 50 }
        pub fn ping() {}
    }
    test "instance entry ttl" {
        assert env::fails(env::ttl('Instance', 'n')) != unit
        init()
        assert env::ttl('Instance', 'n') == env::ttl()
        assert env::ttl('Instance', 'n') > 0
        assert env::fails(env::ttl('Instance', 'missing')) != unit
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn storage_inspection_does_not_restore_expired_entries() {
    let source = r#"contract Probe {
        persistent p: u32 key 'p'
        instance n: u32 key 'n'
        init() { write p = 1; write n = 1 }
        pub fn ping() {}
    }
    test "expired inspection" {
        ttl_limits(5, 5, 100)
        ledger(1, 1u64)
        init()
        ledger(10, 10u64)
        assert env::has('Persistent', 'p') == true
        assert env::read('Persistent', 'p') == 1
        assert inspect(p) == 1
        assert env::entry_bytes('p') > 0
        assert env::ttl('Persistent', 'p') == 0
        assert env::ttl() == 0
        assert env::ttl('Instance', 'n') == 0
        ping()
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn setup_helpers_preserve_enforcing_authorization() {
    use sha2::{Digest, Sha256};
    use soroban_env_host::{
        Host,
        xdr::{
            AccountId, ContractId, ContractIdPreimage, ContractIdPreimageFromAddress, Hash,
            HashIdPreimage, HashIdPreimageContractId, InvokeContractArgs, Limits, PublicKey,
            ScAddress, ScSymbol, ScVal, SorobanAddressCredentials, SorobanAuthorizationEntry,
            SorobanAuthorizedFunction, SorobanAuthorizedInvocation, SorobanCredentials, Uint256,
            WriteXdr,
        },
    };
    let h = Host::test_host_with_recording_footprint();
    let network_id = h.with_ledger_info(|li| Ok(li.network_id)).unwrap();
    let mut salt = [0; 32];
    salt[31] = 150;
    let preimage = HashIdPreimage::ContractId(HashIdPreimageContractId {
        network_id: Hash(network_id),
        contract_id_preimage: ContractIdPreimage::Address(ContractIdPreimageFromAddress {
            address: ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(
                [0xff; 32],
            )))),
            salt: Uint256(salt),
        }),
    });
    let digest: [u8; 32] = Sha256::digest(preimage.to_xdr(Limits::none()).unwrap()).into();
    let contract = ScAddress::Contract(ContractId(Hash(digest)));
    let mut owner_bytes = [0; 32];
    owner_bytes[31] = 1;
    let owner = ScAddress::Contract(ContractId(Hash(owner_bytes)));
    let entry = SorobanAuthorizationEntry {
        credentials: SorobanCredentials::Address(SorobanAddressCredentials {
            address: owner,
            nonce: 0,
            signature_expiration_ledger: 100,
            signature: ScVal::Void,
        }),
        root_invocation: SorobanAuthorizedInvocation {
            function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
                contract_address: contract,
                function_name: ScSymbol("ping".as_bytes().try_into().unwrap()),
                args: Default::default(),
            }),
            sub_invocations: Default::default(),
        },
    };
    let auth = hex::encode(entry.to_xdr(Limits::none()).unwrap());
    let source = format!(
        r#"contract Guarded {{
            instance owner: Address key 'o'
            init(who: Address) {{ write owner = who }}
            pub fn ping() {{ auth read owner else trap }}
        }}
        test "helpers preserve auth" {{
            deploy(address(1), "tests/fixtures/approving_account.soro")
            init(address(1))
            auth_entries(hex("{auth}"))
            assert env::has('Persistent', ['missing']) == false
            env::store('Persistent', 'scratch', 1)
            assert env::read('Persistent', 'scratch') == 1
            assert env::ttl('Persistent', 'scratch') > 0
            env::erase('Persistent', 'scratch')
            _ = env::asset("aaa", "GAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAJXFF")
            env::adversary(env::address(8), 'noop')
            assert ping() == unit
        }}"#
    );
    assert_eq!(soro::run_tests(&source).unwrap(), 1);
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
fn formatting_preserves_statement_and_call_boundaries_for_all_line_endings() {
    let contract = "contract C { pub fn a(read: u32) -> u32 { let x = read\nreturn x } }";
    let companion = "test \"call\" { let x = a(1)\nassert x == 1 }";
    let split = "test \"split\" { assert a\n(1) == 1 }";
    for ending in ["\n", "\r\n", "\r"] {
        let lines = |s: &str| s.replace('\n', ending);
        let source = lines(contract);
        assert_eq!(
            soro::compile(&source).unwrap(),
            soro::compile(contract).unwrap()
        );
        for (test, valid) in [(companion, true), (split, false)] {
            let original = lines(test);
            let formatted = soro::format_source(&original).unwrap();
            for text in [original, formatted] {
                let result = soro::run_tests(&format!("{source}\n{text}"));
                assert_eq!(result.is_ok(), valid, "{text:?}: {result:?}");
            }
        }
    }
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
fn automatic_deployment_respects_installed_test_contracts_in_either_order() {
    let src = r#"contract C { pub fn ping() -> bool { return true } }
    test "selection before registration" {
        target(address(1))
        mock(self, 'ping', [], false)
        assert ping() == false
        target(address(2))
        adversary(self, 'malformed')
        assert try_call('ping') == false
        reset()
        target(address(1))
        assert ping() == true
    }
    test "registration before selection" {
        mock(address(1), 'ping', [], false)
        adversary(address(2), 'malformed')
        target(address(1))
        assert ping() == false
        target(address(2))
        assert ping() == false
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 2);
}

#[test]
fn mock_and_adversary_registration_reject_occupied_addresses() {
    let reject = |setup: &str, registration: &str| {
        let src = format!(
            r#"contract C {{ pub fn ping() -> bool {{ return true }} }}
            test "occupied" {{
                {setup}
                {registration}
                assert true
            }}"#
        );
        let error = soro::run_tests(&src).unwrap_err();
        assert!(
            error.contains("contract address already occupied"),
            "{src}: {error}"
        );
    };
    let adversary = "adversary(id, 'malformed')";
    for setup in [
        "let id = self; init()",
        "let id = address(1); init_at(id)",
        "let id = address(1); adversary(id, 'noop')",
        "let id = asset(hex(\"00000000\"))",
    ] {
        reject(setup, "mock(id, 'ping', [], false)");
        reject(setup, adversary);
    }
    reject("let id = address(1); mock(id, 'ping', [], true)", adversary);
}

#[test]
fn rejected_mock_registration_keeps_prior_claim_failures() {
    let src = r#"contract C {
        pub fn value() -> u32 { return 1 }
        spec { value() { ensures result == 0 } }
    }
    test "occupied" {
        assert value() == 1
        mock(self, 'value', [], 0)
    }"#;
    let error = soro::run_tests(src).unwrap_err();
    assert!(
        error.contains("contract address already occupied"),
        "{error}"
    );
    assert!(error.contains("violated ensures result == 0"), "{error}");
}

#[test]
fn mock_expectations_append_before_and_after_the_queue_drains() {
    let src = r#"contract C { pub fn ping() -> bool { return true } }
    test "queue" {
        mock(self, 'ping', [], false)
        mock(self, 'ping', [], true)
        assert !ping()
        assert ping()
        mock(self, 'ping', [], false)
        assert !ping()
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
}

#[test]
fn diagnostics_follow_the_last_invocation_across_uploads_and_resets() {
    let src = r#"contract C {
        pub fn ping() { log("hello", 2) }
        pub fn reject() { check false else "rejected" }
    }
    test "diagnostics" {
        debug()
        init_at(address(7))
        ping()
        _ = wasm_hash("examples/tallies/tallies.soro")
        assert logs() == [[self, ["hello", 2]]]
        assert diagnostic("hello")
        assert fails(reject()) != unit
        _ = wasm_hash("examples/tallies/tallies.soro")
        assert logs() == [[self, "rejected"]]
        assert diagnostic("rejected") && !diagnostic("hello")
        assert fails(init()) != unit
        assert logs() == [] && !diagnostic("rejected")
        ping()
        assert diagnostic("hello")
        reset()
        assert logs() == [] && !diagnostic("hello")
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
}

#[test]
fn failed_deployments_preserve_target_storage_and_ttls() {
    let src = r#"contract C {
        errors { Bad = 1 }
        instance n: u32
        persistent p: u32
        init(x: u32) { write n = x; write p = x; check x > 0 else Bad }
        pub fn read_both() -> u32 { return (read n ?? 0) + (read p ?? 0) }
    }
    test "duplicates" {
        let root = self
        let other = address(2)
        init(3)
        let duplicate = fails(init(4))
        assert read_both() == 6
        init_at(other, 7)
        assert read_both() == 14
        let state = observed('storage')
        let code = observed('code')
        assert fails(deploy(other, "self", 11)) == duplicate
        assert fails(init(11)) == duplicate
        assert read_both() == 14
        assert observed('storage') == state
        assert observed('code') == code
        target(root)
        assert fails(init_at(other, 11)) == duplicate
        assert self == root && read_both() == 6
        assert fails(init_at(address(3), 0)) != unit
        assert self == root && read_both() == 6
        init_at(address(3), 1)
        assert read_both() == 2
        target(address(4))
        deploy(self, "self", 8)
        assert read_both() == 16
        assert fails(init_at(self, 1)) == duplicate
        assert read_both() == 16
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
}

#[test]
fn rejected_calls_restore_archived_entries_without_committing_writes_or_extensions() {
    let src = r#"contract Archived {
        errors { Bad = 4 }
        persistent n: u32
        instance x: u32
        init() { write n = 2; write x = 1 }
        pub fn change() {
            write n = (read n ?? 0) + 1
            write x = 3
            extend n to 60 threshold 4
            extend instance to 60 threshold 4
            check false else Bad
        }
        pub fn get() -> u32 { return (read x ?? 0) + (read n ?? 0) }
    }
    test "shared code" {
        ttl_limits(5, 5, 100)
        ledger(1, 1u64)
        init()
        deploy(address(7), "self")
        ledger(10, 10u64)
        assert fails(change()) == error(4)
        assert observed('before_code')[0] == [unit, 5]
        assert observed('code')[0] == [unit, 14]
        assert observed('before') != observed('storage')
        assert ttl() == 4
        assert ttl('Persistent', 'n') == 4
        assert get() == 3
    }
    test "duplicate default deployment" {
        ttl_limits(5, 5, 100)
        ledger(1, 1u64)
        init()
        let duplicate = fails(init())
        ledger(10, 10u64)
        assert fails(init()) == duplicate
        assert observed('before') != observed('storage')
        assert ttl() == 4
        assert get() == 3
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 2);
}

#[test]
fn dependency_paths_stay_within_the_project() {
    use sha2::{Digest, Sha256};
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

    let child = project.join("child");
    fs::create_dir(&child).unwrap();
    let source = "contract Child { use \"./part\" pub fn read_it() -> u32 { return value() } }";
    fs::write(child.join("dep.soro"), source).unwrap();
    fs::write(child.join("part.soro"), "fn value() -> u32 { return 42 }").unwrap();
    fs::write(
        child.join("soro.build.json"),
        r#"{"linker_marker":["Child"]}"#,
    )
    .unwrap();
    let dep = soro::Source::new(source, &child);
    let hash = hex::encode(Sha256::digest(dep.compile().unwrap()));
    fs::write(
        &test,
        format!(r#"test "hash" {{ assert wasm_hash("child/dep.soro") == hex("{hash}") }}"#),
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    fs::write(
        child.join("part.soro"),
        "fn value() -> u32 { return missing }",
    )
    .unwrap();
    let diagnostic = dep.compile().unwrap_err();
    assert!(diagnostic.contains("./part.soro:"), "{diagnostic}");
    let err = soro::run_test_file(&main).unwrap_err();
    assert!(
        err.contains(&format!("child/dep.soro:{diagnostic}")),
        "{err}"
    );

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
