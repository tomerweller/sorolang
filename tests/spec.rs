use std::path::Path;

const TALLIES: &str = "contract Counts {
    persistent totals[user: Address]: u32 key ['Counter', user]
    pub view fn total(user: Address) -> u32 { return read totals[user] ?? 0 }
    pub fn increment(user: Address, value: u32) -> u32 { return value }
    spec {
        increment(user, value) {
            ensures authorized(user)
            ensures result == old(total(user)) + value
        }
    }
}";

#[test]
fn guarantees_keep_nested_signatures_typed_until_rendering() {
    use soro::Type;
    let source = soro::Source::new(
        "contract Batch {
            record Bytes032 { index: u32 }
            pub fn echo(rows: [Address: [(Bytes032, Bytes32, Any)]?]) -> [Address: [(Bytes032, Bytes32, Any)]?] {
                return rows
            }
            pub fn empty() {}
            pub fn value() -> Unit { return unit }
        }",
        Path::new("."),
    );
    let guarantees = source.guarantees().unwrap();
    let echo = &guarantees.methods["echo"];
    let row = Type::Tuple(vec![
        Type::Named("Bytes032".into()),
        Type::Fixed(32),
        Type::Val,
    ]);
    let rows = Type::map(Type::Address, row.vector().optional());
    assert_eq!(echo.params[0].1, rows);
    assert_eq!(echo.output, rows);
    assert_eq!(guarantees.methods["empty"].output, Type::Void);
    assert_eq!(guarantees.methods["value"].output, Type::Unit);
    let lock = guarantees.render_lock();
    let ty = "[Address: [(Bytes032, Bytes32, Any)]?]";
    assert!(lock.contains(&format!("echo(rows: {ty}) -> {ty}")));
    assert!(lock.contains("empty() {"));
    assert!(lock.contains("value() -> Unit {"));
    // The visible signature alone cannot distinguish a name from a primitive.
    let mut changed = guarantees;
    changed.methods.get_mut("value").unwrap().output = Type::Named("Unit".into());
    let other = changed.render_lock();
    assert!(other.contains("value() -> Unit {"));
    assert_ne!(lock.lines().last(), other.lines().last());
}

#[test]
fn appointing_an_admin_need_not_transfer_ownership() {
    let src = r#"contract Admins {
        instance owner: Address
        persistent admins[who: Address]: bool key ['Admin', who]
        init(first: Address) { write owner = first }
        pub view fn current_owner() -> Address { return read owner else trap }
        pub fn set_admin(who: Address) {
            auth (read owner else trap)
            write admins[who] = true
        }
    }
    test "appoint" {
        init(address(1))
        mock auth
        set_admin(address(2))
        assert admins[address(2)] == true
        assert current_owner() == address(1)
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
    let lock = soro::Source::new(src, Path::new("."))
        .guarantees()
        .unwrap()
        .render_lock();
    assert!(lock.contains("ensures unchanged(owner)"), "{lock}");
    assert!(!lock.contains("ensures owner == who"), "{lock}");
}

#[test]
fn an_idempotent_pause_can_declare_a_stricter_policy() {
    let src = r#"contract Switch {
        instance stopped: bool
        pub view fn paused() -> bool { return read stopped ?? false }
        pub fn pause() { write stopped = true }
    }
    test "repeat" {
        pause()
        pause()
        assert paused()
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
    let strict = src.replace(
        "pub fn pause()",
        "spec { pause() { ensures !old(paused()) } } pub fn pause()",
    );
    let err = soro::run_tests(&strict).unwrap_err();
    assert!(err.contains("violated ensures !old(paused())"), "{err}");
}

#[test]
fn upgrade_inference_requires_a_direct_hash_parameter() {
    let src = "contract Replace {
        pub fn install(version: u32, hash: Bytes32) { upgrade hash }
        pub fn choose(first: Bytes32, other: Bytes32, use_first: bool) {
            upgrade if use_first { first } else { other }
        }
        pub fn echo(hash: Bytes32) -> Bytes32 { return hash }
    }";
    let guarantees = soro::Source::new(src, Path::new(".")).guarantees().unwrap();
    let install = &guarantees.methods["install"];
    assert!(!install.partial);
    assert!(install.claims.iter().any(|c| c.text == "upgraded_to(hash)"));
    for name in ["choose", "echo"] {
        let method = &guarantees.methods[name];
        assert!(method.partial && method.claims.is_empty(), "{method:?}");
    }
}

#[test]
fn specifications_are_erased() {
    for text in [
        TALLIES,
        include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro"),
    ] {
        let plain = format!("{}}}", text.split_once("    spec {").unwrap().0);
        assert_eq!(soro::compile(text).unwrap(), soro::compile(&plain).unwrap());
        assert_eq!(soro::analyze(text).unwrap(), soro::analyze(&plain).unwrap());
        let formatted = soro::format_source(text).unwrap();
        assert_eq!(
            soro::Source::new(text, Path::new("."))
                .guarantees()
                .unwrap()
                .render_lock(),
            soro::Source::new(&formatted, Path::new("."))
                .guarantees()
                .unwrap()
                .render_lock()
        );
        assert_eq!(
            soro::Source::new(text, Path::new("."))
                .emit_certora()
                .unwrap()
                .wasm(),
            soro::Source::new(&formatted, Path::new("."))
                .emit_certora()
                .unwrap()
                .wasm()
        );
    }
}

#[test]
fn spec_storage_indices_require_the_declared_wire_type() {
    let source = |key: &str| {
        format!(
            r#"contract Keys {{
            const WIDE = 1u64
            const FIVE = 5u32
            const ONE = 1
            const NEG = -1i64
            persistent n[id: u32]: u32 key ['N', id]
            instance value: u64
            pub view fn wide() -> u64 {{ return read value ?? 0 }}
            pub fn f(i: u64) -> u64 {{ return 4294967296u64 }}
            spec {{ f(index) {{ ensures read n[{key}] ?? 0 == 0 }} }}
        }}"#
        )
    };
    for key in ["1", "ONE", "1u32", "4294967295"] {
        soro::compile(&source(key)).unwrap();
    }
    for key in [
        "result",
        "index",
        "wide()",
        "old(wide())",
        "read value ?? 0",
        "4294967296",
        "1u64",
        "WIDE",
        "old(WIDE)",
        "-ONE",
        "old(-ONE)",
        "-FIVE",
        "-old(FIVE)",
        "-NEG",
        "-old(NEG)",
        "--1i64",
        "if true { WIDE } else { 1 }",
        "read n[0] ?? WIDE",
    ] {
        let result = soro::compile(&source(key));
        assert!(
            result.is_err_and(|e| e.contains("storage key") && e.contains("u32")),
            "{key}"
        );
    }
}

#[test]
fn rule_permissions_require_the_final_assertion_of_a_single_call() {
    let src = "contract Flags {
        pub fn flag(b: bool) -> bool { return b }
        spec { rule test(a: Address) {
            call flag(true)
            STEP
            assert result
        } }
    }";
    soro::emit_certora(&src.replace("STEP", "let x = !result")).unwrap();
    let goal = src
        .replace("STEP", "")
        .replace("assert result", "assert authorized(a)");
    soro::emit_certora(&goal).unwrap();
    for invalid in [
        goal.replace("assert", "satisfy"),
        goal.replace("assert", "call flag(true)\nassert"),
    ] {
        let err = soro::compile(&invalid).unwrap_err();
        assert!(
            err.contains("authorized requires the final assertion"),
            "{err}"
        );
    }
    for step in [
        "let x: bool = authorized(a)",
        "let x = !authorized(a)",
        "let x = if authorized(a) { 1 } else { 0 }",
        "call flag(authorized(a) && true)",
        "assume !authorized(a)",
    ] {
        let err = soro::compile(&src.replace("STEP", step)).unwrap_err();
        assert!(err.contains("authorized"), "{step}: {err}");
    }
}

#[test]
fn rule_word_helpers_never_fall_back_to_public_getters() {
    for helper in ["wasm_low", "wasm_high"] {
        let source = format!(
            "contract Words {{
                persistent words[k: u32]: u32 key ['W', k]
                pub view fn {helper}(k: u32) -> u32 {{ return read words[k] ?? 0 }}
                pub fn echo(x: u32) -> u32 {{ return x }}
                spec {{ rule check_word(x: u32) {{
                    let y = {helper}(x)
                    call echo(y)
                    assert result == y
                }} }}
            }}"
        );
        let direct = soro::emit_certora(&source).unwrap();
        let method = soro::emit_certora(&source.replace("let y = ", "let y = call ")).unwrap();
        assert_ne!(direct.wasm(), method.wasm());
        for wrong in [
            source.replace(&format!("{helper}(x)"), &format!("{helper}(x) + 0")),
            source.replace("result == y", &format!("result == {helper}(x)")),
        ] {
            let err = soro::compile(&wrong).unwrap_err();
            assert!(err.contains("is a rule helper"), "{err}");
        }
    }
}

#[test]
fn rule_literals_preserve_their_sign_and_explicit_type() {
    let src = "contract Values {
        const ONE = 1
        const WIDE = 1i128
        const FIVE = 5u32
        const MIN = -2147483648i32
        pub fn take(x: i64) {}
        spec { rule test(u: u32) {
            let y: i64 = -ONE
            call take(y)
            assert true
        } }
    }";
    soro::emit_certora(src).unwrap();
    for step in [
        "let y: u32 = -ONE",
        "let y: i64 = -WIDE",
        "let y = -1u32",
        "let y = -u",
        "let y: i32 = -MIN",
        "let y = -MIN",
        "let y: u32 = -FIVE",
        "let y: i64 = -old(FIVE)",
        "call take(-1u32)",
        "call take(old(-1u32))",
        "call take(-old(WIDE))",
        "call take(--1i32)",
    ] {
        let text = src
            .replace("let y: i64 = -ONE", step)
            .replace("take(y)", "take(0)");
        assert!(soro::compile(&text).is_err(), "{step}");
    }
}

#[test]
fn plain_address_rule_arguments_do_not_narrow_muxed_inputs() {
    let src = r#"contract Pay {
        pub fn pay(to: MuxedAddress) {}
        spec { rule plain(to: Address) { call pay(to); assert true } }
    }"#;
    soro::emit_certora(src).unwrap();
    for bad in [
        src.replace("pay(to: MuxedAddress)", "pay(to: Address)")
            .replace("plain(to: Address)", "plain(to: MuxedAddress)"),
        src.replace("plain(to: Address)", "plain(to: Bytes)"),
    ] {
        assert!(
            soro::compile(&bad)
                .unwrap_err()
                .contains("rule value must have type")
        );
    }
    let wrong_key = src
        .replace(
            "pub fn pay",
            "persistent n[k: MuxedAddress]: u32 key ['N', k]\n pub fn pay",
        )
        .replace(
            "call pay(to)",
            "let seen: bool = exists n[to]; call pay(to)",
        );
    assert!(
        soro::compile(&wrong_key)
            .unwrap_err()
            .contains("rule value must have type MuxedAddress")
    );
}

#[test]
fn mint_obligations_follow_the_public_api_not_the_credited_amount() {
    let token = include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let plain = format!("{}}}", token.split_once("    spec {").unwrap().0);
    let mint_claims = |src: &str| {
        soro::Source::new(src, Path::new("."))
            .guarantees()
            .unwrap()
            .methods
            .remove("mint")
            .unwrap()
            .claims
            .into_iter()
            .map(|c| c.text)
            .collect::<Vec<_>>()
    };
    let expected = mint_claims(&plain);
    assert!(
        expected.iter().any(|c| c.contains("balance(to)"))
            && expected.iter().any(|c| c.contains("total_supply()"))
    );
    assert!(
        !expected.iter().any(|c| c.contains("admin"))
            && !expected.iter().any(|c| c.contains("paused()"))
    );
    let extra = plain.replace("token.issue(to, amount)", "token.issue(to, amount + 1i128)");
    assert_eq!(mint_claims(&extra), expected);
    let renamed = plain
        .replace("fn mint(to:", "fn mint(result:")
        .replace("token.issue(to, amount)", "token.issue(result, amount)");
    let renamed = mint_claims(&renamed);
    assert_eq!(renamed.len(), expected.len());
    assert!(renamed.iter().any(|c| c.contains("balance(args.result)")));
    let combined = mint_claims(token);
    assert!(
        combined
            .iter()
            .any(|c| c.contains("authorized(old(admin))"))
            && combined.iter().any(|c| c.contains("!old(paused())"))
    );
}

#[test]
fn constants_cannot_replace_the_return_value_in_specs() {
    for clause in [
        "ping() { ensures result == 0 }",
        "ping() { ensures old(result) == 0 }",
        "rule check_ping() { call ping(); let x = result; assert x == 0 }",
    ] {
        let src = format!(
            "contract Example {{
                const result = 0
                pub fn ping() -> u32 {{ return 1 }}
                spec {{ {clause} }}
            }}"
        );
        let err = soro::compile(&src).unwrap_err();
        assert!(err.contains("invalid constant name `result`"), "{err}");
    }
}

#[test]
fn result_fields_cannot_select_a_storage_record() {
    let src = "contract Offers {
        struct Offer { seller: Address }
        instance result: Offer
        pub fn replace(caller: Address, next: Address) -> Address {
            auth caller
            write result = Offer(seller: caller)
            return next
        }
        spec { replace(who, next) { ensures authorized(result.seller) } }
    }";
    soro::compile(&src.replace("result", "current")).unwrap();
    for field in ["result.seller", "old(result.seller)"] {
        let err = soro::compile(&src.replace("result.seller", field)).unwrap_err();
        assert!(err.contains("fields of `result`"), "{err}");
    }
    soro::compile(
        "contract Count {
            instance result: u32
            pub fn get() -> u32 { return read result ?? 0 }
            spec { get() { ensures result == (read result ?? 0) } }
        }",
    )
    .unwrap();
}

#[test]
fn reject_invalid_observations_before_emission() {
    for clause in [
        "authorized(value)",
        "old(result) == value",
        "old(old(value)) == value",
        "increment(user, value) == result",
        "total(value) == 1",
        "result + true",
        "read totals[user] ?? false",
        "user == 0",
        "result",
        "missing()",
    ] {
        let err = soro::compile(&TALLIES.replace("authorized(user)", clause)).unwrap_err();
        assert!(err.starts_with("7:"), "{clause}: {err}");
    }
    for bad in [
        TALLIES.replace("increment(user, value)", "increment(value, user)"),
        TALLIES.replace("increment(user, value)", "unknown(user, value)"),
        TALLIES.replace("persistent", "temporary"),
        TALLIES.replace("spec {", "spec { invariant authorized(user)\n"),
    ] {
        assert!(soro::compile(&bad).is_err());
    }
}

#[test]
fn invariant_covers_unspecified_entries() {
    let text = TALLIES.replace("spec {", "spec { invariant 1 > -2i128\n");
    let source = soro::Source::new(&text, Path::new("."));
    let bundle = source.emit_certora().unwrap();
    let names: Vec<&str> = bundle.rules().iter().map(|r| r.name.as_str()).collect();
    for name in [
        "__certora_inv_0_step_total",
        "__certora_inv_0_step_increment",
        "__certora_method_increment",
    ] {
        assert!(names.contains(&name), "missing {name} in {names:?}");
    }
}

#[test]
fn getter_defaults_treat_signed_zero_as_zero() {
    let source = "contract Counter {
        instance n: i32
        pub view fn get() -> i32 { return read n ?? -0i32 }
        spec { get() { ensures result == get() } }
    }";
    let zero = source.replace("-0i32", "0i32");
    assert_eq!(
        soro::compile(source).unwrap(),
        soro::compile(&zero).unwrap()
    );
    let lock = |src: &str| {
        soro::Source::new(src, Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    assert_eq!(lock(source), lock(&zero));
    let negative = source.replace("-0i32", "-1i32");
    assert_ne!(lock(source), lock(&negative));
    assert_eq!(lock(&negative), lock(&negative.replace("-1i32", "-1")));
}

#[test]
fn signed_spec_literals_match_their_checked_wire_values() {
    let src = "contract Signed {
        persistent n[k: i32]: i32 key ['N', k]
        pub fn get() -> i32 { return read n[-1] ?? -1 }
        pub fn accept(x: i32) { check x >= -1 else trap }
        spec {
            get() { ensures result == old(read n[-1] ?? -1) }
            accept(x) { ensures x >= -1 }
        }
    }";
    let lock = |text: &str| {
        let (_, claims) = soro::Source::new(text, Path::new("."))
            .emit_certora_with_guarantees()
            .unwrap();
        assert_eq!(
            claims.methods["accept"]
                .claims
                .iter()
                .filter(|c| c.text == "x >= -1")
                .count(),
            1
        );
        claims.render_lock()
    };
    assert_eq!(lock(src), lock(&src.replace("-1", "-1i32")));
    let bad = src.replace("old(read n[-1]", "old(read n[-4294967296]");
    let err = soro::compile(&bad).unwrap_err();
    assert!(err.contains("out-of-range literal -4294967296"), "{err}");
}

#[test]
fn rule_bindings_get_literal_context_from_either_operand() {
    let source = |expr: &str| {
        format!(
            "contract Example {{
            const ONE = 1
            instance n: i64
            pub view fn count() -> i64 {{ return read n ?? 0 }}
            pub fn id(x: i64) -> i64 {{ return x }}
            spec {{ rule checkit(x: i64) {{
                let y = {expr}
                call id(y)
                assert result == y
            }} }}
        }}"
        )
    };
    for expr in [
        "if x < 0 { -1 } else { x }",
        "if x < 0 { x } else { -9223372036854775808 }",
        "9223372036854775807 + x",
        "x - -9223372036854775808",
        "-0 * x",
        "x + ONE",
        "-ONE + x",
        "if true { x } else { -ONE }",
        "old(count())",
        "old(read n ?? 0)",
        "old(x)",
    ] {
        let src = source(expr);
        let lock = |s: &str| {
            soro::Source::new(s, Path::new("."))
                .emit_certora_with_guarantees()
                .unwrap()
                .1
                .render_lock()
        };
        assert_eq!(lock(&src), lock(&src.replace("let y =", "let y: i64 =")));
    }
    for expr in [
        "x + 9223372036854775808",
        "if true { -9223372036854775809 } else { x }",
    ] {
        let err = soro::compile(&source(expr)).unwrap_err();
        assert!(err.contains("invalid i64 literal"), "{err}");
    }
    let default = |expr: &str| source(expr).replace("i64", "u32");
    for expr in ["1 + -0", "-0 + 1", "if true { 1 } else { 0 }"] {
        soro::emit_certora(&default(expr)).unwrap();
    }
    for expr in [
        "-1",
        "1 + -1",
        "-1 + 1",
        "if true { 1 } else { -1 }",
        "if true { -1 } else { 1 }",
    ] {
        let err = soro::compile(&default(expr)).unwrap_err();
        assert!(err.contains("invalid u32 literal"), "{expr}: {err}");
    }
}

#[test]
fn a_getter_may_renew_the_entry_it_returns() {
    let source = |body: &str| {
        format!(
            "contract Example {{
                persistent b[a: Address]: i128 key ['B', a]
                persistent c[a: Address]: i128 key ['C', a]
                spec {{ set(a, n) {{ ensures get(a) == n }} }}
                pub fn get(a: Address) -> i128 {{ {body} }}
                pub fn set(a: Address, n: i128) {{ write b[a] = n }}
            }}"
        )
        .replace("; ", "\n")
    };
    let renew = "extend b[a] to 200 threshold 100 }";
    let claims = |source: &str| {
        let source = soro::Source::new(source, Path::new("."));
        let get = source.guarantees().unwrap().methods.remove("get").unwrap();
        get.claims.into_iter().map(|c| c.text).collect::<Vec<_>>()
    };
    let mut expected = None;
    for body in [
        "return read b[a] ?? 0i128".to_string(),
        format!("if exists b[a] {{ {renew}; return read b[a] ?? 0i128"),
        "if exists b[a] { extend b[a] to 100 + 100 threshold 50 }; return read b[a] ?? 0i128".into(),
        "let v = read b[a]; if is_some(v) { extend b[a] to 200 threshold 5 * 20 }; return v ?? 0i128".into(),
        format!("let v = read b[a]; if is_some(v) {{ {renew}; return v ?? 0i128"),
    ] {
        let claims = claims(&source(&body));
        assert!(claims.iter().any(|c| c.starts_with("result == old(")));
        assert_eq!(*expected.get_or_insert(claims.clone()), claims, "{body}");
    }
    // Anything else could return a different value than the entry.
    for body in [
        format!("if exists b[a] {{ {renew} else {{}}; return read b[a] ?? 0i128"),
        format!("if exists c[a] {{ {renew}; return read b[a] ?? 0i128"),
        format!("if exists b[a] {{ {renew}; return read c[a] ?? 0i128"),
        "let v = read b[a]; if is_some(v) { extend c[a] to 200 threshold 100 }; return v ?? 0i128".into(),
        "let v = read b[a]; if is_some(v) { extend instance to 200 threshold 100 }; return v ?? 0i128".into(),
        format!(
            "if exists b[a] {{ {renew} else {{ write b[a] = 1i128 }}; return read b[a] ?? 0i128"
        ),
        format!("let v = read b[a]; if is_some(v) {{ {renew} else {{}}; return v ?? 0i128"),
        format!("let v = read b[a]; if is_some(v) {{ {renew}; return (v ?? 0i128) + 1i128"),
        format!(
            "let v = read b[a]; if is_some(v) {{ {renew}; write b[a] = 1i128; return v ?? 0i128"
        ),
        format!(
            "let w = read c[a]; let v = read b[a]; if is_some(v) {{ {renew}; return w ?? 0i128"
        ),
        "let v = read b[a]; if is_some(v) { write b[a] = 1i128 }; return v ?? 0i128".to_string(),
    ] {
        let error = soro::compile(&source(&body)).unwrap_err();
        assert!(
            error.contains("expected a public getter"),
            "{body}: {error}"
        );
    }
}

#[test]
fn renewal_cannot_hide_calls_in_guards_keys_or_lifetimes() {
    let key = "fn key(a: Address) -> Address { write changed = true; return a }";
    let ttl = "fn ttl() -> u32 { write changed = true; return 100 }";
    let cases = [
        (
            "fn is_some(v: i128?, n: u32) -> bool { write changed = true; return true }",
            "let v = read b[a]; if is_some(v, 0) { extend b[a] to 200 threshold 100 }; return v ?? 0i128",
        ),
        (
            "fn is_some() -> bool { return true }",
            "let v = read b[a]; if is_some() { extend b[a] to 200 threshold 100 }; return v ?? 0i128",
        ),
        (
            key,
            "if exists b[key(a)] { extend b[a] to 200 threshold 100 }; return read b[a] ?? 0i128",
        ),
        (
            key,
            "let v = read b[a]; if is_some(v) { extend b[key(a)] to 200 threshold 100 }; return v ?? 0i128",
        ),
        (
            ttl,
            "if exists b[a] { extend b[a] to ttl() threshold 50 }; return read b[a] ?? 0i128",
        ),
        (
            ttl,
            "if exists b[a] { extend b[a] to 100 + ttl() threshold 50 }; return read b[a] ?? 0i128",
        ),
        (
            ttl,
            "let v = read b[a]; if is_some(v) { extend b[a] to 200 threshold ttl() }; return v ?? 0i128",
        ),
    ];
    for (helper, body) in cases {
        let source = format!(
            "contract Example {{
                persistent b[a: Address]: i128 key ['B', a]
                instance changed: bool
                {helper}
                pub fn get(a: Address) -> i128 {{ {body} }}
                pub fn set(a: Address, n: i128) {{ write b[a] = n }}
            }}"
        );
        let guarantees = soro::Source::new(&source, Path::new("."))
            .guarantees()
            .unwrap();
        assert!(
            !guarantees.methods["get"]
                .claims
                .iter()
                .any(|c| c.text.starts_with("result == old(")),
            "{body}"
        );
        let with_spec = source.replace(
            "pub fn get",
            "spec { set(a, n) { ensures get(a) == n } }\n pub fn get",
        );
        let error = soro::compile(&with_spec).unwrap_err();
        assert!(
            error.contains("expected a public getter"),
            "{body}: {error}"
        );
    }
}
