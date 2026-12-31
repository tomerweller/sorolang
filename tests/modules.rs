use soroban_sdk::{Address, Env, Symbol, testutils::Address as _, token::TokenClient};
const HARBOR: &str = include_str!("../examples/harbor/harbor.soro");

#[path = "support/scratch.rs"]
mod scratch;
use scratch::Scratch;
#[path = "support/spec.rs"]
mod spec;
use spec::spec_entries;

#[test]
fn branching_module_imports_have_a_shared_limit() {
    let root = Scratch::new("module");
    std::fs::write(root.join("m0.soro"), "contract Leaf {}").unwrap();
    for i in 1..=9 {
        let child = i - 1;
        std::fs::write(
            root.join(format!("m{i}.soro")),
            format!(r#"contract Node {{ module a = "./m{child}"() module b = "./m{child}"() }}"#),
        )
        .unwrap();
    }
    let src = r#"contract Root { module tree = "./m9"() pub fn ok() {} }"#;
    let error = soro::Source::new(src, &root).compile().unwrap_err();
    assert!(error.contains("import expansion exceeds 256"), "{error}");

    let src = format!("contract Root {{ {} }}", "use \"./shared\" ".repeat(300));
    std::fs::write(root.join("shared.soro"), "pub fn ok() {}").unwrap();
    soro::Source::new(&src, &root).compile().unwrap();
}

#[test]
fn scoped_authorization_resolves_constants_in_the_declaring_module() {
    let root = Scratch::new("module");
    let parent = r#"contract Parent {
        const LIMIT = 9
        module child = "./child"()
        policy child { always: sign }
        export sign from child
    }"#;
    let compile = |decl: &str, value: &str| {
        std::fs::write(
            root.join("child.soro"),
            format!(
                "contract Child {{
                {decl}
                pub fn sign(who: Address) {{ auth who for ({value}) }}
            }}"
            ),
        )
        .unwrap();
        soro::Source::new(parent, &root).compile()
    };
    assert_eq!(
        compile("const LIMIT = 5", "LIMIT").unwrap(),
        compile("", "5").unwrap()
    );
    assert!(compile("", "LIMIT").is_err());
}

#[test]
fn fungible_profile_requires_the_complete_transfer_signature() {
    let root = Scratch::new("module");
    let parent = r#"contract Parent {
        module token = "./token"()
        policy token { always: transfer }
        export SEP41 from token
        instance supply: i128
        init() {}
        pub view fn total_supply() -> i128 { return read supply ?? 0 }
    }"#;
    for (recipient, body, compatible) in [
        ("bool", "{}", false),
        ("Address", "-> bool { return true }", false),
        ("Address", "{}", true),
        ("MuxedAddress", "{}", true),
    ] {
        std::fs::write(
            root.join("token.soro"),
            format!(
                "contract Token {{
                group SEP41 {{ transfer }}
                pub fn transfer(from: Address, to: {recipient}, amount: i128) {body}
            }}"
            ),
        )
        .unwrap();
        let guarantees = soro::Source::new(parent, &root).guarantees().unwrap();
        assert_eq!(guarantees.fungible, compatible, "{recipient} {body}");
        assert_eq!(
            guarantees
                .render_lock()
                .contains("ensures authorized(from)"),
            compatible
        );
    }
}

#[test]
fn imported_parameter_names_are_local_to_their_method() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child { pub fn pay(current: Address) { auth current } }",
    )
    .unwrap();
    let source = r#"contract Parent {
        struct Row { owner: Address }
        instance current: Row
        module child = "./child"()
        policy child { always: pay }
        export pay from child
        spec { pay(who) {
            ensures authorized(who)
            ensures authorized(old(current.owner))
        } }
    }"#;
    let lock = soro::Source::new(source, &root)
        .guarantees()
        .unwrap()
        .render_lock();
    assert!(lock.contains("authorized(old(current.owner))"), "{lock}");
    let invalid = source.replace("who", "current");
    assert!(soro::Source::new(&invalid, &root).compile().is_err());
}

#[test]
fn module_claims_use_source_paths() {
    let lock = soro::Source::new(HARBOR, std::path::Path::new("examples/harbor"))
        .guarantees()
        .unwrap()
        .render_lock();
    assert!(!lock.contains('$'), "{lock}");
    assert!(
        lock.lines()
            .any(|line| line.trim() == "ensures authorized(old(control.admin))"),
        "{lock}"
    );
}

#[test]
fn underscores_in_module_names_do_not_alias_members() {
    let root = Scratch::new("module");
    let source = r#"contract Parent {
        module a = "./left"()
        module a_b = "./right"()
        pub view fn sum() -> u32 { return a.b_c() + a_b.c() }
    }"#;
    for (file, prefix, value) in [("left", "b_", 1), ("right", "", 2)] {
        std::fs::write(
            root.join(format!("{file}.soro")),
            format!(
                "contract Child {{
                const {prefix}K = {value}
                pub view fn {prefix}c() -> u32 {{ return {prefix}K }}
            }}"
            ),
        )
        .unwrap();
    }
    let main = root.join("main.soro");
    std::fs::write(
        &main,
        format!("{source}\ntest \"distinct\" {{ assert sum() == 3 }}"),
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    for (file, prefix) in [("left", "b_"), ("right", "")] {
        std::fs::write(
            root.join(format!("{file}.soro")),
            format!(
                "contract Child {{
                persistent {prefix}key: u32
                pub view fn {prefix}c() -> u32 {{ return 0 }}
            }}"
            ),
        )
        .unwrap();
    }
    let error = soro::Source::new(source, &root).compile().unwrap_err();
    assert!(error.contains("aliased or oversized module key"), "{error}");
}

#[test]
fn local_bindings_cannot_turn_collection_updates_into_module_calls() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child { pub view fn append(x: u32) -> [u32] { return [99] } }",
    )
    .unwrap();
    for function in [
        "fn f(items: [u32]) -> [u32] { return items.append(2) }",
        "fn f() -> [u32] { let items = [1]; return items.append(2) }",
        "fn f() -> [u32] { return (let items = [1]; items.append(2)) }",
        "fn f(xs: [u32]?) -> [u32] { return match xs { Some(items) => items.append(2), None => [2] } }",
    ] {
        let source =
            format!(r#"contract Parent {{ module items = "./child"() pub view {function} }}"#);
        let error = soro::Source::new(&source, &root).compile().unwrap_err();
        assert!(
            error.contains("module alias `items`"),
            "{function}: {error}"
        );
    }
}

#[test]
fn module_aliases_cannot_hide_a_type_from_any_import() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("methods.soro"),
        "contract Methods { pub view fn V(n: u32) -> u32 { return n } }",
    )
    .unwrap();
    std::fs::write(
        root.join("types.soro"),
        "contract Types { union m { V(u32) } }",
    )
    .unwrap();
    for alias in ["a", "m", "z"] {
        let source = if alias == "m" {
            r#"contract C { module m = "./types"() pub fn get() {} }"#.to_owned()
        } else {
            format!(
                r#"contract C {{
                    module m = "./methods"()
                    module {alias} = "./types"()
                    pub view fn get() -> u32 {{ return m.V(3) }}
                }}"#
            )
        };
        let result = soro::Source::new(&source, &root).compile();
        assert!(
            result.is_err_and(|e| e.contains("module alias `m` conflicts with declaration")),
            "type imported as {alias}"
        );
    }
}

#[test]
fn parent_docs_win_when_a_module_shares_a_type() {
    let root = Scratch::new("module");
    let source = r#"contract Parent {
        module child = "./child"()
        /// Public record.
        struct Row {
            /// Public field.
            value: u32
        }
        pub view fn echo(row: Row) -> Row { return row }
    }"#;
    std::fs::write(
        root.join("child.soro"),
        r#"contract Child {
            /// Imported record.
            struct Row {
                /// Imported field.
                value: u32
            }
        }"#,
    )
    .unwrap();
    let compile = |s: &str| soro::Source::new(s, &root).compile().unwrap();
    assert_eq!(
        compile(source),
        compile(&source.replace(r#"module child = "./child"()"#, ""))
    );
}

#[test]
fn declared_constructors_win_over_test_helpers() {
    let dir = Scratch::new("constructors");
    std::fs::write(
        dir.join("child.soro"),
        "contract Child { event store('s') { n: u32 } pub fn log(n: u32) { emit store(n) } }",
    )
    .unwrap();
    let source = r#"
        contract C {
            module child = "./child"()
            policy child { always: log }
            event deploy('d') { n: u32 }
            event some('o') { n: u32 }
            struct target { n: u32 }
            struct hex(String)
            pub fn go() { emit deploy(1); emit some(2); child.log(3) }
            pub view fn record(t: target, h: hex) -> u32 { return t.n }
        }
        test "constructors" {
            go()
            assert events == [deploy(1), some(2), store(3)]
            assert record(target(n: 4), hex("ff")) == 4
            assert env::hex("ff").length == 1
        }"#;
    let path = dir.join("main.soro");
    std::fs::write(&path, source).unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 1);
}

#[test]
fn groups_cannot_shadow_reexported_methods() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child { pub view fn read() -> u32 { return 1 } }",
    )
    .unwrap();
    std::fs::write(
        root.join("middle.soro"),
        r#"contract Middle {
            module child = "./child"()
            export read from child
            pub view fn other() -> u32 { return 2 }
            group read { other }
        }"#,
    )
    .unwrap();
    let source = r#"contract App { module m = "./middle"() export read from m }"#;
    let error = soro::Source::new(source, &root).compile().unwrap_err();
    assert!(error.contains("group and function share a name"), "{error}");
}

#[test]
fn events_and_error_groups_cannot_publish_the_same_type_name() {
    let root = Scratch::new("module");
    let errors = "errors Clash { Bad = 1 }";
    let event = "event Clash() { x: u32 }";
    std::fs::write(
        root.join("child.soro"),
        format!(
            "contract Child {{ {errors} pub view fn check_it() -> bool {{ return fail Bad }} }}"
        ),
    )
    .unwrap();
    for declarations in [
        format!("{errors} {event}"),
        format!("{event} {errors}"),
        format!(r#"module m = "./child"() export check_it from m {event}"#),
    ] {
        let source = format!("contract App {{ {declarations} pub fn run() {{ emit Clash(1) }} }}");
        let error = soro::Source::new(&source, &root).compile().unwrap_err();
        assert!(
            error.contains("conflicting event declaration `Clash`"),
            "{error}"
        );
    }
    let main = root.join("main.soro");
    std::fs::write(
        &main,
        r#"contract App { module m = "./child"() export check_it from m }
        test "export" { assert try check_it() == error(Clash.Bad) }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
}

#[test]
fn export_docs_are_scoped_to_the_published_spec() {
    use soroban_env_host::xdr::ScSpecEntry;
    use wasmparser::{Parser, Payload};
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        r#"contract Child {
        errors TokenError {
            /// Original error.
            Overflow = 1
        }
        group Both { read, other }
        /// Original \x20
        pub view fn read(
            /// Argument \x20
            n: u32
        ) -> u32 { return n }
        pub view fn other() -> u32 { return 2 }
    }"#,
    )
    .unwrap();
    std::fs::write(
        root.join("middle.soro"),
        r#"contract Middle {
        module child = "./child"()
        /// Intermediate
        export Both from child
        group Both { read, other }
    }"#,
    )
    .unwrap();
    let compile = |module: &str, exports: &str| {
        let source = format!(
            r#"contract App {{ module m = "./{module}"()
            {exports}
        }}"#
        );
        soro::Source::new(&source, &root).compile()
    };
    let inspect = |module: &str, exports: &str, read: &str, other: &str, error: &str| {
        let wasm = compile(module, exports).unwrap();
        let mut sections = vec![];
        for payload in Parser::new(0).parse_all(&wasm) {
            let payload = payload.unwrap();
            if !matches!(payload, Payload::CustomSection(_))
                && let Some((id, range)) = payload.as_section()
            {
                sections.push((id, wasm[range.start as usize..range.end as usize].to_vec()));
            }
        }
        let entries = spec_entries(&wasm);
        let [
            ScSpecEntry::UdtErrorEnumV0(errors),
            ScSpecEntry::FunctionV0(first),
            ScSpecEntry::FunctionV0(second),
        ] = entries.as_slice()
        else {
            panic!("{entries:?}")
        };
        assert_eq!(errors.cases[0].doc.as_slice(), error.as_bytes());
        assert_eq!(first.doc.as_slice(), read.as_bytes());
        assert_eq!(first.inputs[0].doc.as_slice(), br"Argument \x20");
        assert_eq!(second.doc.as_slice(), other.as_bytes());
        sections
    };
    let original = "Original error.";
    let baseline = inspect(
        "child",
        "export Both from m",
        r"Original \x20",
        "",
        original,
    );
    assert_eq!(
        baseline,
        inspect(
            "child",
            "///\nexport Both from m\n///\nexport error TokenError.Overflow from m",
            "",
            "",
            ""
        )
    );
    let prefix = format!("{}a", "é".repeat(511));
    let exact = format!(
        "/// {prefix}\\x20\nexport read from m\nexport other from m\n/// Legacy\nexport error TokenError.Overflow from m"
    );
    assert_eq!(
        baseline,
        inspect(
            "middle",
            &exact,
            &format!("{prefix} "),
            "Intermediate",
            "Legacy"
        )
    );
    assert_eq!(
        baseline,
        inspect(
            "middle",
            "/// \\\\x20\nexport read, other from m",
            r"\x20",
            r"\x20",
            original
        )
    );
    assert_eq!(
        baseline,
        inspect(
            "middle",
            "export Both from m",
            "Intermediate",
            "Intermediate",
            original
        )
    );
    assert!(
        compile("child", &exact.replacen("a\\x20", "aa\\x20", 1))
            .unwrap_err()
            .contains("documentation exceeds 1024 bytes")
    );
    for invalid in [
        "export error TokenError.Overflow from m",
        "///\nexport error TokenError.Unknown from m",
        "///\nexport error Overflow from m",
        "///\nexport error TokenError.Overflow from unknown",
        "///\nexport error TokenError.Overflow from m\n/// Twice\nexport error TokenError.Overflow from m",
        "errors Local { Bad = 2 }\n///\nexport error Local.Bad from m",
        "module n = \"./child\"()\n///\nexport error TokenError.Overflow from m",
        "///\nexport read from m",
    ] {
        assert!(
            compile("child", &format!("export Both from m\n{invalid}")).is_err(),
            "{invalid}"
        );
    }
}

#[test]
fn guard_covers_exported_and_local_calls() {
    let src = HARBOR.replacen(
        "errors {",
        "pub fn via(to: Address) { mint(to, 1i128) } errors {",
        1,
    );
    let wasm = soro::compile(&src).unwrap();
    let env = Env::default();
    let owner = Address::generate(&env);
    let user = Address::generate(&env);
    let id = env.register(wasm.as_slice(), (&owner, 1000i128));
    let token = TokenClient::new(&env, &id);
    env.mock_all_auths();
    env.invoke_contract::<()>(&id, &Symbol::new(&env, "pause"), soroban_sdk::vec![&env]);
    token.approve(&owner, &user, &100, &1000);
    assert!(token.try_transfer_from(&user, &owner, &user, &5).is_err());
    assert!(token.try_transfer(&owner, &user, &5).is_err());
    assert!(token.try_burn(&owner, &5).is_err());
    assert!(token.try_burn_from(&user, &owner, &5).is_err());
    use soroban_sdk::IntoVal;
    assert!(
        env.try_invoke_contract::<(), soroban_sdk::Error>(
            &id,
            &Symbol::new(&env, "via"),
            (&user,).into_val(&env)
        )
        .is_err()
    );
    assert_eq!(token.allowance(&owner, &user), 100);
    env.invoke_contract::<()>(&id, &Symbol::new(&env, "unpause"), soroban_sdk::vec![&env]);
    token.transfer_from(&user, &owner, &user, &5);
    assert_eq!(token.balance(&user), 5);
}

#[test]
fn qualified_expressions_keep_module_visibility_guards_and_effects() {
    let src = r#"contract App {
        module token = "openzeppelin/fungible"()
        init() { token.init() }
        policy token {
            when enabled() else Disabled: balance
            always: set_metadata, total_supply, approve, issue, issue_untracked, increase_supply,
                transfer, transfer_from, burn, burn_from, burn_untracked, burn_from_untracked,
                issue_shares, redeem_shares, move_authorized
        }
        errors { Disabled = 1 }
        view fn enabled() -> bool { return false }
        pub fn empty(account: Address) -> bool { return token.balance(account) == 0i128 }
    }
    test "guarded" { assert env::fails(empty(env::address(1))) == env::error(1) }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
    for invalid in [
        src.replace("pub fn empty", "pub view fn empty"),
        src.replace("token.balance(account)", "token.add(0i128, 0i128)"),
        src.replace("token.balance(account)", "balance(account)"),
        src.replace("token.balance(account)", "token.balance(1)"),
    ] {
        assert!(soro::compile(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn reject_incomplete_policies_and_hidden_access() {
    for src in [
        HARBOR.replace(", burn_from", ""),
        HARBOR.replace("always: approve", "always: burn, approve"),
        HARBOR.replace("export mint", "export issue"),
        HARBOR.replace("export mint", "export burn"),
        HARBOR.replace(
            "export mint",
            "persistent theft: i128 key 'token_balances' export mint",
        ),
        HARBOR.replace(
            "export mint",
            "pub fn bypass() { token.issue(self, 100i128) } export mint",
        ),
        HARBOR.replace(
            "export mint",
            "pub fn bypass() { token.init(self, 100i128) } export mint",
        ),
    ] {
        assert!(soro::compile(&src).is_err(), "{src}")
    }
}

#[test]
fn qualified_calls_resolve_nested_arguments_and_check_each_initializer_once() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child {
            init(n: u32) {}
            fn hidden() {}
            pub view fn value() -> u32 { return 1 }
            pub fn set(n: u32) {}
        }",
    )
    .unwrap();
    let src = r#"contract Parent {
        module a = "./child"()
        module b = "./child"()
        policy a { always: set }
        policy b { always: set }
        init() { b.init(0); a.init(b.value()) }
        pub fn change() { a.set(b.value()) }
    }"#;
    let compile = |text: &str| soro::Source::new(text, &root).compile();
    compile(src).unwrap();
    compile(
        r#"contract Parent {
        module upgrade = "./child"()
        policy upgrade { always: set }
        init() { upgrade.init(0) }
        pub fn change() { upgrade.set(upgrade.value()) }
    }"#,
    )
    .unwrap();
    for (from, to, expected) in [
        ("a.init(b.value())", "", "missing a.init in constructor"),
        ("b.init(0)", "b.init(0); b.init(1)", "only once in init"),
        ("a.set(b.value())", "a.init(0)", "only once in init"),
        ("a.set(b.value())", "a.set(b.init(0))", "only once in init"),
        (
            "a.set(b.value())",
            "a.hidden()",
            "private or unknown module method `hidden`",
        ),
        (
            "b.value()",
            "b.hidden()",
            "private or unknown module method `hidden`",
        ),
        (
            "a.set(b.value())",
            "other.set()",
            "unknown function `other.set`",
        ),
    ] {
        let error = compile(&src.replace(from, to)).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn init_names_only_the_constructor_in_a_module() {
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child { pub fn init() {} }",
    )
    .unwrap();
    let src = r#"contract Parent {
        module child = "./child"()
        policy child { always: init }
        pub fn change() { child.init() }
    }"#;
    let err = soro::Source::new(src, &root).compile().unwrap_err();
    assert!(err.contains("`init` is reserved"), "{err}");
}

#[test]
fn module_initialization_must_be_unconditional_even_in_nested_else() {
    let src = HARBOR.replace(
        "control.init(admin)",
        "if false {} else if true { control.init(admin) }",
    );
    let error = soro::compile(&src).unwrap_err();
    assert!(
        error.contains("module initialization only once in init"),
        "{error}"
    );
}

#[test]
fn existing_modules_require_constructorless_contracts() {
    let upgrade = include_str!("../examples/openzeppelin/upgradeable/lazy_v2.soro");
    assert!(soro::compile(&upgrade.replace("(existing)", "()")).is_err());
    assert!(soro::compile(&upgrade.replace("struct Score", "init() {} struct Score")).is_err());
    let root = Scratch::new("module");
    std::fs::write(
        root.join("child.soro"),
        "contract Child {
            instance n: u32
            init() { write n = 42 }
            pub view fn get() -> u32 { return read n else trap }
        }",
    )
    .unwrap();
    std::fs::write(
        root.join("wrapper.soro"),
        r#"contract Wrapper { module child = "./child"(existing) export get from child }"#,
    )
    .unwrap();
    let src = r#"contract Parent { module w = "./wrapper"() export get from w }"#;
    soro::Source::new(src, &root).compile().unwrap();
    let parent = src.replace("export", "init() {} export");
    let err = soro::Source::new(&parent, &root).compile().unwrap_err();
    assert!(err.contains("constructorless upgrade"), "{err}");
}

#[test]
fn delegated_roles_survive_admin_renunciation_and_reindex_members() {
    use soroban_sdk::{IntoVal, Vec};
    let wasm = soro::compile(include_str!(
        "../examples/openzeppelin/confidential/allowlist_policy.soro"
    ))
    .unwrap();
    let e = Env::default();
    let admin = Address::generate(&e);
    let manager = Address::generate(&e);
    let other = Address::generate(&e);
    let id = e.register(wasm.as_slice(), (&admin, &manager));
    e.mock_all_auths();
    let role = Symbol::new(&e, "manager");
    let delegate = Symbol::new(&e, "delegate");
    let call = |name, args| e.invoke_contract::<()>(&id, &Symbol::new(&e, name), args);
    call("grant_role", (&other, &delegate, &admin).into_val(&e));
    call("set_role_admin", (&role, &delegate).into_val(&e));
    call("renounce_admin", soroban_sdk::vec![&e]);
    call("grant_role", (&other, &role, &other).into_val(&e));
    call("revoke_role", (&manager, &role, &other).into_val(&e));
    assert_eq!(
        e.invoke_contract::<Option<u32>>(
            &id,
            &Symbol::new(&e, "has_role"),
            (&other, &role).into_val(&e)
        ),
        Some(0)
    );
    assert_eq!(
        e.invoke_contract::<Address>(
            &id,
            &Symbol::new(&e, "get_role_member"),
            (&role, 0u32).into_val(&e)
        ),
        other
    );
    call("renounce_role", (&role, &other).into_val(&e));
    assert_eq!(
        e.invoke_contract::<Vec<Symbol>>(
            &id,
            &Symbol::new(&e, "get_existing_roles"),
            soroban_sdk::vec![&e]
        ),
        soroban_sdk::vec![&e, delegate]
    );
}

#[test]
fn qualified_policy_errors_bind_host_and_lock_in_the_defining_scope() {
    use std::fs;
    let root = Scratch::new("module");
    fs::write(
        root.join("child.soro"),
        r#"contract Child {
        errors Inner { Denied = 301 }
        instance val: u32
        pub fn checked() { check false else Denied }
        pub fn required() -> u32 { return read val else Denied }
        pub fn failed() -> u32 { return fail Denied }
        pub fn guarded() {}
    }"#,
    )
    .unwrap();
    let src = r#"contract Parent {
        module child = "./child"()
        errors Outer { Denied = 404 }
        view fn allowed() -> bool { return false }
        policy child {
            always: checked, required, failed
            when allowed() else Outer.Denied: guarded
        }
        export checked, required, failed, guarded from child
    }
    test "defining scope" {
        assert env::fails(checked()) == env::error(301)
        assert env::fails(required()) == env::error(301)
        assert env::fails(failed()) == env::error(301)
        assert env::fails(guarded()) == env::error(404)
    }"#;
    let main = root.join("main.soro");
    fs::write(&main, src).unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    let lock = |source: &str| {
        soro::Source::new(source, &root)
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let original = lock(src);
    assert!(original.contains("else Outer.Denied"));
    assert_ne!(original, lock(&src.replacen("404", "405", 1)));
    let child = root.join("child.soro");
    let inner = fs::read_to_string(&child).unwrap();
    fs::write(&child, inner.replace("301", "302")).unwrap();
    assert_eq!(
        original,
        lock(src),
        "unselected error must not bind the policy"
    );
    let ambiguous = src.replace("else Outer.Denied", "else Denied");
    assert!(
        soro::Source::new(&ambiguous, &root)
            .compile()
            .unwrap_err()
            .contains("ambiguous error")
    );
    // An initially unambiguous policy must retain its code and lock binding
    // when an outer module introduces another Denied case.
    fs::write(&child, inner.replace("Denied", "Other")).unwrap();
    fs::write(&main, &ambiguous).unwrap();
    let wrapper = r#"contract Wrapper {
        module m = "./main"()
        errors WrapperError { Denied = 500 }
        policy m { always: checked, required, failed, guarded }
        export guarded from m
    }
    test "nested policy" { assert env::fails(guarded()) == env::error(404) }"#;
    let path = root.join("wrapper.soro");
    fs::write(&path, wrapper).unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 1);
    let nested = lock(wrapper);
    assert!(nested.contains("else Outer.Denied"));
    fs::write(&main, ambiguous.replacen("404", "405", 1)).unwrap();
    assert_ne!(nested, lock(wrapper));
}

#[test]
fn throws_checks_defining_scope_and_reexported_policy() {
    use std::fs;
    let root = Scratch::new("module");
    let child = root.join("child.soro");
    let inner = "contract Child {
        errors Inner { Denied = 301 }
        pub fn checked() throws Inner { check false else Denied }
    }";
    fs::write(&child, inner).unwrap();
    let parent = r#"contract Parent {
        module child = "./child"()
        errors Outer { Denied = 404 }
        view fn allowed() -> bool { return false }
        policy child { always: checked }
        export checked from child
        pub fn call_child() throws Inner { child.checked() }
    }"#;
    let compile = |src: &str| soro::Source::new(src, &root).compile();
    compile(parent).unwrap();
    let guarded = parent.replace("always:", "when allowed() else Outer.Denied:");
    assert!(compile(&guarded).unwrap_err().contains("not in `Inner`"));
    fs::write(&child, inner.replace("throws Inner", "throws Outer")).unwrap();
    assert!(
        compile(parent)
            .unwrap_err()
            .contains("unknown error group `Outer`")
    );
}

#[test]
fn reject_specialization() {
    assert!(soro::compile("contract C { fn f<T: Ordered>(a: T) -> T { return a } }").is_err());
}

#[test]
fn client_import_has_no_wasm_overhead() {
    let swap = include_str!("../examples/swap/swap.soro");
    let inline = swap.replace(
        r#"use "stellar/token""#,
        "interface Token { fn transfer(from: Address, to: Address, amount: i128) }",
    );
    assert_eq!(
        soro::compile(swap).unwrap(),
        soro::compile(&inline).unwrap()
    );
}

#[test]
fn stellar_auth_context_is_independent_of_account_policies() {
    use sha2::{Digest, Sha256};
    use soroban_env_host::xdr::{Limited, Limits, ReadXdr, ScSpecEntry};
    use wasmparser::{Parser, Payload};

    let src = r#"contract Custom {
        use "stellar/auth"
        authorize(p: Bytes32, s: Bytes64, c: [Context]) {
            check c.length > 0 else trap
        }
    }"#;
    let wasm = soro::compile(src).unwrap();
    let mut types = std::collections::BTreeMap::new();
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CustomSection(s) = payload.unwrap()
            && s.name() == "contractspecv0"
        {
            let mut data = s.data();
            while !data.is_empty() {
                let start = data;
                let entry =
                    ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap();
                let name = match entry {
                    ScSpecEntry::UdtStructV0(t) => t.name,
                    ScSpecEntry::UdtUnionV0(t) => t.name,
                    ScSpecEntry::FunctionV0(_) => continue,
                    other => panic!("unexpected auth entry {other:?}"),
                };
                assert!(
                    types
                        .insert(name.to_string(), &start[..start.len() - data.len()])
                        .is_none()
                );
            }
        }
    }
    // Raw SDK 30 simple_account reference.wasm contractspecv0 after its
    // two function entries, including all docs, line breaks and case order.
    let mut digest = Sha256::new();
    for name in [
        "ContractExecutable",
        "ContractExecutableRef",
        "Context",
        "ContractContext",
        "CreateContractHostFnContext",
        "CreateContractWithConstructorHostFnContext",
    ] {
        digest.update(types.remove(name).unwrap());
    }
    assert!(types.is_empty());
    assert_eq!(
        format!("{:x}", digest.finalize()),
        "515ec042026e612ffe2859b99da7e8e308685e08e60556469ea33da49edfc3a8"
    );
    assert!(soro::compile(&src.replace("stellar/auth", "stellar/missing")).is_err());
}

#[test]
fn extensions_share_hooks_but_reject_collisions() {
    let example = include_str!("../examples/openzeppelin/confidential/auditor.soro");
    soro::compile(example).unwrap();
    let hook = "use \"openzeppelin/manager\"";
    for broken in [
        example.replace("openzeppelin/auditor", "missing/auditor"),
        example.replace(hook, ""),
        example.replace(hook, &format!("fn validate() {{}} {hook}")),
    ] {
        assert!(soro::compile(&broken).is_err());
    }
}

#[test]
fn project_sources_resolve_from_entry_and_importer_without_registration() {
    use std::{fs, process::Command};
    let root = Scratch::new("module");
    let lib = root.join("packages/local-math");
    let app = root.join("src");
    fs::create_dir_all(&lib).unwrap();
    fs::create_dir_all(&app).unwrap();
    for namespace in ["stellar", "std"] {
        let package = root.join("packages").join(namespace);
        fs::create_dir_all(&package).unwrap();
        fs::write(package.join("local.soro"), "pub fn surprise() {}").unwrap();
        let source = format!(r#"contract App {{ use "{namespace}/local" }}"#);
        assert!(
            soro::Source::new(&source, &app)
                .compile()
                .unwrap_err()
                .contains("unknown standard import")
        );
        let relative = source.replace("use \"", "use \"./");
        soro::Source::new(&relative, &root.join("packages"))
            .compile()
            .unwrap();
    }
    fs::write(lib.join("core.soro"), "view fn value() -> u32 { return 7 }").unwrap();
    fs::write(
        lib.join("math.soro"),
        r#"use "./core" view fn unused() -> u32 { return 10 }"#,
    )
    .unwrap();
    fs::write(app.join("helper.soro"), r#"use "local-math/core""#).unwrap();
    let src = r#"contract App {
        use "local-math/math"
        use "./helper"
        pub view fn get() -> u32 { return value() }
    } test "answer" { assert get() == 7 }"#;
    fs::write(app.join("main.soro"), src).unwrap();
    let project = soro::Source::new(src, &app);
    let wasm = project.compile().unwrap();
    assert_eq!(
        wasm,
        soro::compile(
            r#"contract App {
        view fn value() -> u32 { return 7 }
        pub view fn get() -> u32 { return value() }
    }"#
        )
        .unwrap()
    );
    let cli = |cmd| {
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .arg(cmd)
            .current_dir(&app)
            .output()
            .unwrap()
    };
    for cmd in ["build", "test", "fmt", "analyze", "emit-certora"] {
        let result = cli(cmd);
        assert!(
            result.status.success(),
            "{cmd}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    assert_eq!(fs::read(app.join("main.wasm")).unwrap(), wasm);
    // A vendored module can use another module relative to its own file.
    fs::write(
        lib.join("inner.soro"),
        "contract Inner { pub view fn number() -> u32 { return 7 } }",
    )
    .unwrap();
    fs::write(
        lib.join("outer.soro"),
        r#"contract Outer {
        module inner = "./inner"()
        export number from inner
        group Values { number }
    }"#,
    )
    .unwrap();
    let nested = r#"contract App {
        module outer = "local-math/outer"()
        export Values from outer
    } test "nested" { assert number() == 7 }"#;
    let path = app.join("nested.soro");
    fs::write(&path, nested).unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 1);
    let sidecar = path.with_extension("test.soro");
    let extra = "test \"extra\" { assert number() == 7 }\r\n";
    fs::write(&sidecar, format!("// companion\r\n{extra}")).unwrap();
    assert_eq!(soro::run_test_file(&path).unwrap(), 2);
    for version in [28, 30] {
        let contents = format!("// companion\r\nprotocol {version}\r\n{extra}");
        fs::write(&sidecar, contents).unwrap();
        let error = soro::run_test_file(&path).unwrap_err();
        assert!(error.starts_with("companion:2:1:"), "{error}");
    }
    fs::remove_file(sidecar).unwrap();
    // The parent must not supply a missing dependency of a vendored module.
    fs::write(
        lib.join("inner.soro"),
        "contract Inner { pub view fn number() -> u32 { return accidental() } }",
    )
    .unwrap();
    let capture = nested.replace(
        "module outer",
        "view fn accidental() -> u32 { return 7 } module outer",
    );
    assert!(
        soro::Source::new(&capture, &app)
            .compile()
            .unwrap_err()
            .contains("accidental")
    );
    fs::write(
        lib.join("inner.soro"),
        r#"contract Inner { module looped = "./outer"() }"#,
    )
    .unwrap();
    assert!(
        soro::run_test_file(&path)
            .unwrap_err()
            .contains("circular import")
    );
    fs::write(lib.join("core.soro"), "view fn value() -> u32 { return 8 }").unwrap();
    assert_ne!(project.compile().unwrap(), wasm);
    fs::write(lib.join("core.soro"), r#"use "./math""#).unwrap();
    assert!(project.compile().unwrap_err().contains("circular import"));
    fs::write(lib.join("core.soro"), r#"use "../outside""#).unwrap();
    assert!(
        project
            .compile()
            .unwrap_err()
            .contains("invalid import path")
    );
}

#[test]
fn deployment_calls_bind_in_the_defining_module() {
    use std::fs;
    let dir = Scratch::new("module");
    let child = dir.join("child.soro");
    let parent = r#"contract Parent {
        module child = "./child"()
        policy child { always: create }
        export create from child
        view fn deploy(hash: Bytes32, salt: Bytes32, args: [Any]) -> Address { return self }
    }"#;
    let src = r#"contract Child {
        pub fn create(hash: Bytes32, salt: Bytes32, args: [Any]) -> Address {
            return deploy(hash, salt, args)
        }
    }"#;
    let project = soro::Source::new(parent, &dir);
    fs::write(&child, src).unwrap();
    let error = project.compile().unwrap_err();
    assert!(error.contains("unknown function `deploy`"), "{error}");

    fs::write(&child, src.replace("deploy(", "host::deploy(")).unwrap();
    assert_eq!(project.analyze().unwrap(), "create: deploy, env:self\n");

    fs::write(
        &child,
        src.replace(
            "pub fn create",
            "view fn deploy(hash: Bytes32, salt: Bytes32, args: [Any]) -> Address {
                return contract_id(self, salt)
            }
            pub fn create",
        ),
    )
    .unwrap();
    assert_eq!(
        project.analyze().unwrap(),
        "$child$deploy: env:self\ncreate: env:self\n"
    );

    // Test helper resolution also has to see methods exported via groups.
    fs::write(
        &child,
        "contract Child {
            group API { deploy }
            pub view fn deploy(n: u32) -> u32 { return n }
        }",
    )
    .unwrap();
    let main = dir.join("main.soro");
    fs::write(
        &main,
        r#"contract Parent { module child = "./child"() export API from child }
        test "method and helper" {
            assert deploy(7) == 7
            assert env::deploy(address(2), "self") == unit
        }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
}

#[test]
fn collection_syntax_cannot_bind_to_module_or_parent_helpers() {
    use std::fs;
    let dir = Scratch::new("module");
    fs::write(
        dir.join("child.soro"),
        r#"contract Child {
            const K = 0
            view fn width(v: [[u32]]) -> u32 { return v[K].length }
            view fn len() -> u32 { return 2 }
            view fn contains(m: [u32:u32], i: u32) -> bool { return false }
            pub view fn ok() -> bool {
                let v = [1] ++ [len()]
                let m = [2: 3]
                return v[1] in m && v.append(3).length == 3 && width([v]) == 2 && v.with(0, 9)[0] == 9
            }
        }"#,
    )
    .unwrap();
    let main = dir.join("main.soro");
    fs::write(
        &main,
        r#"contract Parent {
            instance v: u32
            view fn push(items: [u32], n: u32) -> [u32] { return items }
            view fn get(items: [u32], i: u32) -> u32 { return 0 }
            module child = "./child"()
            export ok from child
        }
        test "operators" { assert ok() }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    let wrapper = dir.join("wrapper.soro");
    fs::write(
        &wrapper,
        r#"contract Wrapper {
            union v { A(u32) }
            module mid = "./main"()
            export ok from mid
        }
        test "nested indexing" { assert ok() }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&wrapper).unwrap(), 1);
}

#[test]
fn qualified_calls_use_the_exported_signature_even_for_builtin_names() {
    use std::fs;
    let dir = Scratch::new("module");
    let child = dir.join("child.soro");
    let src = r#"contract Child {
        group API { len, some }
        pub view fn len(items: [u32]) -> u32 { return 7 }
        pub view fn some(n: u32) -> u64? { return none }
    }"#;
    let parent = r#"contract Parent {
        module c = "./child"()
        export API from c
        pub view fn count() -> u32 { return c.len([1, 2]) }
    }
    test "exported methods" {
        assert count() == 7
        let a: u64? = some(1)
        assert a == unit
    }"#;
    fs::write(&child, src).unwrap();
    let main = dir.join("main.soro");
    fs::write(&main, parent).unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    let wrapper = dir.join("wrapper.soro");
    fs::write(
        &wrapper,
        r#"contract Wrapper { module mid = "./main"() export len, count from mid }
        test "re-export" { assert count() == 7 }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&wrapper).unwrap(), 1);
    fs::write(&child, src.replace("items: [u32]", "")).unwrap();
    let error = soro::Source::new(parent, &dir).compile().unwrap_err();
    assert!(error.contains("wrong argument count"), "{error}");
}

#[test]
fn module_hygiene_shared_imports_and_32_char_vector_keys() {
    use std::fs;
    let root = Scratch::new("module");
    fs::write(
        root.join("child.soro"),
        r#"contract Child {
            use "stellar/token"
            instance long_key: u32 key ['abcdefghijklmnopqrstuvwxyz123456']
            instance step: u32
            const Color = 7
            enum Color { Red, Blue }
            pub view fn tag() -> u32 {
                return match Color.Red { Red => Color, Blue => 0 }
            }
            view fn wide(n: u32, extra: u32) -> u32 { return n + extra }
            view fn repeat() -> u32 { return 1 }
            pub view fn convert(n: u32) -> i128 {
                return wide(n, repeat()) as i128
            }
            pub view fn inc(amount: u32) -> u32 {
                let next = amount + 1
                return repeat(2, next, add_one)
            }
            view fn add_one(acc: u32, i: u32) -> u32 { return acc + i }
            pub fn bump() -> u32 {
                let v = (read long_key ?? 0) + 1
                write long_key = v
                return v
            }
        }"#,
    )
    .unwrap();
    let parent = r#"contract Parent {
        use "stellar/token"
        const next = 99
        instance amount: u32
        view fn wide(n: u32) -> i128 { return 999i128 }
        module m = "./child"()
        policy m { always: bump }
        export inc, bump, convert, tag from m
        pub view fn parent_next() -> u32 { return next }
    }
    test "hygiene" {
        assert inc(10) == 12
        assert convert(7) == 8i128
        assert tag() == 7
        assert bump() == 1
        assert parent_next() == 99
    }"#;
    let main = root.join("main.soro");
    fs::write(&main, parent).unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    for field in [
        "instance m_step: u32",
        "instance by_id[id: u32]: u32 key ['m_step', id]",
        "instance other: u32 key ['abcdefghijklmnopqrstuvwxyz123456']",
    ] {
        let source = parent.replace("instance amount: u32", field);
        let error = soro::Source::new(&source, &root).compile().unwrap_err();
        assert!(error.contains("aliased or oversized module key"), "{error}");
    }
    let wrapper = root.join("wrapper.soro");
    fs::write(
        &wrapper,
        r#"contract Wrapper {
            module p = "./main"()
            policy p { always: bump }
            export convert, inc from p
        }
        test "nested hygiene" {
            assert convert(7) == 8i128
            assert inc(10) == 12
        }"#,
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&wrapper).unwrap(), 1);
}

#[test]
fn imported_file_diagnostics_preserve_exact_locations() {
    use std::fs;
    let dir = Scratch::new("module");

    // 1. Root-file errors keep the exact "{line}:{col}: {msg}" format.
    let root_err = soro::compile(
        "contract Root {\n    pub view fn bad() -> u32 {\n        return missing\n    }\n}\n",
    )
    .unwrap_err();
    assert_eq!(root_err, "3:16: unknown value `missing`");
    let cycle = soro::compile(
        "contract Root {\n    pub fn start() { first() }\n    fn first() { second() }\n    fn second() { first() }\n}",
    ).unwrap_err();
    assert_eq!(
        cycle,
        "3:5: recursive call cycle involving first -> second -> first"
    );

    // 2. Syntax and lexer errors inside `./imported.soro` report its exact line and column.
    let use_root =
        "contract Root {\n    use \"./imported\"\n    pub view fn ok() -> u32 { return 1 }\n}\n";
    fs::write(
        dir.join("imported.soro"),
        "// line 1\nview fn helper() -> u32 {\n    let x =\n}\n",
    )
    .unwrap();
    let syntax_err = soro::Source::new(use_root, &dir).compile().unwrap_err();
    assert!(
        syntax_err.starts_with("2:5: ./imported.soro:4:1: "),
        "{syntax_err}"
    );

    fs::write(
        dir.join("imported.soro"),
        "// line 1\nview fn helper() -> u32 {\n      @\n}\n",
    )
    .unwrap();
    let lex_err = soro::Source::new(use_root, &dir).compile().unwrap_err();
    assert_eq!(lex_err, "2:5: ./imported.soro:3:7: unexpected character");

    // 3. Type, effect, and contract-wide errors inside `module m = "./child"()`.
    let mod_root = "contract Parent {\n    module m = \"./child\"()\n    export run from m\n}\n";
    for (declaration, message) in [
        (
            "const self = 3",
            "invalid constant name `self`: reserved identifier",
        ),
        ("struct Bad { value: Missing }", "unknown record field type"),
        (
            "union Bad { Case(Missing) }",
            "invalid ABI schema field type",
        ),
        (
            "local struct Scratch { value: u32 }\n    instance saved: Scratch",
            "local record in a wire type or container",
        ),
    ] {
        let child = format!(
            "contract Child {{\n    pub view fn run() -> u32 {{ return 1 }}\n    {declaration}\n}}"
        );
        fs::write(dir.join("child.soro"), &child).unwrap();
        let line = child.lines().count() - 1;
        let expected = format!("{line}:5: {message}");
        assert_eq!(soro::compile(&child).unwrap_err(), expected);
        assert_eq!(
            soro::Source::new(mod_root, &dir).compile().unwrap_err(),
            format!("2:5: ./child.soro:{expected}")
        );
    }
    fs::write(
        dir.join("child.soro"),
        "contract Child {\n    pub view fn run() -> u32 {\n        let x: bool = 42u32\n        return 1\n    }\n}\n",
    )
    .unwrap();
    let type_err = soro::Source::new(mod_root, &dir).compile().unwrap_err();
    assert!(
        type_err.starts_with("2:5: ./child.soro:3:23: "),
        "{type_err}"
    );

    fs::write(
        dir.join("child.soro"),
        "contract Child {\n    instance count: u32\n    pub view fn run() -> u32 {\n        write count = 1\n        return 1\n    }\n}\n",
    )
    .unwrap();
    let effect_err = soro::Source::new(mod_root, &dir).compile().unwrap_err();
    assert_eq!(
        effect_err,
        "2:5: ./child.soro:3:5: effect forbidden in view"
    );

    fs::write(
        dir.join("child.soro"),
        "contract Child {\n    group G { missing }\n    pub view fn run() -> u32 { return 1 }\n}\n",
    )
    .unwrap();
    let group_err = soro::Source::new(mod_root, &dir).compile().unwrap_err();
    assert_eq!(
        group_err,
        "2:5: ./child.soro:2:5: invalid member `missing` in group `G`"
    );

    // 4. Nested imports (`root -> a -> b`) preserve the full import chain and coordinates in `b`.
    fs::write(
        dir.join("a.soro"),
        "contract A {\n    // comment\n    module b = \"./b\"()\n    export value from b\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("b.soro"),
        "contract B {\n    pub view fn value() -> u32 {\n        let ok = 1u32\n        return nope\n    }\n}\n",
    )
    .unwrap();
    let nested_root = "contract Root {\n    module a = \"./a\"()\n    export value from a\n}\n";
    let nested_err = soro::Source::new(nested_root, &dir).compile().unwrap_err();
    assert_eq!(
        nested_err,
        "2:5: ./a.soro:3:5: ./b.soro:4:16: unknown value `nope`"
    );

    // 5. Companion `.test.soro` fixture importing a broken file preserves companion + imported coords.
    let main = dir.join("main.soro");
    fs::write(
        &main,
        "contract Main {\n    pub view fn ok() -> u32 { return 1 }\n}\n",
    )
    .unwrap();
    fs::write(
        main.with_extension("test.soro"),
        "// companion header\n\nfixture broken {\n    use \"./imported\"\n}\ntest \"ok\" { assert ok() == 1 }\n",
    )
    .unwrap();
    let companion_err = soro::run_test_file(&main).unwrap_err();
    assert_eq!(
        companion_err,
        "companion:4:5: ./imported.soro:3:7: unexpected character"
    );

    // 6. Contract with a companion still reports imported-file errors (not "incomplete contract").
    fs::write(&main, use_root).unwrap();
    fs::write(
        main.with_extension("test.soro"),
        "test \"ok\" { assert ok() == 1 }\n",
    )
    .unwrap();
    assert_eq!(
        soro::run_test_file(&main).unwrap_err(),
        "2:5: ./imported.soro:3:7: unexpected character"
    );
}
