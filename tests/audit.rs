use soro::Source;
use std::path::Path;

#[test]
fn audit_lock_is_optional_and_independent_of_proofs() {
    let dir = std::env::temp_dir().join(format!("soro-audit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = include_str!("../examples/soroban-examples/counter/counter.soro");
    let run = |text: &str, flags: &[&str]| {
        std::fs::write(dir.join("main.soro"), text).unwrap();
        std::process::Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&dir)
            .arg("audit")
            .args(flags)
            .output()
            .unwrap()
    };
    let lock = dir.join("main.audit.lock");
    assert!(run(src, &[]).status.success() && !lock.exists());
    assert!(run(src, &["--lock"]).status.success());
    assert!(!dir.join("main.spec.lock").exists());
    assert!(run(&format!("\n{src}"), &[]).status.success());
    let changed = src.replace("to 100", "to 150");
    let diff = run(&changed, &[]);
    assert!(!diff.status.success());
    assert!(String::from_utf8_lossy(&diff.stderr).contains("target 150"));
    assert!(
        std::fs::read_to_string(&lock)
            .unwrap()
            .contains("target 100")
    );
    assert!(run(&changed, &["--lock"]).status.success());
    assert!(run(&changed, &[]).status.success());
    let lock = |text: &str| {
        Source::new(text, Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    assert_eq!(lock(src), lock(&changed));
    let keyed = "contract Example {
        persistent x[id: u32]: u32 key ['A', id]
        pub fn read(n: u32) -> u32 { return read x[n] ?? 0 }
    }";
    assert!(run(keyed, &["--lock"]).status.success());
    for edit in [
        keyed.replace("'A'", "'B'"),
        keyed
            .replace("id: u32", "id: i32")
            .replace("n: u32", "n: i32"),
    ] {
        let result = run(&edit, &[]);
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("static effects changed"));
    }
    assert!(run(keyed, &[]).status.success());
    std::fs::remove_dir_all(dir).unwrap();
}

fn audit(src: &str) -> String {
    Source::new(src, Path::new(".")).audit().unwrap()
}

#[test]
fn audit_lock_uses_source_syntax_for_storage_types() {
    let src = "contract Batch {
        instance rows: [Address: (Bytes32, Any)]?
        pub fn empty() {}
    }";
    let (_, baseline) = Source::new(src, Path::new("."))
        .audit_with_baseline()
        .unwrap();
    assert!(baseline.contains("instance rows[]: [Address: (Bytes32, Any)]? key"));
}

#[test]
fn audit_locks_include_only_named_layouts_reachable_from_storage() {
    let src = "contract Layouts {
        enum Tag { A, B }
        struct Key { tag: Tag, id: u64 }
        enum Stage: u32 { Init = 1, Done = 2 }
        struct Amount(Stage, i128)
        union Row { Empty, Value(Amount), More([Row]) }
        struct Unused { unused: u64 }
        persistent rows[k: Key]: [Symbol: Row?] key ['Rows', k]
        pub fn noop() {}
    }";
    let lock = |text: &str| {
        Source::new(text, Path::new("."))
            .audit_with_baseline()
            .unwrap()
            .1
    };
    let before = lock(src);
    assert_eq!(before.matches("union Row").count(), 1);
    assert!(before.contains("struct Key { tag: Tag, id: u64 }"));
    assert_eq!(before, lock(&src.replace("unused: u64", "unused: u32")));
    for (old, new) in [
        ("id: u64", "id: u32"),
        ("A, B", "A, C"),
        ("Done = 2", "Done = 4"),
        ("Stage, i128", "Stage, i64"),
        ("Value(Amount)", "Saved(Amount)"),
    ] {
        assert_ne!(before, lock(&src.replace(old, new)), "{old}");
    }
}

#[test]
fn audit_maps_event_values_to_their_wire_keys() {
    let src = "contract Timelock {
        event Changed('changed') { topic id: u32, old_delay: u32, new_delay: u32 }
        pub fn update(id: u32, old: u32, delay: u32) { emit Changed(id, old, delay) }
    }";
    let inspect = |text: &str| {
        Source::new(text, Path::new("."))
            .audit_with_baseline()
            .unwrap()
    };
    let (report, before) = inspect(src);
    for text in [&report, &before] {
        assert!(text.contains("emit ('changed', id, Changed(old_delay: old, new_delay: delay))"));
    }
    let swapped = src.replace(
        "old_delay: u32, new_delay: u32",
        "new_delay: u32, old_delay: u32",
    );
    let (_, after) = inspect(&swapped);
    assert_ne!(before, after);
    assert!(after.contains("Changed(new_delay: old, old_delay: delay)"));
    let long = "old + ".repeat(17) + "old";
    let wide = src.replace("id, old, delay", &format!("id, {long}, {long}"));
    let (_, baseline) = inspect(&wide);
    assert!(baseline.contains("old_delay:") && baseline.contains("new_delay:"));
    let raw = audit(
        "contract Raw {
            struct Amount { value: u32 }
            struct Pair(u32, u32)
            pub fn update(n: u32) {
                emit(topics: ['amount'], data: Amount(value: n))
                emit(topics: ['pair'], data: Pair(n, n))
            }
        }",
    );
    assert!(raw.contains("Amount(value: n)"));
    assert!(raw.contains("Pair(n, n)"));
}

#[test]
fn map_lookups_record_decode_traps_only_when_validating_values() {
    let typed = audit(
        "contract C {
        pub view fn get(m: [u32: u32], id: u32) -> u32 { return m[id] ?? 0 }
    }",
    );
    assert!(typed.contains("may { trap(decode) }"), "{typed}");
    let dynamic = audit(
        "contract C {
        pub view fn get(m: [u32: Any], id: u32) -> Any { return m[id] ?? unit }
    }",
    );
    assert!(!dynamic.contains("trap(decode)"), "{dynamic}");
}

#[test]
fn vector_access_records_element_validation_traps() {
    let get = audit(
        "contract C {
        pub view fn get(v: [u32]) -> u32 { return v[0] }
    }",
    );
    assert!(get.contains("trap(bounds, decode)"), "{get}");
    let dynamic = audit(
        "contract C {
        pub view fn get(v: [Any]) -> Any { return v[0] }
    }",
    );
    assert!(
        dynamic.contains("trap(bounds)") && !dynamic.contains("decode"),
        "{dynamic}"
    );
    let fold = audit(
        "contract C {
        view fn add(acc: u32, item: u32, i: u32) -> u32 { return acc + item }
        pub view fn sum(v: [u32]) -> u32 { return fold(v, 0, add) }
    }",
    );
    assert!(fold.contains("trap(arithmetic, decode)"), "{fold}");
}

#[test]
fn storage_reads_calls_and_casts_record_only_real_decode_traps() {
    let storage = audit(
        "contract C {
            persistent saved: u32 key 's'
            pub view fn load() -> u32 { return read saved ?? 0 }
        }",
    );
    assert!(storage.contains("trap(decode)"), "{storage}");
    let dynamic_storage = audit(
        "contract C {
            persistent saved: Any key 's'
            pub view fn load() -> Any { return read saved ?? unit }
        }",
    );
    assert!(!dynamic_storage.contains("decode"), "{dynamic_storage}");

    let call = audit(
        "contract C {
            interface Other { fn price() -> u32 }
            pub fn remote(target: Address) -> u32 { return call Other(target).price() }
        }",
    );
    assert!(call.contains("trap(decode)"), "{call}");
    let dynamic_call = audit(
        "contract C {
            interface Other { fn value() -> Any }
            pub fn remote(target: Address) -> Any { return call Other(target).value() }
        }",
    );
    assert!(!dynamic_call.contains("decode"), "{dynamic_call}");
    let try_call = audit(
        "contract C {
            interface Other { fn price() -> u32 }
            pub fn remote(target: Address) { _ = try call Other(target).price() }
        }",
    );
    assert!(try_call.contains("trap(decode)"), "{try_call}");
    let try_void = audit(
        "contract C {
            interface Other { fn ping() }
            pub fn remote(target: Address) { _ = try call Other(target).ping() }
        }",
    );
    assert!(!try_void.contains("decode"), "{try_void}");
    let cast = audit(
        "contract C {
            pub view fn id(x: Any) -> Any { return x as Any }
        }",
    );
    assert!(!cast.contains("decode"), "{cast}");
}

#[test]
fn locks_track_exact_record_classification() {
    let sparse = "contract Sparse {
        struct Row { length: u32, tag: u32? }
        persistent saved: Row key 's'
        pub fn keep(r: Row) -> bool { return true }
        pub view fn load() -> u32 {
            let r = read saved ?? Row(length: 0, tag: none)
            return r.length
        }
    }";
    let exact = sparse.replace("return true", "let equal = r == r; return true");
    let inspect = |text: &str| {
        let source = Source::new(text, Path::new("."));
        (
            source.audit_with_baseline().unwrap().1,
            source.guarantees().unwrap().render_lock(),
        )
    };
    let (audit_before, spec_before) = inspect(sparse);
    let (audit_after, spec_after) = inspect(&exact);
    assert!(!audit_before.contains("exact Row"));
    assert!(audit_after.contains("exact Row"));
    assert_ne!(audit_before, audit_after);
    assert_ne!(spec_before, spec_after);
}

#[test]
fn external_call_results_have_distinct_call_site_labels() {
    let src = "contract C {
        event Changed('changed') { old_value: u32, new_value: u32 }
        interface Market { fn price() -> u32 }
        pub fn update(a: Address, b: Address) {
            let first = call Market(a).price()
            let second = call Market(b).price()
            emit Changed(first, second)
        }
    }";
    let inspect = |text: &str| {
        Source::new(text, Path::new("."))
            .audit_with_baseline()
            .unwrap_or_else(|error| panic!("{error}\n---\n{text}"))
    };
    let (report, before) = inspect(src);
    assert!(report.contains("Changed(old_value: external_result#"));
    let swapped = src.replace("Changed(first, second)", "Changed(second, first)");
    let (_, after) = inspect(&swapped);
    assert_ne!(before, after);
    assert!(report.contains("review external-dependency"));
    let repeated_source = src.replace("Market(b)", "Market(a)");
    let (_, repeated) = inspect(&repeated_source);
    let repeated_swapped =
        repeated_source.replace("Changed(first, second)", "Changed(second, first)");
    let (_, repeated_after) = inspect(&repeated_swapped);
    assert_ne!(repeated, repeated_after);
}

#[test]
fn audit_tracks_ttl_literals_through_helpers_and_bindings() {
    let report = audit(
        r#"contract Renewal {
        fn limit(n:u32) -> u32 { return n }
        pub fn renew() {
            let target = limit(50u32)
            extend instance to target threshold 51
        }
    }"#,
    );
    assert!(report.contains("renew instance threshold 51 target 50"));
    assert!(report.contains("ineffective-ttl"));
    assert!(!report.contains("dynamic-ttl"));
}

#[test]
fn environment_reads_are_distinct_from_storage_through_helpers() {
    let src = "contract Reads {
        instance sequence: u32
        instance timestamp: u64
        instance network: Bytes32
        instance delegates: u32
        view fn bounds() -> u32 { return max_live_until_ledger - ledger_sequence }
        pub view fn inspect() {
            _ = read sequence ?? ledger_sequence
            _ = read timestamp ?? ledger_timestamp
            _ = read network ?? network_id
            _ = read delegates ?? delegated_signers().length
            _ = bounds()
        }
    }";
    let source = Source::new(src, Path::new("."));
    assert_eq!(
        source.analyze().unwrap(),
        "bounds: env:ledger_sequence, env:max_live_until_ledger, trap:arithmetic\n\
         inspect: env:delegated_signers, env:ledger_sequence, env:ledger_timestamp, env:max_live_until_ledger, env:network_id, read:delegates, read:network, read:sequence, read:timestamp, trap:arithmetic, trap:decode\n"
    );
    let (report, baseline) = source.audit_with_baseline().unwrap();
    for text in [report, baseline] {
        assert!(text.contains("may { env(delegated_signers, ledger_sequence, ledger_timestamp, max_live_until_ledger, network_id), read(delegates, network, sequence, timestamp), trap(arithmetic, decode) }"), "{text}");
        assert_eq!(text.matches("read ").count(), 4, "{text}");
    }
}

#[test]
fn current_contract_address_is_a_transitive_environment_read() {
    let src = "contract Identity {
        view fn address_of_contract() -> Address { return self }
        pub view fn current() -> Address { return address_of_contract() }
    }";
    let source = Source::new(src, Path::new("."));
    assert_eq!(
        source.analyze().unwrap(),
        "address_of_contract: env:self\ncurrent: env:self\n"
    );
    let (report, baseline) = source.audit_with_baseline().unwrap();
    for text in [report, baseline] {
        assert!(text.contains("may { env(self) }"), "{text}");
    }
}

#[test]
fn deployment_uses_the_current_contract_as_deployer_through_helpers() {
    let src = "contract Factory {
        view fn predict(salt: Bytes32) -> Address { return deployed_address(salt) }
        pub view fn preview(salt: Bytes32) -> Address { return predict(salt) }
        pub view fn other(id: Address, salt: Bytes32) -> Address { return contract_id(id, salt) }
        fn create(hash: Bytes32, salt: Bytes32, args: [Any]) -> Address {
            return host::deploy(hash, salt, args)
        }
        pub fn deploy(hash: Bytes32, salt: Bytes32, args: [Any]) -> Address {
            return create(hash, salt, args)
        }
    }";
    let source = Source::new(src, Path::new("."));
    assert_eq!(
        source.analyze().unwrap(),
        "create: deploy, env:self\ndeploy: deploy, env:self\nother: \npredict: env:self\npreview: env:self\n"
    );
    let (report, baseline) = source.audit_with_baseline().unwrap();
    assert!(report.contains("review deployment:"));
    for text in [report, baseline] {
        assert!(text.contains("may { env(self) }"), "{text}");
        assert!(text.contains("may { deploy, env(self) }"), "{text}");
        assert!(
            text.contains("deploy (hash, salt, args) after unknown"),
            "{text}"
        );
        assert_eq!(text.matches("env(self)").count(), 2, "{text}");
    }
}

#[test]
fn dynamic_and_interface_calls_have_separate_effects() {
    let src = "contract Calls {
        interface Other { fn dynamic() }
        pub fn run(target: Address) {
            call Other(target).dynamic()
            _ = try call Other(target).dynamic()
            _ = interop::invoke(target, 'dynamic', interop::values())
        }
    }";
    assert_eq!(
        soro::analyze(src).unwrap(),
        "run: call:Other.dynamic, invoke, trap:decode, try:Other.dynamic\n"
    );
    let report = audit(src);
    assert!(
        report.contains("may { call(Other.dynamic), invoke, trap(decode), try(Other.dynamic) }")
    );
    assert_eq!(report.matches("call Other.dynamic target").count(), 2);
    assert!(report.contains("call interop::invoke target"));
    for call in [
        "call Other(target).dynamic()",
        "_ = try call Other(target).dynamic()",
        "_ = interop::invoke(target, 'dynamic', interop::values())",
    ] {
        let view = format!(
            "contract C {{ interface Other {{ fn dynamic() }} pub view fn run(target: Address) {{ {call} }} }}"
        );
        assert!(
            soro::analyze(&view)
                .unwrap_err()
                .contains("effect forbidden in view")
        );
    }
}

#[test]
fn authority_must_precede_the_site_and_cover_the_hash() {
    let good = include_str!("../examples/soroban-examples/upgrade/old_contract.soro");
    let report = audit(good);
    assert!(report.contains("upgrade new_wasm_hash after stored(owner) for invocation"));
    assert!(!report.contains("review upgrade-authority"));
    for change in ["", "if exists owner { auth admin }", "auth admin for (1)"] {
        let report = audit(&good.replace("auth admin", change));
        assert!(report.contains("review upgrade-authority"), "{report}");
    }
    let late = good
        .replace("auth admin", "")
        .replace("upgrade new_wasm_hash", "upgrade new_wasm_hash; auth admin");
    assert!(audit(&late).contains("upgrade new_wasm_hash after unknown"));
    let alternate = good.replace("auth admin", "auth admin for (new_wasm_hash)");
    assert!(audit(&alternate).contains("stored(owner) for (new_wasm_hash)"));
}

#[test]
fn trace_scope_and_external_arguments_through_helpers() {
    let swap = audit(include_str!("../examples/swap/swap.soro"));
    assert_eq!(swap.matches("call Token.transfer target").count(), 6);
    assert!(swap.contains("auth a for (token_a, token_b, amount_a, min_b_for_a)"));
    assert!(
        swap.contains("target token_b (parameter) args (b, self(), amount_b) failure propagate")
    );
    let src = "contract C {
        interface Other { fn ping() }
        pub fn act(target: Address) { _ = try call Other(target).ping() }
    }";
    let r = audit(src);
    assert!(r.contains("failure recover") && r.contains("ignored-outcome"));
}

#[test]
fn membership_tracks_authorization_in_source_order() {
    let src = "contract Membership {
        instance x: u32
        persistent seen[hit: bool]: u32 key ['seen', hit]
        fn item(user: Address) -> u32 { auth user; return 1 }
        fn items(values: [u32]) -> [u32] { write x = 2; return values }
        pub fn run(user: Address, values: [u32]) {
            write seen[item(user) in items(values)] = 3
        }
    }";
    let report = audit(src);
    assert!(
        report.contains("write x after user for invocation"),
        "{report}"
    );
    assert!(report.contains("write seen[(1 in values)]"), "{report}");
    let explicit = audit(&src.replace(
        "item(user) in items(values)",
        "(let all = items(values); item(user) in all)",
    ));
    assert!(explicit.contains("write x after unknown"), "{explicit}");
}

#[test]
fn expression_authority_follows_unconditional_operands() {
    for (expression, always) in [
        ("!allowed(user)", true),
        ("allowed(user) && flag", true),
        ("allowed(user) || flag", true),
        ("if allowed(user) { flag } else { false }", true),
        (
            "match some(allowed(user)) { Some(b) => b, None => false }",
            true,
        ),
        ("flag && allowed(user)", false),
        ("flag || allowed(user)", false),
        ("if flag { allowed(user) } else { false }", false),
        (
            "match some(flag) { Some(b) => allowed(user), None => false }",
            false,
        ),
    ] {
        let report = audit(&format!(
            "contract Conditional {{
            instance x: bool
            fn allowed(user: Address) -> bool {{ auth user; return true }}
            pub fn update(user: Address, flag: bool) {{
                write x = {expression}
            }}
        }}"
        ));
        assert!(
            report.contains("auth user for invocation"),
            "{expression}: {report}"
        );
        assert_eq!(
            report.contains("write x after user for invocation"),
            always,
            "{expression}: {report}"
        );
        assert_eq!(
            report.contains("public-mutation"),
            !always,
            "{expression}: {report}"
        );
    }
}

#[test]
fn helper_authority_stops_at_the_first_possible_return() {
    for (body, authorized) in [
        ("auth user; if flag { _ = 1 }; return true", true),
        ("if flag { _ = 1 }; auth user; return true", true),
        ("auth user; if flag { return false }; return true", true),
        ("if flag { auth user }; return true", false),
        ("if flag { return false }; auth user; return true", false),
        (
            "if flag { if flag { return false } }; auth user; return true",
            false,
        ),
    ] {
        let report = audit(&format!(
            "contract C {{
                instance x: bool
                fn allowed(user: Address, flag: bool) -> bool {{ {body} }}
                pub fn update(user: Address, flag: bool) {{ write x = allowed(user, flag) }}
            }}"
        ));
        assert_eq!(
            report.contains("write x after user for invocation"),
            authorized,
            "{body}: {report}"
        );
        assert_eq!(
            report.contains("public-mutation"),
            !authorized,
            "{body}: {report}"
        );
    }
}

#[test]
fn audit_preserves_hex_and_cast_labels() {
    let source = r#"contract Labels {
        pub fn update(data: Bytes, raw: Any) {
            emit(topics: [hex("aB00"), data as Bytes2], data: raw as u32)
        }
    }"#;
    let report = audit(source);
    assert!(
        report.contains(r#"hex("ab00"), fixed(data), decode(raw)"#),
        "{report}"
    );
    let long = audit(&source.replace("aB00", &"ab".repeat(90)));
    assert!(long.contains("hex(?), fixed(data), decode(raw)"), "{long}");
}

#[test]
fn lazy_default_cannot_authorize_a_later_write() {
    let report = audit(
        "contract Lazy {
        instance x: u32
        fn fallback(user: Address) -> u32 { auth user; return 0 }
        pub fn update(user: Address) {
            let v = read x ?? fallback(user)
            write x = v
        }
    }",
    );
    assert!(report.contains("auth user for invocation"), "{report}");
    assert!(report.contains("public-mutation"), "{report}");
    assert!(!report.contains("write x after user"), "{report}");
}

#[test]
fn public_writes_are_reviewable_not_forbidden() {
    let tally = include_str!("../examples/tallies/tallies.soro");
    let report = audit(tally);
    assert!(report.contains("write totals[user] after user for invocation"));
    assert!(!report.contains("mapping-authority"));
    let unguarded = audit(&tally.replace("auth user", ""));
    assert!(unguarded.contains("mapping-authority") && unguarded.contains("public-mutation"));
    let counter = include_str!("../examples/soroban-examples/counter/counter.soro");
    assert!(!audit(counter).contains("mapping-authority"));
    assert!(audit(&counter.replace("to 100", "to 50")).contains("ineffective-ttl"));
    assert!(!audit(counter).contains("ineffective-ttl"));
}

#[test]
fn bound_callback_writes_even_when_loop_might_be_empty() {
    let src = "contract Loop {
        instance value: u32
        fn step(acc: u32, i: u32) -> u32 { write value = i; return acc }
        pub fn run(limit: u32) -> u32 { return repeat(limit, 0, step) }
    }";
    let report = audit(src);
    assert!(
        report.contains("local writes <= 1 * limit") && report.contains("resource-growth"),
        "{report}"
    );
}

#[test]
fn distinguish_handover_from_self_appointment() {
    let src = "contract Handover {
        instance owner: Address
        init(who: Address) { write owner = who }
        pub fn set_owner(next: Address) {
            auth read owner else trap
            auth next
            write owner = next
        }
    }";
    let both = audit(src);
    assert!(!both.contains("admin-authority") && !both.contains("admin-acceptance"));
    assert!(audit(&src.replace("auth next", "")).contains("admin-acceptance"));
    assert!(audit(&src.replace("auth read owner else trap", "")).contains("admin-authority"));
    let reset = src.replace("set_owner", "initialize");
    assert!(audit(&reset).contains("public-initialization"));
}

#[test]
fn sibling_branches_share_only_the_incoming_authorization() {
    let source = "contract C {
        instance owner: Address
        fn change(next: Address) -> bool {
            auth next
            write owner = next
            return true
        }
        pub fn set(a: Address, b: Address, flag: bool) {
            auth read owner else trap
            CHOICE
        }
    }";
    for choice in [
        "if flag { auth a; write owner = a } else { auth b; write owner = b }",
        "_ = if flag { change(a) } else { change(b) }",
        "_ = match some(flag) { Some(v) => change(a), None => change(b) }",
    ] {
        let report = audit(&source.replace("CHOICE", choice));
        assert!(!report.contains("admin-authority"), "{choice}: {report}");
        let after = audit(&source.replace("CHOICE", &format!("{choice}; _ = change(a)")));
        assert!(after.contains("admin-authority"), "{choice}: {after}");
    }
    for choice in [
        "if flag { _ = change(a) } else { _ = false }",
        "if flag { _ = false } else { _ = change(a) }",
    ] {
        let report = audit(&source.replace("CHOICE", &format!("{choice}; _ = change(b)")));
        assert!(report.contains("admin-authority"), "{choice}: {report}");
    }
    let early = "contract C {
        instance owner: Address
        fn swap(a: Address, b: Address, flag: bool) -> bool {
            auth read owner else trap
            if flag { auth a; write owner = a; return true }
            auth b; write owner = b
            return false
        }
        pub fn set(a: Address, b: Address, flag: bool) { _ = swap(a,b,flag) }
    }";
    let report = audit(early);
    assert!(!report.contains("admin-authority"), "{report}");
    let nested = early.replace(
        "write owner = a; return true",
        "write owner = a; if a == b { return true } else { return false }",
    );
    let report = audit(&nested);
    assert!(!report.contains("admin-authority"), "{report}");
    let caller = early.replace("auth b; write owner = b", "").replace(
        "_ = swap(a,b,flag)",
        "_ = swap(a,b,flag); auth b; write owner = b",
    );
    let report = audit(&caller);
    assert!(report.contains("admin-authority"), "{report}");
}

#[test]
fn handover_distinguishes_snapshots_from_reads_after_possible_writes() {
    let source = "contract C {
        instance pending: Address
        instance admin: Address
        fn change(next: Address) -> bool { write pending = next; return true }
        fn step(next: Address, i: u32) -> Address { write pending = next; return next }
        pub fn set(next: Address, flag: bool) {
            auth read admin else trap
            let saved = read pending else trap
            auth saved
            CHANGE
            write admin = read pending else trap
        }
    }";
    for change in [
        "write pending = next",
        "delete pending; write pending = next",
        "if flag { delete pending }",
        "if flag { write pending = next }",
        "_ = change(next)",
        "_ = flag && change(next)",
        "_ = repeat(2, next, step)",
    ] {
        let changed = source.replace("CHANGE", change);
        let report = audit(&changed);
        assert!(report.contains("admin-acceptance"), "{change}: {report}");
        assert!(!report.contains("admin-authority"), "{change}: {report}");
        let saved = audit(&changed.replace(
            "write admin = read pending else trap",
            "write admin = saved",
        ));
        assert!(!saved.contains("admin-acceptance"), "{change}: {saved}");
    }
    let fresh = audit(&source.replace(
        "CHANGE",
        "write pending = next; auth read pending else trap",
    ));
    assert!(!fresh.contains("admin-acceptance"), "{fresh}");
}

#[test]
fn handover_invalidates_outgoing_authority_across_aliasing_indices() {
    let source = "contract C {
        persistent owner[id: Address]: Address key id
        pub fn set(a: Address, b: Address, next: Address) {
            auth read owner[a] else trap
            auth read owner[b] else trap
            auth next
            write owner[a] = next
            write owner[b] = next
        }
    }";
    let report = audit(source);
    assert!(report.contains("admin-authority: owner[b]"), "{report}");
    assert!(!report.contains("admin-authority: owner[a]"), "{report}");
    let fresh = audit(&source.replace(
        "write owner[b]",
        "auth read owner[b] else trap; write owner[b]",
    ));
    assert!(!fresh.contains("admin-authority"), "{fresh}");
}

#[test]
fn handover_in_a_callback_accounts_for_prior_iterations() {
    let source = "contract C {
        instance owner: Address
        fn step(next: Address, i: u32) -> Address {
            write owner = next
            return next
        }
        pub fn set(next: Address) {
            auth read owner else trap
            _ = repeat(2, next, step)
        }
    }";
    let report = audit(source);
    assert!(report.contains("admin-authority: owner"), "{report}");
    let fresh = audit(&source.replace("write owner", "auth read owner else trap; write owner"));
    assert!(!fresh.contains("admin-authority"), "{fresh}");
}

#[test]
fn handover_matches_payload_positions_across_renames() {
    let src = "contract Handover {
        union Pair { Both(Address, Address) }
        instance owner: Address
        pub fn set_owner(p: Pair) {
            auth read owner else trap
            auth match p { Both(a, b) => a }
            let next = p
            write owner = match next { Both(b, a) => a }
        }
    }";
    let swapped = audit(src);
    assert!(swapped.contains("admin-acceptance"), "{swapped}");
    let renamed = audit(&src.replace("Both(b, a) => a", "Both(x, y) => x"));
    assert!(!renamed.contains("admin-acceptance"), "{renamed}");
}

#[test]
fn nested_matches_distinguish_outer_payloads_from_inner_bindings() {
    let src = "contract Handover {
        union Pair { Both(Address, Address) }
        instance owner: Address
        view fn choose(pair: Pair, outer: Address) -> Address {
            return match pair { Both(a, b) => outer }
        }
        pub fn set_owner(p: Pair, q: Pair) {
            auth read owner else trap
            auth match p { Both(a, b) => choose(q, a) }
            write owner = match p { Both(a, b) => match q { Both(c, d) => a } }
        }
    }";
    let outer = audit(src);
    assert!(!outer.contains("admin-acceptance"), "{outer}");
    // The helper's `a` and the caller's `a` are both first fields.
    let inner = audit(&src.replace("=> outer", "=> a"));
    assert!(inner.contains("admin-acceptance"), "{inner}");
}

#[test]
fn question_mark_in_a_literal_is_not_a_truncated_principal() {
    let report = audit(
        r#"contract Handover {
        persistent owner[id: Address]: Address key id
        pub fn set_owner(s: String, a: Address, b: Address) {
            let selected = if s == "?" { a } else { b }
            auth read owner[selected] else trap
            auth selected
            write owner[selected] = selected
        }
    }"#,
    );
    assert!(!report.contains("admin-authority"), "{report}");
    assert!(!report.contains("admin-acceptance"), "{report}");
}

#[test]
fn truncated_match_bodies_cannot_establish_acceptance() {
    let nested = |field: &str| {
        let mut body = format!("match p {{ Both(a, b) => {field} }}");
        for _ in 0..12 {
            body = format!("match p {{ Both(..) => {body} }}");
        }
        body
    };
    let report = audit(&format!(
        "contract Handover {{
            union Pair {{ Both(Address, Address) }}
            instance owner: Address
            pub fn set_owner(p: Pair) {{
                auth read owner else trap
                auth {}
                write owner = {}
            }}
        }}",
        nested("a"),
        nested("b")
    ));
    assert!(report.contains("admin-acceptance"), "{report}");
    let keyed = audit(&format!(
        "contract Handover {{
            union Pair {{ Both(Address, Address) }}
            persistent owner[key_id: Address]: Address key key_id
            pub fn set_owner(p: Pair, next: Address) {{
                auth read owner[{}] else trap
                auth next
                write owner[{}] = next
            }}
        }}",
        nested("a"),
        nested("b")
    ));
    assert!(keyed.contains("admin-authority"), "{keyed}");
}

#[test]
fn inspect_precision_across_let_bindings() {
    let src = "contract Math {
        pub fn quote(value: u32, rate: u32) -> u32 {
            let units = value / 100
            return units * rate
        }
    }";
    assert!(audit(src).contains("review rounding:"));
    let late = src
        .replace("value / 100", "value * rate")
        .replace("units * rate", "units / 100");
    assert!(!audit(&late).contains("review rounding:"));
    assert!(audit(&late).contains("review division:"));
}
