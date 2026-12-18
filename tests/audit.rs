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
    let changed = src.replace("to: 100", "to: 150");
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
        pub fn read(n: u32) -> u32 { return optional(x[n]) ?? 0 }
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
fn authority_must_precede_the_site_and_cover_the_hash() {
    let good = include_str!("../examples/soroban-examples/upgrade/old_contract.soro");
    let report = audit(good);
    assert!(report.contains("upgrade new_wasm_hash after stored(owner) for invocation"));
    assert!(!report.contains("review upgrade-authority"));
    for change in ["", "if present(owner) { auth admin }", "auth admin for (1)"] {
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
fn lazy_default_cannot_authorize_a_later_write() {
    let report = audit(
        "contract Lazy {
        instance x: u32
        fn fallback(user: Address) -> u32 { auth user; return 0 }
        pub fn update(user: Address) {
            let v = optional(x) ?? fallback(user)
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
    assert!(audit(&counter.replace("to: 100", "to: 50")).contains("ineffective-ttl"));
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
            auth require optional(owner) else trap
            auth next
            write owner = next
        }
    }";
    let both = audit(src);
    assert!(!both.contains("admin-authority") && !both.contains("admin-acceptance"));
    assert!(audit(&src.replace("auth next", "")).contains("admin-acceptance"));
    assert!(
        audit(&src.replace("auth require optional(owner) else trap", ""))
            .contains("admin-authority")
    );
    let reset = src.replace("set_owner", "initialize");
    assert!(audit(&reset).contains("public-initialization"));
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
