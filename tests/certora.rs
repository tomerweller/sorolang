use soro::{
    Source,
    certora::{Bundle, ProofStatus, ProveOptions, RuleKind, prove_bundle, prove_harness},
};
use std::path::Path;
use std::process::Command;
#[path = "certora/arithmetic.rs"]
mod arithmetic;
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction as I, Module, TypeSection, ValType,
};

fn bundle_for(path: &str, protocol: u32) -> Bundle {
    let p = Path::new(path);
    let src = std::fs::read_to_string(p).unwrap();
    Source::new(&src, p.parent().unwrap())
        .emit_certora(protocol)
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

#[test]
fn unsupported_indices_do_not_discard_independent_postconditions() {
    for (index, reason) in [
        ("x + 1", "computed storage index"),
        ("4294967296", "storage index literal"),
    ] {
        let src = format!(
            r#"contract Key {{
            persistent n[id: u32]: u32 key ['N', id]
            pub fn id(x: u32) -> u32 {{ return x }}
            spec {{ id(x) {{
                ensures result == x
                ensures optional(n[{index}]) ?? 0 == 0
            }} }}
        }}"#
        );
        let b = soro::emit_certora(&src).unwrap();
        assert!(
            b.skipped()
                .iter()
                .any(|s| s.required && s.reason.contains(reason))
        );
        assert!(b.rules().iter().any(|r| r.name == "__certora_method_id"));
        assert!(
            prove_bundle(&b, &ProveOptions::default())
                .unwrap_err()
                .contains(reason)
        );
    }
}

#[test]
#[ignore = "requires Certora Prover"]
fn literal_indices_detect_mutations_at_the_declared_tag() {
    let src = r#"contract Key {
        persistent n[id: u32]: u32 key ['N', id]
        pub fn put() { write n[0] = 1 }
        spec { put() { ensures optional(n[0]) ?? 0 == old(optional(n[0]) ?? 0) } }
    }"#;
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    prove(&src.replace("write n[0]", "write n[1]")).unwrap();
    let err = prove(src).unwrap_err();
    assert!(
        err.contains("__certora_method_put (put) failed: expected SUCCESS, got FAIL"),
        "{err}"
    );
}

#[test]
fn audit_unsupported_paths_and_storage_identity() {
    let blind = soro::emit_certora(
        r#"contract Blind {
        pub fn f(x: bool) -> bool { if x { return true }; return false }
        pub fn g() -> bool { if true { return true }; return false }
        spec { f(x) { ensures result == x } }
    }"#,
    )
    .unwrap();
    assert!(
        blind
            .skipped()
            .iter()
            .any(|c| c.id.method == "g" && c.id.statement() == "method coverage")
    );
    let key = r#"contract Key {
    persistent n[id: u32]: u32 key ['N', id]
    pub fn put(x: i32) {
        if x == 0i32 { write n[0] = 1 }
    }
    spec { put(x) { ensures optional(n[x]) ?? 0 == old(optional(n[x]) ?? 0) } }
}"#;
    assert!(
        soro::emit_certora(key)
            .unwrap_err()
            .contains("requires u32, found i32")
    );
    let vector = r#"contract Vector {
    pub fn hit(x: bool) -> bool {
        if x {
            return contains([1u32,2u32],2u32)
        }
        return false
    }
    spec { hit(x) { ensures !result } }
}"#;
    assert!(
        soro::emit_certora(vector)
            .unwrap_err()
            .contains("vec_first_index_of")
    );
    let late = r#"contract Late {
    instance owner: Address key ['Admin']
    init(admin: Address) { write owner = admin }
    pub fn upgrade(new_wasm_hash: Bytes32) {
        let admin = require optional(owner) else trap
        upgrade new_wasm_hash
        auth admin
    }
}"#;
    let bundle = soro::emit_certora(late).unwrap();
    assert!(
        bundle
            .skipped()
            .iter()
            .any(|c| c.id.statement().contains("before upgrade"))
    );
    assert!(
        bundle
            .rules()
            .iter()
            .flat_map(|r| &r.claims)
            .any(|c| c.statement() == "ensures authorized(old(owner))")
    );
    let lock = |text: &str| {
        Source::new(text, Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    assert_ne!(lock(late), lock(&late.replace("'Admin'", "'Other'")));
    assert_ne!(lock(late), lock(&late.replace("instance", "persistent")));
}

#[test]
#[ignore = "requires Certora Prover"]
fn audit_domain_counterexamples() {
    let opts = ProveOptions::default();
    for (src, rule) in [
        (
            r#"contract Step {
    instance n: i128 key 'N'
    pub fn step() {
        if optional(n) ?? 0i128 > 281474976710656i128 {
            write n = -1i128
        } else {
            write n = 281474976710657i128
        }
    }
    spec { invariant optional(n) ?? 0 >= 0 }
}"#,
            "__certora_inv_0_step",
        ),
        (
            r#"contract Wide {
    pub fn id(x: u64) -> u64 { return x }
    spec { id(x) { ensures result < 72057594037927936 } }
}"#,
            "__certora_method_id",
        ),
        (
            r#"contract Mux {
    pub fn tagged(to: MuxedAddress) -> bool { return is_some(muxed_id(to)) }
    spec { tagged(to) { ensures !result } }
}"#,
            "__certora_method_tagged",
        ),
    ] {
        let err = prove_bundle(&soro::emit_certora(src).unwrap(), &opts).unwrap_err();
        assert!(
            err.contains(rule) && err.contains("expected SUCCESS, got FAIL"),
            "{err}"
        );
    }
    for src in [
        r#"contract Neg {
    pub fn same(x: i32) -> i32 { return x }
    spec { same(x) { ensures result + (-x) == 0 } }
}"#,
        r#"contract Full { pub fn id(x: u64) -> u64 { return x } spec { id(x) { ensures result == x
 ensures x >= 0 } } }"#,
    ] {
        prove_bundle(&soro::emit_certora(src).unwrap(), &opts).unwrap();
    }
}

#[test]
fn emits_validated_certora_bundles_for_locked_contracts() {
    let cases = [
        (
            "examples/soroban-examples/counter/counter.soro",
            30,
            0,
            1,
            1,
        ),
        ("examples/tallies/tallies.soro", 30, 0, 2, 2),
        ("examples/swap/swap.soro", 30, 0, 1, 0),
        (
            "examples/soroban-examples/upgrade/old_contract.soro",
            30,
            0,
            3,
            0,
        ),
        (
            "examples/soroban-examples/mint_lock/mint_lock.soro",
            30,
            0,
            3,
            0,
        ),
        (
            "examples/openzeppelin/fungible_pausable/fungible_pausable.soro",
            28,
            9,
            8,
            10,
        ),
    ];
    for (path, proto, min_policies, min_methods, min_invs) in cases {
        let b = bundle_for(path, proto);
        let policies = b
            .rules()
            .iter()
            .filter(|r| r.kind == RuleKind::Policy)
            .count();
        let methods = b
            .rules()
            .iter()
            .filter(|r| r.kind == RuleKind::Method)
            .count();
        let invs = b
            .rules()
            .iter()
            .filter(|r| r.kind == RuleKind::Invariant)
            .count();
        assert!(
            policies >= min_policies,
            "{path}: expected >= {min_policies} policy rules, got {policies}"
        );
        assert!(
            methods >= min_methods,
            "{path}: expected >= {min_methods} method rules, got {methods}"
        );
        assert!(
            invs >= min_invs,
            "{path}: expected >= {min_invs} invariant rules, got {invs}"
        );
        if min_invs > 0 {
            assert!(
                b.rules().iter().any(|r| r.name == "__certora_inv_0_init"),
                "{path}: missing base/init rule __certora_inv_0_init"
            );
            assert!(
                b.rules()
                    .iter()
                    .any(|r| r.name == "__certora_inv_0_sat" && r.expect_violation),
                "{path}: missing non-vacuity witness __certora_inv_0_sat"
            );
        }
        if min_policies > 0 {
            assert!(
                b.rules()
                    .iter()
                    .any(|r| r.name.starts_with("__certora_policy_sat_") && r.expect_violation),
                "{path}: missing policy precondition satisfiability witness"
            );
        }
    }
}

#[test]
fn invariant_uncovered_entry_is_reported_and_required_fails_closed() {
    let src = r#"
    contract MixedEntries {
        instance count: u32 key 'C'
        pub fn inc(n: u32) -> u32 {
            let next = (optional(count) ?? 0) + n
            write count = next
            return next
        }
        pub fn batch(items: [u32]) -> u32 {
            return len(items)
        }
        spec {
            invariant optional(count) ?? 0 >= 0
        }
    }"#;
    let bundle = Source::new(src, Path::new(".")).emit_certora(30).unwrap();
    assert!(
        bundle.skipped().iter().any(|s| s.id.method == "batch"
            && s.id.statement().contains("invariant")
            && s.required),
        "expected skipped required entry for batch: {:?}",
        bundle.skipped()
    );
    assert!(
        bundle
            .skipped()
            .iter()
            .any(|s| s.id.method == "*" && s.reason.contains("partial invariant") && s.required),
        "expected partial invariant summary: {:?}",
        bundle.skipped()
    );
    // Even with a dummy JAR path that exists (Cargo.toml), prove_bundle must fail
    // closed before invoking Java because a required explicit invariant is uncovered.
    let err = prove_bundle(
        &bundle,
        &ProveOptions {
            jar: Some(Path::new("Cargo.toml").to_path_buf()),
            timeout_secs: 5,
        },
    )
    .unwrap_err();
    assert!(
        err.contains("required specification claims are not supported"),
        "{err}"
    );
}

#[test]
fn all_skipped_bundle_fails_closed_and_quick_preserves_host_report() {
    let zero_bundle = soro::emit_certora("contract Empty { pub fn noop() {} }").unwrap();
    assert!(zero_bundle.rules().is_empty());
    let err = prove_bundle(
        &zero_bundle,
        &ProveOptions {
            jar: Some(Path::new("Cargo.toml").to_path_buf()),
            timeout_secs: 5,
        },
    )
    .unwrap_err();
    assert!(err.contains("zero Certora safety rules"), "{err}");

    // Arena contract (local record + indexed storage) fails closed on rule memory
    // isolation without breaking `--quick` or losing host results in full `verify`.
    let arena_src = r#"
    contract ArenaCheck {
        local struct Pair { a: u32, b: u32 }
        persistent vals[account: Address]: u32 key ['V', account]
        pub fn touch(who: Address, n: u32) -> u32 {
            let p = Pair(a: n, b: n)
            write vals[who] = p.a
            return p.b
        }
        spec {
            touch(who, n) {
                ensures optional(vals[who]) ?? 0 == n
            }
        }
    }"#;
    let emit_err = Source::new(arena_src, Path::new("."))
        .emit_certora(30)
        .unwrap_err();
    assert!(
        emit_err.contains("cannot isolate Certora rule memory"),
        "{emit_err}"
    );
    let root = std::env::temp_dir().join(format!("soro-arena-quick-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("main.soro"), arena_src).unwrap();
    let quick = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .args(["verify", "--quick"])
        .output()
        .unwrap();
    assert!(quick.status.success(), "{quick:?}");
    let q_report: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("target/verification/ArenaCheck/report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(q_report["host"], "completed");
    assert_eq!(q_report["proof"], "not run");

    let full = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .args(["verify", "--cases", "2"])
        .output()
        .unwrap();
    assert!(!full.status.success(), "{full:?}");
    let f_report: serde_json::Value = serde_json::from_slice(
        &std::fs::read(root.join("target/verification/ArenaCheck/report.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(f_report["host"], "completed");
    assert_eq!(f_report["proof"], "incomplete");
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn repeated_predicates_have_one_obligation_and_keep_explicit_origin() {
    let src = r#"contract Identity {
        pub fn id(x: u32) -> u32 { return x }
        spec {
            invariant true
            invariant true
            id(x) {
                ensures result == x
                ensures result == x
                ensures result >= 0
            }
        }
    }"#;
    let source = Source::new(src, Path::new("."));
    let rows = source.guarantees().unwrap().report_claims();
    for (method, statement) in [
        ("*", "invariant true"),
        ("id", "ensures result == x"),
        ("id", "ensures result >= 0"),
    ] {
        let origins = rows
            .iter()
            .filter(|row| row.id.method == method && row.id.statement() == statement)
            .map(|row| row.origin)
            .collect::<Vec<_>>();
        assert_eq!(origins, ["explicit"], "{statement}");
    }
    let bundle = source.emit_certora(30).unwrap();
    let method = bundle
        .rules()
        .iter()
        .find(|r| r.name == "__certora_method_id")
        .unwrap();
    assert_eq!(
        method
            .claims
            .iter()
            .map(|id| id.statement())
            .collect::<Vec<_>>(),
        ["ensures result == x", "ensures result >= 0"]
    );
}

#[test]
fn guarantees_lock_captures_explicit_and_inferred_claims() {
    let src = r#"
    contract Vault {
        instance total: u32 key 'Total'
        pub fn add(n: u32) -> u32 {
            let next = (optional(total) ?? 0) + n
            write total = next
            return next
        }
        spec {
            invariant optional(total) ?? 0 >= 0
            add(n) {
                ensures result == old(optional(total) ?? 0) + n
            }
        }
    }"#;
    let source = Source::new(src, Path::new("."));
    let g = source.guarantees().unwrap();
    let lock = g.render_lock();
    assert!(lock.contains("invariant read_or(total, 0) >= 0 // explicit"));
    assert!(lock.contains("ensures result == (old(read_or(total, 0)) + n) // explicit"));
    assert!(lock.contains("// obligations: sha256:"));
    let bundle = source.emit_certora(30).unwrap();
    assert!(
        bundle
            .rules()
            .iter()
            .any(|r| r.name == "__certora_method_add")
    );
    assert!(
        bundle
            .rules()
            .iter()
            .any(|r| r.name == "__certora_inv_0_add")
    );
}

/// Sources for a named-error policy contract and its wrong-error mutant.
fn named_policy_sources(tag: &str) -> (std::path::PathBuf, String, String) {
    let root = std::env::temp_dir().join(format!("soro-policy-id-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("inner.soro"),
        "contract Inner { instance active: bool pub fn enable() { write active = true } }",
    )
    .unwrap();
    let good = r#"
    contract Guarded {
        module inner = "./inner"()
        errors { Disabled = 2, Other = 3 }
        instance stop: bool key 'STOP'
        view fn blocked() -> bool { return optional(stop) ?? false }
        policy inner { when !blocked() else Disabled: enable }
        pub fn via() { inner.enable() }
    }"#
    .to_owned();
    let wrong = good.replace("else Disabled: enable", "else Other: enable");
    assert_ne!(good, wrong);
    (root, good, wrong)
}

const NAMED_POLICY: &str = "policy inner.enable when !blocked() else Disabled";
const NAMED_POLICY_NON_RETURN: &str =
    "policy inner.enable when !blocked() (no return on guard failure)";

/// Named-error identity is a separate, never-proven claim: the bundle lists it
/// as unmodeled and the lock cannot present the policy as fully proven.
#[test]
fn named_policy_error_identity_is_reported_separately_from_non_return() {
    let (root, good, wrong) = named_policy_sources("fast");
    let source = Source::new(&good, &root);
    let bundle = source.emit_certora(30).unwrap();
    let skipped: Vec<_> = bundle
        .skipped()
        .iter()
        .filter(|s| s.id.statement() == NAMED_POLICY)
        .collect();
    assert_eq!(skipped.len(), 1, "{:?}", bundle.skipped());
    assert!(!skipped[0].required && skipped[0].reason.contains("untyped trap"));
    assert!(soro::certora::assumptions(&bundle).contains(NAMED_POLICY));

    // Credit exactly what a passing policy rule proves.
    let g = source.guarantees().unwrap();
    let non_return = g.policies[0].id().non_return().unwrap();
    assert_eq!(non_return.statement(), NAMED_POLICY_NON_RETURN);
    let checked = [non_return].into_iter().collect();
    let lock = g.render_lock_with_coverage(
        soro::certora::lock_metadata(30),
        &checked,
        &Default::default(),
    );
    assert!(
        lock.contains(&format!(
            "{NAMED_POLICY} // non-return proven; error identity unmodeled"
        )),
        "{lock}"
    );
    assert!(
        lock.starts_with("// Partial Certora verification"),
        "{lock}"
    );

    assert_ne!(
        lock,
        g.render_lock_with_coverage(
            soro::certora::lock_metadata(28),
            &checked,
            &Default::default()
        )
    );
    for changed in [
        good.replace("Disabled = 2", "Disabled = 7"),
        good.replace("optional(stop) ?? false", "optional(stop) ?? true"),
    ] {
        let changed = Source::new(&changed, &root).guarantees().unwrap();
        assert_ne!(
            lock,
            changed.render_lock_with_coverage(
                soro::certora::lock_metadata(30),
                &checked,
                &Default::default()
            )
        );
    }
    // The wrong-error mutant has the same prover-visible claim but a different lock.
    let mutant = Source::new(&wrong, &root);
    let mutant_lock = mutant.guarantees().unwrap().render_lock_with_coverage(
        soro::certora::lock_metadata(30),
        &checked,
        &Default::default(),
    );
    assert!(
        mutant_lock.contains("else Other // non-return proven; error identity unmodeled"),
        "{mutant_lock}"
    );
    assert_ne!(lock, mutant_lock);

    // An `else trap` policy is a single non-return claim.
    let trap = good.replace("else Disabled: enable", "else trap: enable");
    let trap_bundle = Source::new(&trap, &root).emit_certora(30).unwrap();
    assert!(
        !trap_bundle
            .skipped()
            .iter()
            .any(|s| s.id.statement().starts_with("policy ")),
        "{:?}",
        trap_bundle.skipped()
    );
    std::fs::remove_dir_all(root).unwrap();
}

/// Certora cannot distinguish a policy that fails with the wrong named error,
/// so neither the original nor the mutant may count error identity as proven.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn wrong_policy_error_mutation_is_never_credited_to_certora() {
    let (root, good, wrong) = named_policy_sources("prover");
    let opts = ProveOptions::default();
    let mut locks = vec![];
    for (src, label) in [(&good, "Disabled"), (&wrong, "Other")] {
        let source = Source::new(src, &root);
        let bundle = source.emit_certora(30).unwrap();
        let report = prove_bundle(&bundle, &opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(report.status, ProofStatus::Partial, "{label}");
        assert!(
            report
                .checked_claims
                .iter()
                .any(|id| id.statement() == NAMED_POLICY_NON_RETURN),
            "{label}: {:?}",
            report.checked_claims
        );
        assert!(
            !report
                .checked_claims
                .iter()
                .chain(&report.partial_claims)
                .any(|id| id.statement().contains(" else ")),
            "{label}: error identity credited: {:?}",
            report.checked_claims
        );
        let lock = source.guarantees().unwrap().render_lock_with_coverage(
            soro::certora::lock_metadata(30),
            &report.checked_claims,
            &report.partial_claims,
        );
        assert!(
            lock.contains(&format!(
                "else {label} // non-return proven; error identity unmodeled"
            )),
            "{lock}"
        );
        locks.push(lock);
    }
    // The mutation is caught by the lock (and host tests), not by the prover.
    assert_ne!(locks[0], locks[1]);
    std::fs::remove_dir_all(root).unwrap();
}

/// Run the local Certora Prover JAR on negative controls: each deliberately
/// wrong contract must fail verification with the responsible rule named.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn certora_prover_discharges_generated_rules() {
    let opts = ProveOptions::default();

    // The locked contracts are proven once, by `tests/verify_ci.py`, which
    // pins their rule counts, proof status and per-claim coverage from the
    // authoritative `soro verify` reports. This test keeps only checks that run
    // exercises nowhere else.

    // Negative control 4: `invariant false` MUST fail verification (base + sat).
    let false_inv = r#"
    contract FalseInv {
        instance x: u32 key 'X'
        pub fn get() -> u32 { return optional(x) ?? 0 }
        spec {
            invariant false
        }
    }"#;
    let false_inv_bundle = Source::new(false_inv, Path::new("."))
        .emit_certora(30)
        .unwrap();
    let err = prove_bundle(&false_inv_bundle, &opts).unwrap_err();
    assert!(
        err.contains("__certora_inv_0_init") && err.contains("__certora_inv_0_sat"),
        "{err}"
    );

    // Negative control 5: a vacuous policy guard (`blocked()` always false) MUST fail.
    let dead_root = std::env::temp_dir().join(format!("soro-dead-policy-{}", std::process::id()));
    std::fs::create_dir_all(&dead_root).unwrap();
    std::fs::write(
        dead_root.join("inner.soro"),
        "contract Inner { instance active: bool pub fn enable() { write active = true } }",
    )
    .unwrap();
    let dead_policy = r#"
    contract DeadPolicy {
        module inner = "./inner"()
        errors { Disabled = 2 }
        view fn blocked() -> bool { return false }
        policy inner { when !blocked() else Disabled: enable }
        pub fn via() { inner.enable() }
    }"#;
    let dead_bundle = Source::new(dead_policy, &dead_root)
        .emit_certora(30)
        .unwrap();
    let err = prove_bundle(&dead_bundle, &opts).unwrap_err();
    assert!(
        err.contains("__certora_policy_sat_blocked_neg") && err.contains("vacuous"),
        "{err}"
    );
    std::fs::remove_dir_all(dead_root).unwrap();

    // Negative control 1: a deliberately false explicit spec MUST fail verification.
    let broken = r#"
    contract Broken {
        instance count: u32 key 'C'
        pub fn inc(n: u32) -> u32 {
            let next = (optional(count) ?? 0) + n
            write count = next
            return next
        }
        spec {
            inc(n) {
                ensures result == old(optional(count) ?? 0) + n + 1
            }
        }
    }"#;
    let bad_bundle = Source::new(broken, Path::new("."))
        .emit_certora(30)
        .unwrap();
    let err = prove_bundle(&bad_bundle, &opts).unwrap_err();
    assert!(err.contains("__certora_method_inc"), "{err}");

    // Negative control 2: a broken invariant MUST fail verification.
    let bad_inv = r#"
    contract BadInv {
        instance bal: i32 key 'B'
        pub fn sub(n: i32) {
            write bal = (optional(bal) ?? 0i32) - n
        }
        spec {
            invariant optional(bal) ?? 0i32 >= 0
        }
    }"#;
    let bad_inv_bundle = Source::new(bad_inv, Path::new("."))
        .emit_certora(30)
        .unwrap();
    let err = prove_bundle(&bad_inv_bundle, &opts).unwrap_err();
    assert!(err.contains("__certora_inv_0_sub"), "{err}");

    // Negative control 3: a missing authorization check MUST fail verification.
    let missing_auth = r#"
    contract MissingAuth {
        instance owner: Address key 'O'
        pub fn set_owner(next: Address) {
            write owner = next
        }
        spec {
            set_owner(next) {
                ensures authorized(old(owner))
            }
        }
    }"#;
    let missing_auth_bundle = Source::new(missing_auth, Path::new("."))
        .emit_certora(30)
        .unwrap();
    let err = prove_bundle(&missing_auth_bundle, &opts).unwrap_err();
    assert!(err.contains("__certora_method_set_owner"), "{err}");
}

#[test]
fn exchange_specs_preserve_release_bytes() {
    for src in [
        include_str!("../examples/soroban-examples/single_offer/single_offer.soro"),
        include_str!("../examples/swap/swap.soro"),
    ] {
        let (body, _) = src.split_once("    spec {").unwrap();
        assert_eq!(
            soro::compile(src).unwrap(),
            soro::compile(&format!("{body}}}")).unwrap()
        );
    }
}

#[test]
fn stored_principal_requires_an_address_in_the_selected_state() {
    let src = include_str!("../examples/soroban-examples/single_offer/single_offer.soro");
    let after = src.replace("old(current.seller)", "current.seller");
    let bundle = soro::emit_certora(&after).unwrap();
    assert!(!bundle.skipped().iter().any(|s| s.required));
    let create = src.replace("authorized(seller)", "authorized(current.seller)");
    let run = |contract: &str| {
        soro::run_tests(&format!(
            r#"{contract}
        test "new owner" {{
            mock auth
            assert create(env::address(1), env::address(2), env::address(3), 1, 2) == unit
        }}"#
        ))
    };
    run(&create).unwrap();
    assert!(
        run(&create.replace(
            "authorized(current.seller)",
            "authorized(old(current.seller))"
        ))
        .unwrap_err()
        .contains("violated ensures")
    );
    for bad in [
        "current.sell_price",
        "current.unknown",
        "old(current.sell_price)",
        "old(current.unknown)",
    ] {
        assert!(
            soro::compile(&src.replace("old(current.seller)", bad)).is_err(),
            "{bad}"
        );
    }
}

const CONDITIONAL_SPEC: &str = r#"contract Change {
    const EMPTY = 0
    instance n: u32
    pub fn invariant(result: u32) -> u32 {
        let before: u32 = optional(n) ?? EMPTY
        write n = result
        return before
    }
    spec {
        invariant (optional(n) ?? EMPTY >= 0)
        invariant(x) {
            ensures present(n)
            ensures optional(n) ?? EMPTY == x
            ensures result == if old(present(n)) { old(optional(n) ?? EMPTY) } else { EMPTY }
        }
        rule replace(x: u32) {
            let y = if x == EMPTY { 1 } else { x }
            call invariant(y)
            let last: u32 = call invariant(x)
            assert last == y && present(n)
        }
    }
}"#;

#[test]
fn aliases_and_conditional_snapshots_agree_on_the_host_and_emit_rules() {
    let cases = r#"test "absence then replacement" {
        assert invariant(42) == 0
        assert invariant(7) == 42
    }"#;
    let run = |src: &str| soro::run_tests(&format!("{src}\n{cases}"));
    run(CONDITIONAL_SPEC).unwrap();
    let lock = Source::new(CONDITIONAL_SPEC, Path::new("."))
        .guarantees()
        .unwrap()
        .render_lock();
    assert!(lock.contains("read_or(n, 0) == args.result"), "{lock}");
    assert!(
        soro::compile(&CONDITIONAL_SPEC.replace("last: u32", "last: i64"))
            .unwrap_err()
            .contains("expected i64")
    );
    let wrong = CONDITIONAL_SPEC.replace("old(present(n))", "!old(present(n))");
    assert!(run(&wrong).unwrap_err().contains("violated ensures"));
    let bundle = soro::emit_certora(CONDITIONAL_SPEC).unwrap();
    assert!(!bundle.skipped().iter().any(|s| s.required));
    assert!(
        bundle
            .rules()
            .iter()
            .any(|r| r.name == "__certora_rule_replace")
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn prove_conditional_snapshots_and_refute_reversed_selection() {
    let prove = |src| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    prove(CONDITIONAL_SPEC).unwrap();
    let wrong = CONDITIONAL_SPEC.replace("old(present(n))", "!old(present(n))");
    assert!(
        prove(&wrong)
            .unwrap_err()
            .contains("__certora_method_invariant")
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn stored_permission_cannot_be_supplied_by_the_new_seller() {
    // The replacement has permission at return. A post-state projection
    // substituted for old(current.seller) would let this mutation pass.
    let source = include_str!("../examples/soroban-examples/single_offer/single_offer.soro")
        .replace(
            "auth offer.seller\n        write current = Offer(seller: offer.seller,",
            "auth offer.buy_token\n        write current = Offer(seller: offer.buy_token,",
        );
    let bundle = soro::emit_certora(&source).unwrap();
    let err = prove_bundle(&bundle, &ProveOptions::default()).unwrap_err();
    assert!(
        err.contains("__certora_method_updt_price (updt_price) failed: expected SUCCESS, got FAIL")
            && !err.contains("__certora_reach_updt_price"),
        "{err}"
    );
    // The same mutant satisfies the different requirement that *the new*
    // seller approved the change. Keep the withdrawal obligation on the old seller.
    let (prefix, suffix) = source.rsplit_once("old(current.seller)").unwrap();
    let post = soro::emit_certora(&format!("{prefix}current.seller{suffix}")).unwrap();
    prove_bundle(&post, &ProveOptions::default()).unwrap();
}

#[test]
#[ignore = "requires Certora Prover"]
fn exchange_negative_controls() {
    let offer = include_str!("../examples/soroban-examples/single_offer/single_offer.soro");
    let swap = include_str!("../examples/swap/swap.soro");
    for (source, method) in [
        (
            offer.replacen("auth offer.seller", "auth offer.buy_token", 1),
            "withdraw",
        ),
        (
            offer.replacen(
                "ensures authorized(old(current.seller))",
                "ensures amount >= 0",
                1,
            ),
            "withdraw",
        ),
        (
            swap.replace("check amount_a >= min_a_for_b else TooLittleA", ""),
            "swap",
        ),
        (
            swap.replace(
                "ensures amount_a - min_a_for_b >= 0",
                "ensures authorized(a)",
            ),
            "swap",
        ),
        (
            swap.replace(
                "ensures amount_b - min_b_for_a >= 0",
                "ensures min_b_for_a >= 0",
            ),
            "swap",
        ),
    ] {
        let bundle = soro::emit_certora(&source).unwrap();
        let err = prove_bundle(&bundle, &ProveOptions::default()).unwrap_err();
        assert!(
            err.contains(&format!(
                "__certora_method_{method} ({method}) failed: expected SUCCESS, got FAIL"
            )),
            "{err}"
        );
    }
}

/// Prove Soro's Soroban value tagging and checked 32-bit arithmetic bitvector
/// identities directly with Certora Prover (`-smt_useBV`).
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn certora_proves_soroban_tag_primitives() {
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], []); // 0: assert / assume / (i32)
    types.ty().function([ValType::I64], []); // 1: (i64)
    types.ty().function([ValType::I32, ValType::I32], []); // 2: (i32, i32)

    let mut imports = ImportSection::new();
    imports.import("env", "CERTORA_assert_c", EntityType::Function(0)); // fn 0
    imports.import("env", "CERTORA_assume_c", EntityType::Function(0)); // fn 1

    let mut funcs = FunctionSection::new();
    funcs.function(0); // fn 2: roundtrip(x: u32)
    funcs.function(1); // fn 3: canonical(w: u64)
    funcs.function(2); // fn 4: checked_add(x: u32, y: u32)
    funcs.function(2); // fn 5: checked_sub(x: u32, y: u32)
    funcs.function(1); // fn 6: immediate_i128_to_i256(x: i64)

    let mut exports = ExportSection::new();
    let rule_names = [
        "roundtrip",
        "canonical",
        "checked_add",
        "checked_sub",
        "immediate_i128_to_i256",
    ];
    for (i, name) in rule_names.iter().enumerate() {
        exports.export(name, ExportKind::Func, 2 + i as u32);
    }

    let mut code = CodeSection::new();

    // 1. roundtrip: unpack(pack(x)) == x where pack(x) = (u64(x) << 32) | 4
    let mut f = Function::new([]);
    for op in [
        I::LocalGet(0),
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Const(32),
        I::I64ShrU,
        I::I32WrapI64,
        I::LocalGet(0),
        I::I32Eq,
        I::Call(0),
        I::End,
    ] {
        f.instruction(&op);
    }
    code.function(&f);

    // 2. canonical: low32(w) == 4 => pack(unpack(w)) == w
    let mut f = Function::new([]);
    for op in [
        I::LocalGet(0),
        I::I32WrapI64,
        I::I32Const(4),
        I::I32Eq,
        I::Call(1),
        I::LocalGet(0),
        I::I64Const(32),
        I::I64ShrU,
        I::I32WrapI64,
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::LocalGet(0),
        I::I64Eq,
        I::Call(0),
        I::End,
    ] {
        f.instruction(&op);
    }
    code.function(&f);

    // 3. checked_add: ((pack(x)>>32) + (pack(y)>>32) > u32::MAX) == (x.wrapping_add(y) < x)
    let mut f = Function::new([(1, ValType::I64)]);
    for op in [
        I::LocalGet(0),
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Const(32),
        I::I64ShrU,
        I::LocalGet(1),
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Const(32),
        I::I64ShrU,
        I::I64Add,
        I::LocalTee(2),
        I::I64Const(u32::MAX as i64),
        I::I64GtU,
        I::LocalGet(0),
        I::LocalGet(1),
        I::I32Add,
        I::LocalGet(0),
        I::I32LtU,
        I::I32Eq,
        I::Call(0),
        // When no overflow, retagging matches pack(x + y).
        I::LocalGet(2),
        I::I64Const(u32::MAX as i64),
        I::I64GtU,
        I::LocalGet(2),
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::LocalGet(0),
        I::LocalGet(1),
        I::I32Add,
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Eq,
        I::I32Or,
        I::Call(0),
        I::End,
    ] {
        f.instruction(&op);
    }
    code.function(&f);

    // 4. checked_sub: ((pack(x)>>32) - (pack(y)>>32) > u32::MAX) == (x < y)
    let mut f = Function::new([(1, ValType::I64)]);
    for op in [
        I::LocalGet(0),
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Const(32),
        I::I64ShrU,
        I::LocalGet(1),
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Const(32),
        I::I64ShrU,
        I::I64Sub,
        I::LocalTee(2),
        I::I64Const(u32::MAX as i64),
        I::I64GtU,
        I::LocalGet(0),
        I::LocalGet(1),
        I::I32LtU,
        I::I32Eq,
        I::Call(0),
        // When no underflow, retagging matches pack(x - y).
        I::LocalGet(2),
        I::I64Const(u32::MAX as i64),
        I::I64GtU,
        I::LocalGet(2),
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::LocalGet(0),
        I::LocalGet(1),
        I::I32Sub,
        I::I64ExtendI32U,
        I::I64Const(32),
        I::I64Shl,
        I::I64Const(4),
        I::I64Or,
        I::I64Eq,
        I::I32Or,
        I::Call(0),
        I::End,
    ] {
        f.instruction(&op);
    }
    code.function(&f);

    // 5. immediate_i128_to_i256: ((x << 8) | 11) + 2 == (x << 8) | 13
    let mut f = Function::new([]);
    for op in [
        I::LocalGet(0),
        I::I64Const(8),
        I::I64Shl,
        I::I64Const(11),
        I::I64Or,
        I::I64Const(2),
        I::I64Add,
        I::LocalGet(0),
        I::I64Const(8),
        I::I64Shl,
        I::I64Const(13),
        I::I64Or,
        I::I64Eq,
        I::Call(0),
        I::End,
    ] {
        f.instruction(&op);
    }
    code.function(&f);

    module
        .section(&types)
        .section(&imports)
        .section(&funcs)
        .section(&exports)
        .section(&code);
    let wasm = module.finish();
    wasmparser::validate(&wasm).unwrap();

    let results = prove_harness(&wasm, &rule_names, &ProveOptions::default()).unwrap();
    for name in rule_names {
        assert_eq!(results.get(name).map(String::as_str), Some("SUCCESS"));
    }
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn guards_and_upgrade_authority_are_checked_independently() {
    let root = std::env::temp_dir().join(format!("soro-policy-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let verify = |src: &str| {
        std::fs::write(root.join("main.soro"), src).unwrap();
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&root)
            .args(["verify", "--infer"])
            .output()
            .unwrap()
    };
    std::fs::write(
        root.join("inner.soro"),
        "contract Inner { instance active: bool pub fn enable() { write active = true } }",
    )
    .unwrap();
    std::fs::write(
        root.join("middle.soro"),
        r#"contract Middle {
        module inner = "./inner"()
        instance ok: bool key 'OK'
        view fn allowed() -> bool { return optional(ok) ?? true }
        policy inner { when allowed() else trap: enable }
        export enable from inner
    }"#,
    )
    .unwrap();
    let out = verify(
        r#"contract App {
        module middle = "./middle"()
        errors { Disabled = 2 }
        instance stop: bool key 'STOP'
        view fn blocked() -> bool { return optional(stop) ?? false }
        policy middle { when !blocked() else Disabled: enable }
        pub fn via() { middle.enable() }
    }"#,
    );
    assert!(out.status.success(), "{out:?}");
    let lock = String::from_utf8(out.stdout).unwrap();
    assert!(
        lock.contains("policy middle.enable when !blocked() else Disabled")
            && lock.contains("policy middle.inner.enable when"),
        "{lock}"
    );
    // An upgrade contract missing owner authorization must fail when checked
    // against an explicit upgrade authorization requirement.
    let upgrade = include_str!("../examples/soroban-examples/upgrade/old_contract.soro");
    let bad = upgrade
        .replace("auth admin", "")
        .trim_end()
        .strip_suffix('}')
        .unwrap()
        .to_owned()
        + "\n    spec { upgrade(new_wasm_hash) { ensures authorized(old(owner)) } }\n}\n";
    let out = verify(&bad);
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("verification incomplete"),
        "{out:?}"
    );
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(unix)]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn symlink_uses_the_compilers_adjacent_baseline() {
    let root = std::env::temp_dir().join(format!("soro-link-{}", std::process::id()));
    std::fs::create_dir_all(root.join("other")).unwrap();
    std::fs::write(
        root.join("other/source.soro"),
        include_str!("../examples/tallies/tallies.soro"),
    )
    .unwrap();
    std::os::unix::fs::symlink("other/source.soro", root.join("main.soro")).unwrap();
    std::fs::write(root.join("main.spec.lock"), "stale").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .arg("verify")
        .output()
        .unwrap();
    std::fs::remove_dir_all(root).unwrap();
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("inferred guarantees changed"),
        "{out:?}"
    );
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn native_verification_rejects_mutations_and_stale_locks() {
    let root = std::env::temp_dir().join(format!("soro-native-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let verify = |text: &str, mode: &[&str], expected: bool| {
        std::fs::write(root.join("main.soro"), text).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&root)
            .arg("verify")
            .args(mode)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), expected, "{output:?}");
        let diagnostics = String::from_utf8_lossy(&output.stderr);
        if !expected && !text.contains("spec {") {
            assert!(
                diagnostics.contains("inferred guarantees changed")
                    && diagnostics.contains("ensures"),
                "{output:?}"
            );
        }
        if !expected {
            return diagnostics.into_owned();
        }
        String::from_utf8(output.stdout).unwrap()
    };
    let src = include_str!("../examples/tallies/tallies.soro");
    let report = verify(src, &["--lock"], true);
    assert!(report.contains("ensures totals[user] >= old(read_or(totals[user], 0))"));
    assert!(report.contains("ensures unchanged_except(totals, user)"));
    let lock = std::fs::read_to_string(root.join("main.spec.lock")).unwrap();
    assert!(lock.contains("guarantees Tallies {") && lock.contains("// obligations: sha256:"));
    assert_eq!(verify(src, &["--infer"], true), lock);
    verify(&src.replace("next", "updated"), &[], true);
    verify(&src.replace("auth user", ""), &[], false);
    let broken_spec = format!(
        "{}\n    spec {{ increment(user, value) {{ ensures result == old(total(user)) + value + 1 }} }}\n}}\n",
        src.trim_end().strip_suffix('}').unwrap()
    );
    assert!(verify(&broken_spec, &[], false).contains("verification incomplete"));
    std::fs::remove_dir_all(root).unwrap();
}

const SCENARIO: &str = r#"contract Scenario {
    instance count: u32 key 'N'
    pub fn increment(by: u32) -> u32 {
        let next = (optional(count) ?? 0) + by
        write count = next
        return next
    }
    spec {
        rule twice(x: u32) {
            assume x > 0
            let first = call increment(x)
            call increment(x)
            assert result == first + x && first == old(optional(count) ?? 0) + x
        }
        rule possible(x: u32) {
            call increment(x)
            satisfy result == 42
        }
        rule overflow(x: u32) {
            assume optional(count) ?? 0 == 4294967295
            assume x > 0
            call increment(x)
            rejects
        }
    }
}
"#;

const POINTS: &str = r#"contract Points {
    persistent n[id: u32]: u32 key ['N', id]
    pub fn put(k: u32, v: u32) -> u32 {
        write n[k] = v
        return v
    }
    spec {
        rule frame(x: u32, probe: u32) {
            let k: u32 = if x == 0 { 1 } else { x - 1 }
            let existed: bool = present(n[probe])
            let before: u32 = optional(n[probe]) ?? x
            call put(k, if x == 0 { 7 } else { x - 1 })
            let seen: bool = present(n[probe])
            let after: u32 = optional(n[probe]) ?? x
            let expected: u32 = if k == probe { result } else { before }
            assert after == expected && seen == (existed || k == probe)
        }
        rule snapshot(x: u32) {
            assume x < 100
            call put(x + 1, x)
            let saved: u32 = optional(n[x + 1]) ?? 42
            call put(x + 1, result + 1)
            assert saved == x && result == saved + 1
        }
    }
}"#;

#[test]
fn typed_points_are_erased_and_locked() {
    let plain = format!("{} }}", POINTS.split_once("spec {").unwrap().0);
    assert_eq!(
        soro::compile(POINTS).unwrap(),
        soro::compile(&plain).unwrap()
    );
    let lock = |s: &str| {
        Source::new(s, Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let baseline = lock(POINTS);
    assert_eq!(baseline, lock(&format!("\n{POINTS}")));
    for change in [
        POINTS.replace("{ 7 }", "{ 8 }"),
        POINTS.replace("present(n[probe])", "present(n[x])"),
        POINTS.replace("result + 1", "result + 2"),
        POINTS.replace("x + 1]) ?? 42", "x + 1]) ?? 43"),
    ] {
        assert_ne!(baseline.lines().last(), lock(&change).lines().last());
    }
    for bad in [
        POINTS.replace("let saved: u32", "let saved: i32"),
        POINTS.replace("{ 7 }", "{ true }"),
        POINTS.replace("{ 7 }", "{ 7i32 }"),
        POINTS.replace("present(n[probe])", "present(n[true])"),
        POINTS.replace("x + 1, x", "x + 1, result"),
        POINTS.replace("x + 1, x", "x + 1, saved"),
        POINTS.replace("result + 1", "old(saved)"),
        POINTS.replace("let k: u32", "let x: u32"),
        POINTS.replace("persistent", "temporary"),
        POINTS.replace(
            "assert saved == x && result == saved + 1",
            "let y: u32 = x; rejects",
        ),
    ] {
        assert!(soro::compile(&bad).is_err(), "{bad}");
    }
    soro::emit_certora(POINTS).unwrap();
}

#[test]
#[ignore = "requires Certora Prover"]
fn typed_points_check_branches_frames_and_argument_definedness() {
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    let report = prove(POINTS).unwrap();
    for name in ["frame", "snapshot"] {
        for kind in ["rule", "witness"] {
            assert_eq!(
                report.results[&format!("__certora_{kind}_{name}")],
                "SUCCESS"
            );
        }
    }
    let err = prove(&POINTS.replace("write n[k]", "write n[0]")).unwrap_err();
    for name in ["frame", "snapshot"] {
        assert!(
            err.contains(&format!(
                "__certora_rule_{name} (*) failed: expected SUCCESS, got FAIL"
            )),
            "{err}"
        );
    }
    let (prefix, _) = POINTS.split_once("assume x < 100").unwrap();
    let invalid = format!(
        "{} assume x == 4294967295; call put(x + 1, x); rejects }}
          rule high(x: u32) {{ call put(x + 18446744073709551616, x); assert true }} }} }}",
        prefix.replace("{ 7 }", "{ x - 1 }")
    );
    let err = prove(&invalid).unwrap_err();
    for name in [
        "rule_frame",
        "rule_snapshot",
        "witness_snapshot",
        "rule_high",
        "witness_high",
    ] {
        assert!(
            err.contains(&format!("__certora_{name} (*) failed")),
            "{err}"
        );
    }
}

#[test]
fn scenario_names_cannot_replace_literals_or_leak_into_old() {
    let source = r#"contract Echo {
        pub fn echo(x: bool) -> bool { return x }
        spec {
            rule test(arg: bool) {
                let answer = call echo(arg)
                assert answer == old(arg)
            }
        }
    }"#;
    soro::emit_certora(source).unwrap();
    for literal in ["true", "false", "result", "self", "ledger_sequence", "unit"] {
        for bad in [
            source.replace("answer", literal),
            source.replace("arg", literal),
        ] {
            assert!(soro::compile(&bad).is_err(), "{bad}");
        }
    }
    let bad = source.replace("old(arg)", "old(answer)");
    assert!(soro::compile(&bad).unwrap_err().contains("answer"));
    let ambiguous = r#"contract Both {
        init() {}
        pub fn init() {}
        spec { rule deployment() { call init(); assert true } }
    }"#;
    assert!(soro::compile(ambiguous).unwrap_err().contains("call init"));
}

#[test]
#[ignore = "requires Certora Prover"]
fn named_boolean_binding_is_not_a_literal() {
    let bundle = soro::emit_certora(
        r#"contract Echo {
        pub fn echo(x: bool) -> bool { return x }
        spec {
            rule must_be_true(arg: bool) {
                let answer = call echo(arg)
                assert answer
            }
        }
    }"#,
    )
    .unwrap();
    let err = prove_bundle(&bundle, &ProveOptions::default()).unwrap_err();
    assert!(
        err.contains("__certora_rule_must_be_true (*) failed: expected SUCCESS, got FAIL"),
        "{err}"
    );
}

#[test]
fn named_rules_are_typed_erased_and_locked() {
    let plain = format!("{} }}", SCENARIO.split_once("spec {").unwrap().0);
    assert_eq!(
        soro::compile(SCENARIO).unwrap(),
        soro::compile(&plain).unwrap()
    );
    for bad in [
        SCENARIO.replace("x: u32", "x: i32"),
        SCENARIO.replace("assume x > 0", "assume result > 0"),
        SCENARIO.replace("call increment(x)", "call missing(x)"),
        SCENARIO.replace("rule possible", "rule twice"),
        SCENARIO.replace("let first", "let x"),
    ] {
        assert!(soro::compile(&bad).is_err(), "{bad}");
    }
    let lock = |s: &str| {
        Source::new(s, Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    assert_ne!(lock(SCENARIO), lock(&SCENARIO.replace("== 42", "== 43")));
    assert!(lock(SCENARIO).contains("let first = call increment(x)"));
}

#[test]
#[ignore = "requires Certora Prover"]
fn named_rules_check_each_goal_and_its_reachability() {
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    let report = prove(SCENARIO).unwrap();
    for name in ["twice", "possible", "overflow"] {
        assert_eq!(report.results[&format!("__certora_rule_{name}")], "SUCCESS");
        assert_eq!(
            report.results[&format!("__certora_witness_{name}")],
            "SUCCESS"
        );
        assert!(
            report
                .checked_claims
                .iter()
                .any(|id| id.statement().starts_with(&format!("rule {name}(")))
        );
    }
    let broken = SCENARIO
        .replace("first + x", "first")
        .replace("== 42", "< 0")
        .replace("4294967295", "1");
    let err = prove(&broken).unwrap_err();
    for name in ["rule_twice", "witness_possible", "rule_overflow"] {
        assert!(err.contains(&format!("__certora_{name} ")), "{err}");
    }
    let err = prove(&SCENARIO.replace("x > 0", "x < 0")).unwrap_err();
    assert!(
        err.contains("__certora_witness_twice") && err.contains("__certora_witness_overflow"),
        "{err}"
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn deployment_rules_and_raw_sunbeam_harnesses() {
    let src = r#"contract Deploy {
    instance n: u32 key 'N'
    init(x: u32) { write n = x }
    pub fn get() -> u32 { return optional(n) ?? 0 }
    spec {
        rule created(x: u32) {
            call init(x)
            call get()
            assert result == x && result * result >= 0
        }
    }
}
"#;
    prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default()).unwrap();
    let release = soro::compile("contract Raw { pub fn id(x: u32) -> u32 { return x } }").unwrap();
    let imports = [
        (
            "env".into(),
            "CERTORA_nondet_u32_c".into(),
            vec![],
            vec![ValType::I32],
        ),
        (
            "env".into(),
            "CERTORA_assert_c".into(),
            vec![ValType::I32],
            vec![],
        ),
    ];
    for (op, ok) in [(I::I64Eq, true), (I::I64Ne, false)] {
        let wasm = soro::certora::instrument_sunbeam(&release, &imports, |entries, ids| {
            let mut body = Function::new([(1, ValType::I64)]);
            for i in [
                I::Call(ids[0]),
                I::I64ExtendI32U,
                I::I64Const(32),
                I::I64Shl,
                I::I64Const(4),
                I::I64Or,
                I::LocalTee(0),
                I::Call(entries["id"]),
                I::LocalGet(0),
                op,
                I::Call(ids[1]),
                I::End,
            ] {
                body.instruction(&i);
            }
            vec![("raw_identity".into(), vec![], body)]
        })
        .unwrap();
        let result = prove_harness(&wasm, &["raw_identity"], &ProveOptions::default());
        if ok {
            result.unwrap();
        } else {
            assert!(result.unwrap_err().contains("expected SUCCESS, got FAIL"));
        }
    }
}

#[test]
fn unused_permission_is_not_an_auth_request() {
    let bundle = soro::emit_certora("contract NoAuth { pub fn f(a: Address) -> bool { return true } spec { f(a) { ensures !authorized(a) } } }").unwrap();
    assert!(
        bundle
            .skipped()
            .iter()
            .any(|s| s.required && s.reason.contains("permission"))
    );
}

#[test]
fn constructor_computed_storage_reads_fail_closed() {
    let computed = r#"contract ComputedInit {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        init(k: u32) { let v = require optional(gates[k + 1]) else trap; write n = v }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let b = soro::emit_certora(computed).unwrap();
    assert!(!b.rules().iter().any(|r| r.name == "__certora_inv_0_init"));
    assert!(b.skipped().iter().any(|s| s.required));
    assert!(prove_bundle(&b, &ProveOptions::default()).is_err());

    let resolvable = r#"contract ResolvableInit {
        persistent gates[account: Address]: u32 key ['G', account]
        instance n: u32 key 'N'
        init(a: Address) { check optional(gates[a]) ?? 0 > 0 else trap; write n = 1 }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let b = soro::emit_certora(resolvable).unwrap();
    assert!(b.rules().iter().any(|r| r.name == "__certora_inv_0_init"));
    assert!(
        b.rules()
            .iter()
            .any(|r| r.name == "__certora_inv_0_init_reach")
    );
    assert!(
        b.rules()
            .iter()
            .any(|r| r.name == "__certora_method___constructor")
    );
    assert!(
        b.rules()
            .iter()
            .any(|r| r.name == "__certora_reach___constructor")
    );

    let via_helper = r#"contract HelperInit {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        view fn load(slot: u32) -> u32 { return require optional(gates[slot]) else trap }
        init(k: u32) { let alias = k; write n = load(alias) }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let b = soro::emit_certora(via_helper).unwrap();
    assert!(b.rules().iter().any(|r| r.name == "__certora_inv_0_init"));
    assert!(
        b.rules()
            .iter()
            .any(|r| r.name == "__certora_inv_0_init_reach")
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn impossible_constructors_cannot_use_preexisting_storage_witnesses() {
    let invariant_only = r#"contract Impossible {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        init(k: u32) { let v = require optional(gates[k]) else trap; write n = v }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let err = prove_bundle(
        &soro::emit_certora(invariant_only).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    assert!(
        err.contains("__certora_inv_0_init_reach") && err.contains("vacuous/unreachable"),
        "{err}"
    );

    let with_method_claim = r#"contract ImpossibleMethod {
        persistent gates[account: Address]: u32 key ['G', account]
        instance n: u32 key 'N'
        init(a: Address) { check optional(gates[a]) ?? 0 > 0 else trap; write n = 1 }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let err = prove_bundle(
        &soro::emit_certora(with_method_claim).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    assert!(
        err.contains("__certora_reach___constructor")
            && err.contains("__certora_inv_0_init_reach")
            && err.contains("vacuous/unreachable"),
        "{err}"
    );

    let literal_helper = r#"contract ImpossibleLiteral {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        view fn load(slot: u32) -> u32 { return require optional(gates[slot]) else trap }
        init() { let slot = 0; write n = load(slot) }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    let err = prove_bundle(
        &soro::emit_certora(literal_helper).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    assert!(
        err.contains("__certora_inv_0_init_reach") && err.contains("vacuous/unreachable"),
        "{err}"
    );

    let write_then_read = r#"contract FreshWrite {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        init(k: u32, v: u32) { write gates[k] = v; write n = require optional(gates[k]) else trap }
        pub view fn value() -> u32 { return optional(n) ?? 0 }
        spec { invariant optional(n) ?? 0 >= 0 }
    }"#;
    prove_bundle(
        &soro::emit_certora(write_then_read).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap();
}

#[test]
#[ignore = "requires Certora Prover"]
fn structured_report_deduplicates_proof_counts_and_gates_rollback_credit() {
    let root = std::env::temp_dir().join(format!("soro-report-proof-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();

    let repeated = "contract Example {
        spec { value(n) { ensures result == n; ensures result == n } }
        pub fn value(n: u32) -> u32 { return n }
    }";
    std::fs::write(root.join("main.soro"), repeated).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .args(["verify", "main.soro", "--cases", "4"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("(1 proven,"), "{stdout}");
    let report: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("target/verification/Example/report.json")).unwrap(),
    )
    .unwrap();
    let successes = report["coverage"]["value"]["success"].as_u64().unwrap();
    assert!(successes > 0);
    let claims = report["claims"].as_array().unwrap();
    let matching: Vec<_> = claims
        .iter()
        .filter(|r| r["method"] == "value" && r["claim"] == "ensures result == n")
        .collect();
    assert_eq!(matching.len(), 1, "{claims:?}");
    assert_eq!(matching[0]["source"], "explicit");
    assert_eq!(matching[0]["proof"], "checked");
    assert_eq!(matching[0]["host"], "tested");
    assert_eq!(matching[0]["observations"].as_u64().unwrap(), successes);
    let checked_count = claims.iter().filter(|r| r["proof"] == "checked").count();
    assert_eq!(checked_count, 1, "{claims:?}");
    let rollback = claims
        .iter()
        .find(|r| r["claim"] == "on_failure rollback")
        .unwrap();
    assert_eq!(rollback["observations"].as_u64().unwrap(), 0, "{rollback}");
    assert_eq!(rollback["host"], "not observed", "{rollback}");
    assert_eq!(rollback["proof"], "unmodeled", "{rollback}");

    let guarded = r#"contract Guarded {
        errors { Zero = 1 }
        pub fn nonzero(n: u32) -> u32 {
            check n > 0 else Zero
            return n
        }
    }
    test "zero fails" { assert env::fails(nonzero(0)) == env::error(Zero) }"#;
    std::fs::write(root.join("guarded.soro"), guarded).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .args(["verify", "guarded.soro", "--cases", "4"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let report: serde_json::Value = serde_json::from_str(
        &std::fs::read_to_string(root.join("target/verification/Guarded/report.json")).unwrap(),
    )
    .unwrap();
    let rollback = report["claims"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["claim"] == "on_failure rollback")
        .unwrap();
    assert!(rollback["observations"].as_u64().unwrap() > 0, "{rollback}");
    assert_eq!(rollback["host"], "tested", "{rollback}");
    assert_eq!(rollback["proof"], "host-checked", "{rollback}");

    let _ = std::fs::remove_dir_all(&root);
}
