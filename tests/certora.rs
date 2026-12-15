use soro::{
    Source,
    certora::{Bundle, ProveOptions, Rule, RuleKind, prove_bundle},
};
use std::path::Path;
use std::process::Command;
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
fn emits_validated_certora_bundles_for_locked_contracts() {
    let cases = [
        ("examples/counter/counter.soro", 30, 0, 1, 1),
        ("examples/tallies/tallies.soro", 30, 0, 2, 2),
        ("examples/swap/swap.soro", 30, 0, 1, 0),
        ("examples/upgrade/old_contract.soro", 30, 0, 3, 0),
        ("examples/mint_lock/mint_lock.soro", 30, 0, 3, 0),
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
            .rules
            .iter()
            .filter(|r| r.kind == RuleKind::Policy)
            .count();
        let methods = b
            .rules
            .iter()
            .filter(|r| r.kind == RuleKind::Method)
            .count();
        let invs = b
            .rules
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
    }
}

#[test]
fn guarantees_lock_captures_explicit_and_inferred_claims() {
    let src = r#"
    contract Vault {
        instance total: u32 key 'Total'
        pub fn add(n: u32) -> u32 {
            let next = read_or(total, 0) + n
            write total = next
            return next
        }
        spec {
            invariant read_or(total, 0) >= 0
            add(n) {
                ensures result == old(read_or(total, 0)) + n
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
            .rules
            .iter()
            .any(|r| r.name == "__certora_method_add")
    );
    assert!(bundle.rules.iter().any(|r| r.name == "__certora_inv_0_add"));
}

/// Run the local Certora Prover JAR on compiler-generated WASM bundles for all
/// locked contracts plus negative controls.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn certora_prover_discharges_generated_rules() {
    let opts = ProveOptions::default();

    for (tag, path, proto) in [
        ("counter", "examples/counter/counter.soro", 30),
        ("tallies", "examples/tallies/tallies.soro", 30),
        ("swap", "examples/swap/swap.soro", 30),
        ("old", "examples/upgrade/old_contract.soro", 30),
        ("mint_lock", "examples/mint_lock/mint_lock.soro", 30),
        (
            "pausable",
            "examples/openzeppelin/fungible_pausable/fungible_pausable.soro",
            28,
        ),
    ] {
        let bundle = bundle_for(path, proto);
        println!(
            "=== {tag}: {} rules, {} skipped ===",
            bundle.rules.len(),
            bundle.skipped.len()
        );
        let report = prove_bundle(&bundle, &opts)
            .unwrap_or_else(|e| panic!("{tag}: Certora verification failed:\n{e}"));
        for rule in &bundle.rules {
            println!("PASS {tag}/{}: {}", rule.name, report.results[&rule.name]);
        }
    }

    // Negative control 1: a deliberately false explicit spec MUST fail verification.
    let broken = r#"
    contract Broken {
        instance count: u32 key 'C'
        pub fn inc(n: u32) -> u32 {
            let next = read_or(count, 0) + n
            write count = next
            return next
        }
        spec {
            inc(n) {
                ensures result == old(read_or(count, 0)) + n + 1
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
            write bal = read_or(bal, 0i32) - n
        }
        spec {
            invariant read_or(bal, 0i32) >= 0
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

    let rules = rule_names
        .iter()
        .map(|name| Rule {
            name: (*name).into(),
            kind: RuleKind::Method,
            method: (*name).into(),
            claims: vec![format!("primitive {name}")],
            expect_violation: false,
        })
        .collect();
    let bundle = Bundle {
        wasm,
        release_sha256: "primitives".into(),
        rules,
        skipped: vec![],
    };
    let report = prove_bundle(&bundle, &ProveOptions::default()).unwrap();
    for name in rule_names {
        assert_eq!(
            report.results.get(name).map(String::as_str),
            Some("SUCCESS")
        );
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
        view fn allowed() -> bool { return true }
        policy inner { when allowed() else trap: enable }
        export enable from inner
    }"#,
    )
    .unwrap();
    let out = verify(
        r#"contract App {
        module middle = "./middle"()
        error Disabled = 2
        view fn blocked() -> bool { return false }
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
    let upgrade = include_str!("../examples/upgrade/old_contract.soro");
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
    assert!(lock.contains("spec Tallies {") && lock.contains("// obligations: sha256:"));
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
