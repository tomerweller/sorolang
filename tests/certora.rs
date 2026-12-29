use soro::{
    Source,
    certora::{Bundle, ProofStatus, ProveOptions, RuleKind, prove_bundle, prove_harness},
};
use std::path::Path;
use std::process::Command;
#[path = "certora/arithmetic.rs"]
mod arithmetic;
#[path = "certora/settlement.rs"]
mod settlement;
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction as I, Module, TypeSection, ValType,
};

#[track_caller]
fn assert_refuted(err: &soro::certora::ProveError, failed: &[&str], vacuous: &[&str]) {
    let mut expected = std::collections::BTreeMap::new();
    for (names, verdict) in [(failed, "FAIL"), (vacuous, "SUCCESS")] {
        for &name in names {
            let previous = expected.insert(name.to_owned(), verdict.to_owned());
            assert!(previous.is_none(), "duplicate expected rule: {name}");
        }
    }
    assert!(!expected.is_empty());
    assert_eq!(err.mismatches, expected, "{err}");
    if !vacuous.is_empty() {
        assert!(err.to_string().contains("vacuous/unreachable"), "{err}");
    }
}

fn bundle_for(path: &str) -> Bundle {
    let p = Path::new(path);
    let src = std::fs::read_to_string(p).unwrap();
    Source::new(&src, p.parent().unwrap())
        .emit_certora()
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

#[test]
fn release_binds_every_invariant_step_to_the_host_program() {
    use sha2::{Digest, Sha256};
    use soro_compiler::{certora::Release, ir, syntax};

    let src = "contract Counter {
        instance n: u32
        pub fn reset() { write n = 0 }
        pub fn increment() { write n = (read n ?? 0) + 1 }
        spec { invariant (read n ?? 0) == 0 }
    }";
    let ir = ir::check(syntax::parse(src, Path::new(".")).unwrap()).unwrap();
    let release = Release::new(ir, false).unwrap();
    let bundle = release.bundle().unwrap();
    let (wasm, _, mut guarantees) = release.into_parts();
    assert_eq!(wasm, soro::compile(src).unwrap());
    assert_eq!(bundle.release_sha256(), hex::encode(Sha256::digest(&wasm)));
    // Mutating a detached report cannot remove the violating entry's step.
    guarantees.methods.remove("increment").unwrap();
    for method in ["increment", "reset"] {
        assert!(bundle.rules().iter().any(|r| {
            r.name == format!("__certora_inv_0_step_{method}")
                && r.claims.contains(&guarantees.invariants[0].id())
        }));
    }
}

#[test]
fn unused_records_need_no_arena_for_release_or_proof() {
    let source = |declaration: &str| {
        format!(
            "contract Counter {{
                {declaration}
                persistent vals[id: u32]: u32 key ['V', id]
                pub fn get(id: u32) -> u32 {{ return read vals[id] ?? 0 }}
                spec {{ get(id) {{ ensures result == (read vals[id] ?? 0) }} }}
            }}"
        )
    };
    let base = soro::compile(&source("")).unwrap();
    for kind in ["struct", "local struct", "record"] {
        let src = source(&format!("{kind} Unused {{ n: u32 }}"));
        if kind != "record" {
            // Public records, unlike structs, also contribute ABI metadata.
            assert_eq!(soro::compile(&src).unwrap(), base, "{kind}");
        }
        let bundle = soro::emit_certora(&src).unwrap();
        assert!(
            bundle
                .rules()
                .iter()
                .any(|r| r.name == "__certora_method_get")
        );
    }
}

#[test]
fn unsupported_indices_fail_at_the_source_clause() {
    for (ty, index, reason) in [
        ("u32", "x + 1", "computed storage index"),
        ("u64", "72057594037927936", "storage index literal"),
        ("i64", "-36028797018963969", "storage index literal"),
    ] {
        let src = format!(
            r#"contract Key {{
            persistent n[id: {ty}]: u32 key ['N', id]
            pub fn id(x: {ty}) -> {ty} {{ return x }}
            spec {{ id(x) {{
                ensures result == x
                ensures read n[{index}] ?? 0 == 0
            }} }}
        }}"#
        );
        soro::compile(&src).unwrap();
        assert!(soro::emit_certora(&src).unwrap_err().contains(reason));
        let valid = src.replace(&format!("n[{index}]"), "n[x]");
        let b = soro::emit_certora(&valid).unwrap();
        assert!(b.rules().iter().any(|r| r.name == "__certora_method_id"));
        if ty == "i64" {
            soro::emit_certora(&src.replace(index, "-36028797018963968")).unwrap();
        }
    }
}

// (literal, supported at full width, supported in the bounded domain)
fn i128_storage_limits() -> [(i128, bool, bool); 8] {
    let bound = 1i128 << 48;
    let top = 1i128 << 55;
    [
        (-top - 1, false, false),
        (-top, true, false),
        (-bound - 1, true, false),
        (-bound, true, true),
        (bound, true, true),
        (bound + 1, true, false),
        (top - 1, true, false),
        (top, false, false),
    ]
}

#[test]
fn i128_storage_literals_respect_proof_and_immediate_limits() {
    for (n, full, bounded) in i128_storage_limits() {
        for (read, reason) in [
            (format!("read n[{n}i128] ?? 0"), "storage index literal"),
            (format!("read n[0] ?? {n}i128"), "storage fallback"),
        ] {
            let src = format!(
                "contract Limits {{
                persistent n[id: i128]: i128 key ['N', id]
                pub fn get() -> i128 {{ return {read} }}
                spec {{ get() {{ ensures result == ({read}) }} }}
            }}"
            );
            for (mode, accepted) in [(false, full), (true, bounded)] {
                let result = Source::new(&src, Path::new(".")).certora_domain(mode);
                if accepted {
                    let (bundle, _) = result.unwrap();
                    assert!(bundle.skipped().is_empty(), "{read}, bounded={mode}");
                    assert!(
                        bundle
                            .rules()
                            .iter()
                            .any(|r| r.name == "__certora_method_get")
                    );
                } else {
                    let err = result.expect_err("unsupported literal accepted");
                    assert!(err.contains(reason), "{read}, bounded={mode}: {err}");
                }
            }
        }
    }
}

#[test]
fn inferred_i128_fallbacks_use_the_selected_domain_in_rules_reports_and_locks() {
    use soro::guarantees::Channel;
    for (n, full, bounded) in i128_storage_limits() {
        let src = format!(
            "contract Limits {{
                instance n: i128
                pub fn get() -> i128 {{ return read n ?? {n}i128 }}
            }}"
        );
        let source = Source::new(&src, Path::new("."));
        for (mode, formal) in [(false, full), (true, bounded)] {
            let (bundle, guarantees) = source.certora_domain(mode).unwrap();
            let row = guarantees
                .report_claims()
                .into_iter()
                .find(|r| r.id.statement().starts_with("ensures result =="))
                .unwrap();
            assert_eq!(
                row.channel,
                if formal {
                    Channel::Formal
                } else {
                    Channel::Runtime
                }
            );
            assert_eq!(
                row.reason.is_some_and(|r| r.contains("storage fallback")),
                !formal
            );
            assert_eq!(
                bundle.requirements().iter().any(|r| r.id == row.id),
                !formal
            );
            assert!(bundle.skipped().is_empty());
            for name in ["__certora_method_get", "__certora_reach_get"] {
                let rule = bundle.rules().iter().find(|r| r.name == name).unwrap();
                assert_eq!(rule.claims.contains(&row.id), formal, "{n}, bounded={mode}");
            }
            let lock = guarantees.render_lock_with_coverage(
                bundle.lock_metadata(),
                &Default::default(),
                &Default::default(),
            );
            let statement = row.id.statement();
            assert_eq!(lock.contains(&format!("runtime get: {statement}")), !formal);
            assert_eq!(
                lock.contains(&format!("        {statement} // unmodeled")),
                formal
            );
        }
    }
}

#[test]
fn i128_storage_literals_use_the_same_domain_in_invariants_and_rules() {
    for clause in [
        "invariant (read n[0] ?? 281474976710657i128) >= 0",
        "rule lookup() { call ping(); assert !exists n[281474976710657i128] }",
    ] {
        let src = format!(
            "contract Limits {{
            persistent n[id: i128]: i128 key ['N', id]
            pub fn ping() -> u32 {{ return 1 }}
            spec {{ {clause} }}
        }}"
        );
        let source = Source::new(&src, Path::new("."));
        source.certora_domain(false).unwrap();
        let err = source.certora_domain(true).err().unwrap();
        assert!(
            err.contains("storage fallback") || err.contains("storage index literal"),
            "{err}"
        );
    }
}

#[test]
fn tagged_key_capacity_includes_the_symbol() {
    let source = |count: usize| {
        let names = (0..count).map(|i| format!("k{i}")).collect::<Vec<_>>();
        let params = names
            .iter()
            .map(|n| format!("{n}: u32"))
            .collect::<Vec<_>>();
        let indices = vec!["0"; count].join(", ");
        format!(
            "contract Keys {{
            persistent n[{}]: u32 key ['K', {}]
            pub fn get() -> u32 {{ return read n[{indices}] ?? 0 }}
            spec {{ get() {{
                ensures read n[{indices}] ?? 0 == 0
            }} }}
        }}",
            params.join(", "),
            names.join(", ")
        )
    };
    let valid = soro::emit_certora(&source(31)).unwrap();
    assert!(
        valid
            .rules()
            .iter()
            .any(|r| r.name == "__certora_method_get")
    );
    let too_large = source(32);
    let scenario = too_large
        .replace("spec { get() {", "spec { rule check_key() {")
        .replace("ensures read", "let value: u32 = read")
        .replace("?? 0 == 0", "?? 0; call get(); assert result == value");
    let nested = scenario
        .replace("= read n", "= if exists n")
        .replace("?? 0; call", "{ 1 } else { 0 }; call");
    for src in [&too_large, &scenario, &nested] {
        soro::compile(src).unwrap();
        let error = soro::emit_certora(src).unwrap_err();
        assert!(error.contains("at most 31 indices"), "{error}");
    }
    // Executable storage accesses can exceed the proof scratch space.
    let executable = format!("{}}}", too_large.split_once("spec").unwrap().0);
    soro::compile(&executable).unwrap();
}

#[test]
fn rule_keys_distinguish_ledger_shapes_without_changing_release_code() {
    let rule = |declaration: &str, field: &str| {
        let src = format!(
            "contract Keys {{
                persistent {declaration}
                pub fn get(user: Address) -> u32 {{ return 0 }}
                spec {{ get(user) {{ ensures read {field} ?? 0 == 0 }} }}
            }}"
        );
        soro::emit_certora(&src)
    };
    let numeric = rule("n: u32 key 007", "n").unwrap();
    assert_eq!(numeric.wasm(), rule("n: u32 key 7", "n").unwrap().wasm());
    let mut seen = std::collections::BTreeSet::new();
    for (declaration, field) in [
        ("n: u32 key 7", "n"),
        ("n: u32 key '7'", "n"),
        ("n: u32 key ['7']", "n"),
        ("n[a: Address]: u32 key a", "n[user]"),
        ("n[a: Address]: u32 key [a]", "n[user]"),
        ("n[a: Address]: u32 key ['7', a]", "n[user]"),
    ] {
        let bundle = rule(declaration, field).unwrap();
        assert_eq!(bundle.release_sha256(), numeric.release_sha256());
        assert!(bundle.skipped().is_empty());
        assert!(seen.insert(bundle.wasm().to_vec()), "{declaration}");
    }
    assert!(
        rule(r#"n: u32 key "7""#, "n")
            .unwrap_err()
            .contains("storage key shape not supported in Certora rule")
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn literal_indices_detect_mutations_at_the_declared_tag() {
    let src = r#"contract Key {
        persistent n[id: u32]: u32 key ['N', id]
        pub fn put() { write n[0] = 1 }
        spec { put() { ensures read n[0] ?? 0 == old(read n[0] ?? 0) } }
    }"#;
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    prove(&src.replace("write n[0]", "write n[1]")).unwrap();
    let err = prove(src).unwrap_err();
    assert_refuted(&err, &["__certora_method_put"], &[]);
    // No typed old() premise: the initial entry can have any host tag.
    let wide = r#"contract Limit {
        persistent n[id: i128]: i128 key ['N', id]
        pub fn get() -> i128 { return read n[-36028797018963968i128] ?? 36028797018963967i128 }
        spec { get() { ensures result == (read n[-36028797018963968i128] ?? 36028797018963967i128) } }
    }"#;
    prove(wide).unwrap();
    prove(&wide.replace("== (read", "== old(read")).unwrap();
    let getters = r#"contract Readers {
        persistent n[id: u32]: i128 key ['N', id]
        persistent a[id: u32]: i64 key ['A', id]
        persistent b[id: u32]: u64 key ['B', id]
        instance copy: u64
        instance s: Symbol
        pub fn get() -> i128 { return read n[1] ?? 2 }
        pub fn signed(k: u32) -> i64 { return read a[k] ?? 2 }
        pub fn unsigned(k: u32) -> u64 { return read b[k] ?? 2 }
        pub fn save(k: u32) { write copy = read b[k] ?? 2 }
        fn load(x: u32) -> i128 { return read n[x] else trap }
        pub fn required(k: u32) -> i128 { let id = k; return load(id) }
        pub fn symbol_value() -> Symbol { return read s else trap }
        pub fn ping() {}
        spec {
            invariant read copy ?? 0 >= 0
            get() { ensures result == (read n[1] ?? 2) }
            signed(k) { ensures result == (read a[k] ?? 2) }
            unsigned(k) { ensures result == (read b[k] ?? 2) }
            required(k) { ensures result == result }
            rule returned(k: u32) { call required(k); assert result == result }
            rule second(k: u32) { call ping(); call required(k); assert result == result }
            rule later_alias(j: u32) {
                call ping()
                let first = j
                let k = first
                call unsigned(k)
                assert result == result
            }
            rule later_literal() {
                call ping()
                let k = 7u32
                call signed(k)
                assert result == result
            }
            rule later_symbolic() {
                call ping()
                let k = symbolic<u32>()
                call required(k)
                assert result == result
            }
            rule symbolic_slot(x: Symbol) {
                call symbol_value()
                let after = read s ?? x
                assert true
            }
            rule lookup() { call get(); assert result == (read n[1] ?? 2) }
            rule argument(k: u32) { call signed(k); assert result == (read a[k] ?? 2) }
            rule symbol() {
                let k = symbolic<u32>()
                call signed(k)
                assert result == (read a[k] ?? 2)
            }
            rule alias(j: u32) {
                let k = j
                call unsigned(k)
                assert result == (read b[k] ?? 2)
            }
            rule observed(j: u32) {
                let k = j
                call unsigned(k)
                let after = read b[k] ?? 2
                assert result == after
            }
        }
    }"#;
    prove(getters).unwrap();
    // Even a tautology requires the post-state value to have the declared
    // type. If the method never decodes it, a valid but wrong tag refutes it.
    let unchecked = getters
        .replace("return read n[1] ?? 2", "return 2")
        .replace("result == (read n[1]", "(read n[1] ?? 2) == (read n[1]");
    let error = prove(&unchecked).unwrap_err();
    assert_refuted(
        &error,
        &["__certora_method_get", "__certora_rule_lookup"],
        &[],
    );
    for changed in [
        wide.replacen("-36028797018963968", "-36028797018963967", 1),
        wide.replacen("36028797018963967", "36028797018963966", 1),
    ] {
        let err = prove(&changed).unwrap_err();
        assert_refuted(&err, &["__certora_method_get"], &[]);
    }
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
    spec { put(x) { ensures read n[x] ?? 0 == old(read n[x] ?? 0) } }
}"#;
    assert!(
        soro::emit_certora(key)
            .unwrap_err()
            .contains("requires u32, found i32")
    );
    let vector = r#"contract Vector {
    pub fn hit(x: bool) -> bool {
        if x {
            return 2u32 in [1u32,2u32]
        }
        return false
    }
    spec { hit(x) { ensures !result } }
}"#;
    assert!(soro::emit_certora(vector).is_ok());
    let membership = vector.replace("2u32 in [1u32,2u32]", "2 in [1u32,2u32]");
    assert!(soro::emit_certora(&membership).is_ok());
    let late = r#"contract Late {
    instance owner: Address key ['Admin']
    init(admin: Address) { write owner = admin }
    pub fn upgrade(new_wasm_hash: Bytes32) {
        let admin = read owner else trap
        upgrade new_wasm_hash
        auth admin
    }
}"#;
    let bundle = soro::emit_certora(late).unwrap();
    assert!(
        bundle
            .requirements()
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
    let vector = r#"contract Search {
        pub fn hit(x: bool) -> bool {
            if x { return 2u32 in [1u32,2u32] }
            return false
        }
        spec { hit(x) { ensures result == x } }
    }"#;
    prove_bundle(&soro::emit_certora(vector).unwrap(), &opts).unwrap();
    for src in [
        vector.replace("result == x", "!result"),
        vector.replace("[1u32,2u32]", "[1u32,1u32,1u32,1u32,2u32]"),
    ] {
        let error = prove_bundle(&soro::emit_certora(&src).unwrap(), &opts).unwrap_err();
        assert_refuted(&error, &["__certora_method_hit"], &[]);
    }
    for (src, rule) in [
        (
            r#"contract Large {
    pub fn id(x: i128) -> i128 { return x }
    spec { id(x) { ensures result < 170141183460469231731687303715884105727 } }
}"#,
            "__certora_method_id",
        ),
        (
            r#"contract Step {
    instance n: i128 key 'N'
    pub fn step() {
        if read n ?? 0i128 > 281474976710656i128 {
            write n = -1i128
        } else {
            write n = 281474976710657i128
        }
    }
    spec { invariant read n ?? 0 >= 0 }
}"#,
            "__certora_inv_0_step_step",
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
        assert_refuted(&err, &[rule], &[]);
    }
    for src in [
        r#"contract Large {
    pub fn id(x: i128) -> i128 { return x }
    spec {
        id(x) { ensures result == x }
        rule wide() {
            call id(170141183460469231731687303715884105726 + 1)
            assert result == 170141183460469231731687303715884105727
        }
    }
}"#,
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
fn transfer_balance_partitions_check_the_same_predicate_in_every_leaf() {
    use wasmparser::{Operator, Parser, Payload, TypeRef};
    let bundle = bundle_for("examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let mut index = 0;
    let mut assertion = None;
    let mut exports = Vec::new();
    let mut checked = 0;
    for payload in Parser::new(0).parse_all(bundle.wasm()) {
        match payload.unwrap() {
            Payload::ImportSection(section) => {
                for import in section.into_imports() {
                    let import = import.unwrap();
                    if matches!(import.ty, TypeRef::Func(_)) {
                        if import.name == "CERTORA_assert_c" {
                            assertion = Some(index);
                        }
                        index += 1;
                    }
                }
            }
            Payload::ExportSection(section) => {
                for export in section {
                    let export = export.unwrap();
                    if matches!(
                        export.name,
                        "__certora_rule_plain_transfer_balance"
                            | "__certora_rule_delegated_transfer_balance"
                    ) {
                        exports.push(export.index);
                    }
                }
            }
            Payload::CodeSectionEntry(body) => {
                if exports.contains(&index) {
                    let ops = body
                        .get_operators_reader()
                        .unwrap()
                        .into_iter()
                        .collect::<Result<Vec<_>, _>>()
                        .unwrap();
                    let leaves = ops
                        .windows(2)
                        .filter_map(|pair| match pair {
                            [
                                Operator::LocalGet { local_index },
                                Operator::Call { function_index },
                            ] if Some(*function_index) == assertion => Some(*local_index),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    // Two let-definedness checks precede the eight leaves.
                    assert_eq!(leaves.len(), 10);
                    assert!(leaves[2..].iter().all(|&local| local == leaves[2]));
                    checked += 1;
                }
                index += 1;
            }
            _ => {}
        }
    }
    assert_eq!(checked, 2);
}

#[test]
fn emits_validated_certora_bundles_for_locked_contracts() {
    let cases = [
        ("examples/soroban-examples/counter/counter.soro", 0, 1, 1),
        ("examples/tallies/tallies.soro", 0, 2, 2),
        ("examples/swap/swap.soro", 0, 1, 0),
        (
            "examples/soroban-examples/upgrade/old_contract.soro",
            0,
            3,
            0,
        ),
        (
            "examples/soroban-examples/mint_lock/mint_lock.soro",
            0,
            3,
            0,
        ),
        (
            "examples/openzeppelin/fungible_pausable/fungible_pausable.soro",
            9,
            8,
            10,
        ),
    ];
    for (path, min_policies, min_methods, min_invs) in cases {
        let b = bundle_for(path);
        for requirement in b.requirements() {
            assert_ne!(requirement.channel.label(), "formal");
            assert!(!b.rules().iter().any(|r| r.claims.contains(&requirement.id)));
            assert!(!b.skipped().iter().any(|s| s.id == requirement.id));
        }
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
            let next = (read count ?? 0) + n
            write count = next
            return next
        }
        pub fn batch(items: [u32]) -> u32 {
            return items.length
        }
        spec {
            invariant read count ?? 0 >= 0
        }
    }"#;
    let bundle = Source::new(src, Path::new(".")).emit_certora().unwrap();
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
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        err.mismatches.is_empty()
            && err
                .to_string()
                .contains("required specification claims are not supported"),
        "{err}"
    );
}

#[test]
fn all_skipped_bundle_fails_closed_and_quick_preserves_host_report() {
    let zero_bundle = soro::emit_certora(
        "contract Empty { pub fn noop(x: bool) -> bool { if x { return true }; return false } }",
    )
    .unwrap();
    assert!(zero_bundle.rules().is_empty());
    let err = prove_bundle(
        &zero_bundle,
        &ProveOptions {
            jar: Some(Path::new("Cargo.toml").to_path_buf()),
            timeout_secs: 5,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        err.mismatches.is_empty() && err.to_string().contains("zero Certora safety rules"),
        "{err}"
    );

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
                ensures read vals[who] ?? 0 == n
            }
        }
    }"#;
    let emit_err = Source::new(arena_src, Path::new("."))
        .emit_certora()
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
fn inferred_presence_and_checks_share_the_authored_predicate() {
    for (body, post, text) in [
        (
            "instance owner: Address pub fn who() -> Address { return read owner else trap }",
            "who() { ensures old(exists owner) }",
            "old(present(owner))",
        ),
        (
            "pub fn who(x: u32) { check x > 0 else trap }",
            "who(x) { ensures x > 0 }",
            "x > 0",
        ),
    ] {
        let src = format!("contract C {{ {body} spec {{ {post} }} }}");
        let (bundle, guarantees) = Source::new(&src, Path::new("."))
            .emit_certora_with_guarantees()
            .unwrap();
        let rows = guarantees.report_claims();
        let matching = rows
            .iter()
            .filter(|row| row.id.statement().contains(text))
            .collect::<Vec<_>>();
        assert_eq!(matching.len(), 1, "{rows:?}");
        assert_eq!(matching[0].origin, "explicit");
        for kind in [RuleKind::Method, RuleKind::Reachability] {
            assert!(bundle.rules().iter().any(|r| {
                r.kind == kind && r.method == "who" && r.claims.contains(&matching[0].id)
            }));
        }
    }
}

const MIXED_SUPPORT: &str = r#"contract Mixed {
    instance total: u128
    instance n: u32
    pub fn bump() { write total = (read total ?? 0u128) + 1u128 }
    pub fn ordered(a: Address, b: Address) { check a < b else trap }
    spec {
        bump() { ensures (read n ?? 0) == old(read n ?? 0) }
        ordered(a, b) { ensures a != b }
    }
}"#;

const WORD_COMPARISONS: &str = r#"contract Words {
    instance n: u64
    pub fn cap(x: u64) { check x <= 10 else trap }
    pub fn eq(x: u64) { check (read n ?? 0) == x else trap }
    fn above(x: i64, y: i64) -> bool { return x > y }
    pub fn ordered(x: i64, y: i64) -> bool { return above(x, y) }
    pub fn increment() { write n = (read n ?? 0) + 1 }
    pub fn bump(x: u64) -> bool {
        let positive = x > 0
        write n = (read n ?? 0) + x
        return positive
    }
    spec { cap(x) { ensures x >= 0 } }
}"#;

#[test]
fn inferred_word_comparisons_are_formal() {
    let bundle = soro::emit_certora(WORD_COMPARISONS).unwrap();
    for method in ["cap", "eq", "ordered", "bump"] {
        assert!(
            bundle
                .rules()
                .iter()
                .any(|r| r.method == method && r.kind == RuleKind::Method)
        );
    }
    let formal = |method: &str, text: &str| {
        bundle.rules().iter().any(|r| {
            r.kind == RuleKind::Method
                && r.method == method
                && r.claims.iter().any(|c| c.statement().contains(text))
        })
    };
    assert!(formal("cap", "x >= 0"));
    assert!(formal("increment", ">= old("));
    assert!(formal("bump", "!(x > 0) ||"));
    assert!(formal("bump", "result == (x > 0)"));

    let only =
        soro::emit_certora("contract C { pub fn f(x: u64) { check x <= 10 else trap } }").unwrap();
    assert!(
        only.rules()
            .iter()
            .flat_map(|r| &r.claims)
            .any(|id| id.statement().contains("x <= 10"))
    );
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn word_comparison_limits_preserve_independent_proofs_and_authored_goals() {
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    let report = prove(WORD_COMPARISONS).unwrap();
    for method in ["cap", "increment", "bump"] {
        assert!(report.checked_claims.iter().any(|c| c.method == method));
    }
    prove(&WORD_COMPARISONS.replace("ensures x >= 0", "ensures x <= 10")).unwrap();
    let err = prove(&WORD_COMPARISONS.replace("ensures x >= 0", "ensures x < 10")).unwrap_err();
    assert_refuted(&err, &["__certora_method_cap"], &[]);
}

#[test]
fn unsupported_inferences_leave_authored_claims_and_witnesses_intact() {
    let (bundle, guarantees) = Source::new(MIXED_SUPPORT, Path::new("."))
        .emit_certora_with_guarantees()
        .unwrap();
    assert!(
        !bundle.skipped().iter().any(|s| s.required),
        "{:?}",
        bundle.skipped()
    );
    for method in ["bump", "ordered"] {
        let authored = guarantees
            .report_claims()
            .into_iter()
            .find(|r| r.id.method == method && r.origin == "explicit")
            .unwrap();
        for kind in [RuleKind::Method, RuleKind::Reachability] {
            assert!(
                bundle
                    .rules()
                    .iter()
                    .any(|r| { r.kind == kind && r.claims.contains(&authored.id) }),
                "{method}: {kind:?}"
            );
        }
        assert!(
            bundle.requirements().iter().any(|r| {
                r.id.method == method
                    && r.reason.is_some()
                    && r.id
                        .statement()
                        .contains(if method == "bump" { ">=" } else { "a < b" })
            }),
            "{:?}",
            bundle.requirements()
        );
    }
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn prove_authored_siblings_and_refute_false_versions() {
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    let report = prove(MIXED_SUPPORT).unwrap();
    for (method, claim) in [
        ("bump", "read_or(n, 0) == old(read_or(n, 0))"),
        ("ordered", "a != b"),
    ] {
        assert!(
            report
                .checked_claims
                .iter()
                .any(|id| { id.method == method && id.statement() == format!("ensures {claim}") })
        );
    }
    let wrong = MIXED_SUPPORT
        .replace("== old", "!= old")
        .replace("a != b", "a == b");
    let err = prove(&wrong).unwrap_err();
    assert_refuted(
        &err,
        &["__certora_method_bump", "__certora_method_ordered"],
        &[],
    );
}

#[test]
fn inferred_invariants_follow_symbolic_support_without_relaxing_explicit_goals() {
    for (ty, key, reason) in [
        ("i32", r#""total""#, "storage key shape"),
        ("u128", "'total'", "Certora integer operands"),
        ("i256", "'total'", "Certora integer operands"),
    ] {
        let src = format!(
            "contract Counter {{
            persistent total: {ty} key {key}
            pub fn bump() -> bool {{
                write total = (read total ?? 0{ty}) + 1{ty}
                return true
            }}
        }}"
        );
        let (bundle, guarantees) = Source::new(&src, Path::new("."))
            .emit_certora_with_guarantees()
            .unwrap();
        assert!(bundle.skipped().is_empty(), "{:?}", bundle.skipped());
        assert!(bundle.rules().iter().any(|r| r.kind == RuleKind::Method));
        let inv = bundle
            .requirements()
            .iter()
            .find(|r| r.id.scope() == "invariant")
            .unwrap();
        assert_eq!(inv.channel.label(), "runtime");
        assert!(inv.reason.unwrap().contains(reason));
        let lock = guarantees.render_lock();
        let (formal, runtime) = lock.split_once("\nrequirements {").unwrap();
        assert!(!formal.contains("invariant "));
        assert!(runtime.contains("runtime *: invariant read_or(total, 0) >= 0 // inferred"));
        let explicit = src.replace("pub fn", "spec { invariant read total ?? 0 >= 0 } pub fn");
        let err = soro::emit_certora(&explicit).unwrap_err();
        assert!(err.contains("invariant:") && err.contains(reason), "{err}");
    }
}

#[test]
fn getter_and_host_counter_keep_separate_proof_coverage() {
    let src = r#"contract Counts {
        instance n: u32
        pub view fn auth_count() -> u32 { return read n ?? 0 }
        pub fn ping() {}
        spec { ping() { ensures auth_count() == 0 } }
    }"#;
    let (bundle, guarantees) = Source::new(src, Path::new("."))
        .emit_certora_with_guarantees()
        .unwrap();
    let claims = guarantees.report_claims();
    let matching: Vec<_> = claims
        .iter()
        .filter(|r| r.id.method == "ping" && r.id.statement() == "ensures auth_count() == 0")
        .collect();
    let [getter, counter] = matching.as_slice() else {
        panic!("{matching:?}")
    };
    assert_ne!(getter.id, counter.id);
    assert_eq!(getter.origin, "explicit");
    assert_eq!(counter.channel.label(), "formal");
    let method = bundle
        .rules()
        .iter()
        .find(|r| r.name == "__certora_method_ping")
        .unwrap();
    assert!(method.claims.contains(&getter.id));
    assert!(method.claims.contains(&counter.id));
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
    let (bundle, guarantees) = source.emit_certora_with_guarantees().unwrap();
    let rows = guarantees.report_claims();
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
        [
            "ensures result == x",
            "ensures result >= 0",
            "ensures auth_count() == 0",
            "ensures event_count() == 0",
            "ensures external_calls() == 0"
        ]
    );
}

#[test]
fn guarantees_lock_captures_explicit_and_inferred_claims() {
    let src = r#"
    contract Vault {
        instance total: u32 key 'Total'
        pub fn add(n: u32) -> u32 {
            let next = (read total ?? 0) + n
            write total = next
            return next
        }
        spec {
            invariant read total ?? 0 >= 0
            add(n) {
                ensures result == old(read total ?? 0) + n
            }
        }
    }"#;
    let source = Source::new(src, Path::new("."));
    let (bundle, g) = source.emit_certora_with_guarantees().unwrap();
    let lock = g.render_lock();
    assert!(lock.contains("invariant read_or(total, 0) >= 0 // explicit"));
    assert!(lock.contains("ensures result == (old(read_or(total, 0)) + n) // explicit"));
    assert!(lock.contains("// obligations: sha256:"));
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
            .any(|r| r.name == "__certora_inv_0_step_add")
    );
}

#[test]
fn invariant_steps_cannot_shadow_initialization_or_witnesses() {
    let bundle = soro::emit_certora(
        "contract Levels {
            instance n: u32
            init() { write n = 1 }
            pub fn sat() { write n = 2 }
            pub fn init_reach() { write n = 3 }
            spec { invariant read n ?? 0 >= 0 }
        }",
    )
    .unwrap();
    for (suffix, method, violation) in [
        ("init", "__constructor", false),
        ("init_reach", "__constructor", true),
        ("sat", "*", true),
        ("step_sat", "sat", false),
        ("step_init_reach", "init_reach", false),
    ] {
        let name = format!("__certora_inv_0_{suffix}");
        let rule = bundle.rules().iter().find(|r| r.name == name).unwrap();
        assert_eq!(rule.method, method);
        assert_eq!(rule.expect_violation, violation);
    }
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
        view fn blocked() -> bool { return read stop ?? false }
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

#[test]
fn policy_guard_index_ignores_unguarded_outer_rules() {
    let root = std::env::temp_dir().join(format!("soro-policy-index-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("inner.soro"),
        "contract Inner {
            instance active: bool
            pub fn enable() { write active = true }
        }",
    )
    .unwrap();
    std::fs::write(
        root.join("middle.soro"),
        r#"contract Middle {
            module inner = "./inner"()
            errors { Disabled = 2 }
            instance stop: bool key 'STOP'
            view fn blocked() -> bool { return read stop ?? false }
            policy inner { when !blocked() else Disabled: enable }
            export enable from inner
        }"#,
    )
    .unwrap();
    let outer = r#"contract Outer {
        module middle = "./middle"()
        policy middle { always: enable }
        pub fn via() { middle.enable() }
    }"#;
    let guarantees = Source::new(outer, &root).guarantees().unwrap();
    assert_eq!(guarantees.policies.len(), 1);
    let policy = &guarantees.policies[0];
    assert_eq!(policy.index, 0);
    let claims = guarantees.report_claims();
    assert!(
        claims
            .iter()
            .any(|claim| claim.id == policy.id()
                && claim.channel == soro::guarantees::Channel::Formal),
        "{claims:?}"
    );
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_rule_names_preserve_module_boundaries() {
    let (root, _, _) = named_policy_sources("qualified");
    std::fs::write(
        root.join("child.soro"),
        "contract Child { pub fn b_c() {} pub fn c() {} }",
    )
    .unwrap();
    let src = r#"contract Parent {
        module a = "./child"()
        module a_b = "./child"()
        errors { Disabled = 2 }
        view fn blocked() -> bool { return false }
        policy a { when !blocked() else Disabled: b_c always: c }
        policy a_b { when !blocked() else Disabled: c always: b_c }
        pub fn via() { a.b_c(); a_b.c() }
    }"#;
    let bundle = Source::new(src, &root).emit_certora().unwrap();
    let names: Vec<_> = bundle
        .rules()
        .iter()
        .filter(|r| r.kind == RuleKind::Policy)
        .map(|r| r.name.as_str())
        .collect();
    assert_eq!(names.len(), 2);
    assert_ne!(names[0], names[1]);
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn unreachable_guard_does_not_pin_a_live_predicate() {
    let (root, good, _) = named_policy_sources("unused-guard");
    let source = good.replace(
        "pub fn via() { inner.enable() }",
        "pub view fn via() -> bool { return blocked() }",
    );
    let always = source.replace("when !blocked() else Disabled:", "always:");
    let guarded = Source::new(&source, &root);
    assert!(guarded.guarantees().unwrap().policies.is_empty());
    assert!(
        guarded
            .audit()
            .unwrap()
            .contains("policy inner.enable unreachable")
    );
    assert_eq!(
        guarded.compile().unwrap(),
        Source::new(&always, &root).compile().unwrap()
    );
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_tracks_private_target_argument_types_and_layouts() {
    let (root, good, _) = named_policy_sources("target");
    let lock = |declarations: &str, params: &str, args: &str| {
        let child = format!("contract Inner {{ {declarations} pub fn enable({params}) {{}} }}");
        std::fs::write(root.join("inner.soro"), child).unwrap();
        let source = good.replace("inner.enable()", &format!("inner.enable({args})"));
        Source::new(&source, &root)
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let u32_arg = lock("", "x: u32", "1");
    let u64_arg = lock("", "x: u64", "1");
    assert_eq!(
        u32_arg.rsplit_once("// obligations: ").unwrap().0,
        u64_arg.rsplit_once("// obligations: ").unwrap().0
    );
    assert_ne!(u32_arg, u64_arg);
    assert_eq!(u32_arg, lock("", "renamed: u32", "1"));
    assert_ne!(
        lock("", "x: u32, y: u64", "1, 1"),
        lock("", "x: u64, y: u32", "1, 1")
    );
    let nested = |ty| {
        lock(
            &format!("struct Item {{ count: {ty} }} struct Batch {{ item: Item }}"),
            "batch: Batch",
            "Batch(item: Item(count: 1))",
        )
    };
    assert_ne!(nested("u32"), nested("u64"));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_compares_expanded_storage_symbols() {
    let (root, good, _) = named_policy_sources("expanded-key");
    let lock = |key| {
        let child = format!(
            "contract Inner {{ instance active: bool {key} pub fn enable() {{ write active = true }} }}"
        );
        std::fs::write(root.join("inner.soro"), child).unwrap();
        Source::new(&good, &root)
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let original = lock("");
    assert_eq!(original, lock("key 'inner_active'"));
    for key in [
        "key 'active'",
        "key ['inner_active']",
        "key \"inner_active\"",
    ] {
        assert_ne!(original, lock(key), "{key}");
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_tracks_record_layout_and_field_selection() {
    let (root, good, _) = named_policy_sources("fields");
    let lock = |text: &str| Source::new(text, &root).guarantees().unwrap().render_lock();
    let first = good
        .replace(
            "fn via() { inner.enable() }",
            "fn via() -> bool { inner.enable(); return true }",
        )
        .replace(
            "view fn blocked() -> bool { return read stop ?? false }",
            "struct Flags { a: bool, b: bool }
         view fn blocked() -> bool {
             let flags = Flags(a: true, b: false)
             return flags.a
         }",
        );
    let second = first
        .replace("a: bool, b: bool", "b: bool, a: bool")
        .replace("a: true, b: false", "b: true, a: false");
    let main = root.join("main.soro");
    for (source, check) in [
        (&first, "assert env::fails(via()) == env::error(2)"),
        (&second, "assert via()"),
    ] {
        std::fs::write(&main, format!("{source}\ntest \"guard\" {{ {check} }}")).unwrap();
        assert_eq!(soro::run_test_file(&main).unwrap(), 1);
    }
    let original = lock(&first);
    assert_eq!(original, lock(&first.replace("flags", "state")));
    for changed in [
        second,
        first.replace("flags.a", "flags.b"),
        // Same selected index and operands, different constructed keys.
        first.replace("b:", "other:"),
    ] {
        let other = lock(&changed);
        let (text, digest) = original.rsplit_once("// obligations: ").unwrap();
        let (other_text, other_digest) = other.rsplit_once("// obligations: ").unwrap();
        assert_eq!(text, other_text);
        assert_ne!(digest, other_digest);
    }
    assert_eq!(
        original,
        lock(&first.replace("struct Flags", "struct Extra { x: u32 } struct Flags"))
    );
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_tracks_checked_types_branches_reads_and_failures() {
    let (root, good, _) = named_policy_sources("operands");
    let lock = |helper: &str, body: &str, code: u32| {
        let source = good
            .replace("Other = 3", &format!("Other = {code}"))
            .replace("instance stop", "instance other: bool instance stop")
            .replace("view fn blocked()", &format!("{helper} view fn blocked()"))
            .replace("return read stop ?? false", body);
        Source::new(&source, &root)
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let guard = |body| lock("", body, 3);
    let original = guard("return read stop ?? false");
    for other in [
        "return read stop ?? true",
        "return read other ?? false",
        "let flag = read stop; return flag ?? false",
        "let flags = [0: true]; return flags[0] ?? false",
        "return exists stop",
    ] {
        assert_ne!(original, guard(other), "{other}");
    }
    assert_eq!(original, lock("", "return read stop ?? false", 4));
    assert_ne!(
        guard("return (read stop else Other) in [read other else Other]"),
        guard("let all = [read other else Other]; return (read stop else Other) in all")
    );
    assert_ne!(
        guard("if true { if false {} else {} } else { return false }; return true"),
        guard("if true { if false {} else { return false } } else {}; return true")
    );
    assert_ne!(
        guard(r#"let data = bytes("a") as Bytes32; return true"#),
        guard(r#"let data = bytes("a") as Bytes64; return true"#)
    );
    let helper = "view fn load() -> Bytes32 { return fail Other }";
    let use_helper = "let data = load(); return false";
    assert_ne!(
        lock(helper, use_helper, 3),
        lock(&helper.replace("Bytes32", "Bytes64"), use_helper, 3)
    );
    for body in [
        "check true else Other; return false",
        "return read stop else Other",
        "return if true { false } else { fail Other }",
    ] {
        let helper = format!("view fn inner_check() -> bool {{ {body} }}");
        assert_ne!(
            lock(&helper, "return inner_check()", 3),
            lock(&helper, "return inner_check()", 4),
            "{body}"
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_binds_call_sites_independently_of_function_table_order() {
    let (root, good, _) = named_policy_sources("calls");
    let lock = |helpers: &str, body: &str| {
        let source = good
            .replace("view fn blocked()", &format!("{helpers} view fn blocked()"))
            .replace("read stop ?? false", body);
        Source::new(&source, &root)
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let a = "view fn a() -> bool { return true }";
    let b = "view fn b() -> bool { return false }";
    let helpers = format!("{a} {b}");
    let original = lock(&helpers, "a() && !b()");
    assert_eq!(original, lock(&format!("{b}\n{a}"), "a() && !b()"));
    assert_ne!(original, lock(&helpers, "b() && !a()"));
    assert_ne!(original, lock(&helpers, "a() || !b()"));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_tracks_numeric_variant_values() {
    let (root, good, _) = named_policy_sources("numeric");
    let lock = |text: &str| Source::new(text, &root).guarantees().unwrap().render_lock();
    let guard = good.replace(
        "view fn blocked() -> bool { return read stop ?? false }",
        "enum Mode: u32 { A = 1, B = 2, C = 3 }
         view fn blocked() -> bool { return Mode.A < Mode.B }",
    );
    let original = lock(&guard);
    assert_ne!(
        original,
        lock(&guard.replace("A = 1, B = 2", "A = 2, B = 1"))
    );
    assert_eq!(original, lock(&guard.replace("C = 3", "C = 4")));
    let record = guard
        .replace(
            "view fn blocked",
            "struct Flags { m: Mode } view fn blocked",
        )
        .replace(
            "return Mode.A < Mode.B",
            "let x = Flags(m: Mode.A); return x.m == Mode.B",
        );
    assert_eq!(lock(&record), lock(&record.replace("C = 3", "C = 4")));
    let nested = record.replace(
        "let x = Flags(m: Mode.A)",
        "let x = [[Flags(m: Mode.A)]][0][0]",
    );
    assert_ne!(lock(&nested), lock(&nested.replace("C = 3", "C = 4")));
    assert_eq!(lock(&nested), lock(&nested.replace("C = 3", "D = 3")));
    let public = nested.replace("pub fn via()", "pub fn via(m: Mode)");
    assert_ne!(lock(&public), lock(&public.replace("C = 3", "D = 3")));
    for body in [
        "return match some(Mode.A) { Some(x) => x == Mode.B, None => false }",
        "let x = [[Mode.A]]; return x[0].length == 1",
    ] {
        let local = guard.replace("return Mode.A < Mode.B", body);
        assert_eq!(lock(&local), lock(&local.replace("C = 3", "C = 4")));
    }
    let symbolic = guard
        .replace("Mode: u32 { A = 1, B = 2, C = 3 }", "Mode { A, B }")
        .replace("Mode.A < Mode.B", "Mode.A == Mode.B");
    assert_eq!(lock(&symbolic), lock(&symbolic.replace("A, B", "C, A, B")));
    let repeated = guard
        .replace(
            "view fn blocked",
            "view fn step(acc: Mode, i: u32) -> Mode { return acc } view fn blocked",
        )
        .replace("Mode.A < Mode.B", "repeat(1, Mode.A, step) == Mode.B");
    assert_eq!(lock(&repeated), lock(&repeated.replace("C = 3", "C = 4")));
    assert_ne!(lock(&repeated), lock(&repeated.replace("A = 1", "A = 4")));
    // The same enum's entire domain matters when a vector element is validated.
    let folded = repeated
        .replace("acc: Mode, i:", "acc: Mode, item: Mode, i:")
        .replace("repeat(1,", "fold([Mode.A],");
    for validated in [
        folded,
        guard.replace("Mode.A < Mode.B", "[Mode.A][0] == Mode.B"),
        guard
            .replace("instance stop: bool", "instance stop: Mode")
            .replace("Mode.A < Mode.B", "(read stop ?? Mode.A) == Mode.B"),
    ] {
        assert_ne!(lock(&validated), lock(&validated.replace("C = 3", "C = 4")));
    }
    let stored = guard
        .replace("instance stop: bool", "instance stop: Mode")
        .replace(
            "Mode.A < Mode.B",
            "match (read stop ?? Mode.A) { A => false, B => true, C => false }",
        );
    assert_ne!(
        lock(&stored),
        lock(&stored.replace("B = 2, C = 3", "B = 3, C = 2"))
    );
    assert_ne!(
        lock(&stored),
        lock(&stored.replace("A => false, B => true", "B => true, A => false"))
    );
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn policy_lock_tracks_iteration_callback_bodies() {
    let (root, good, _) = named_policy_sources("callbacks");
    let lock = |text: &str| Source::new(text, &root).guarantees().unwrap().render_lock();
    for (call, params) in [
        ("repeat(1, 1, step)", "acc: u32, i: u32"),
        (
            r#"fold(bytes("a"), 0, step)"#,
            "acc: u32, item: u32, i: u32",
        ),
    ] {
        let source = good.replace(
            "view fn blocked() -> bool { return read stop ?? false }",
            &format!(
                "view fn step({params}) -> u32 {{ return acc + 1 }}
                      view fn blocked() -> bool {{ return {call} == 0 }}"
            ),
        );
        let original = lock(&source);
        assert_eq!(original, lock(&source.replace("acc", "total")), "{call}");
        let changed = lock(&source.replace("acc + 1", "acc + 0"));
        let (text, digest) = original.rsplit_once("// obligations: ").unwrap();
        let (other_text, other_digest) = changed.rsplit_once("// obligations: ").unwrap();
        assert_eq!(text, other_text, "{call}");
        assert_ne!(digest, other_digest, "{call}");
        let rebound = source.replace(params, &params.rsplit(", ").collect::<Vec<_>>().join(", "));
        assert_ne!(original, lock(&rebound), "{call}");
        let unused = source.replace(
            "view fn step(",
            "view fn unused() -> u32 { return 1 } view fn step(",
        );
        assert_eq!(original, lock(&unused), "{call}");
    }
    std::fs::remove_dir_all(root).unwrap();
}

/// Named-error identity is a separate, never-proven claim: the bundle lists it
/// as a runtime requirement and the lock preserves both facets.
#[test]
fn named_policy_error_identity_is_reported_separately_from_non_return() {
    let (root, good, wrong) = named_policy_sources("fast");
    let source = Source::new(&good, &root);
    let (bundle, g) = source.emit_certora_with_guarantees().unwrap();
    assert_eq!(bundle.wasm(), source.emit_certora().unwrap().wasm());
    assert_eq!(g.render_lock(), source.guarantees().unwrap().render_lock());
    let runtime: Vec<_> = bundle
        .requirements()
        .iter()
        .filter(|s| s.id.statement() == NAMED_POLICY)
        .collect();
    assert!(runtime.is_empty());
    assert!(
        !bundle
            .skipped()
            .iter()
            .any(|s| s.id.statement() == NAMED_POLICY)
    );
    assert!(
        soro::certora::assumptions(&bundle).contains("first guard checks the named contract error")
    );

    // Credit exactly what a passing policy rule proves.
    let non_return = g.policies[0].id().non_return().unwrap();
    assert_eq!(non_return.statement(), NAMED_POLICY_NON_RETURN);
    let policy = bundle
        .rules()
        .iter()
        .find(|r| r.kind == RuleKind::Policy)
        .unwrap();
    assert_eq!(policy.claims, [g.policies[0].id()]);
    let checked = [g.policies[0].id()].into_iter().collect();
    let lock = g.render_lock_with_coverage(
        soro::certora::lock_metadata(),
        &checked,
        &Default::default(),
    );
    assert!(
        lock.contains(NAMED_POLICY) && !lock.contains(&format!("runtime *: {NAMED_POLICY}")),
        "{lock}"
    );
    assert!(!lock.contains(NAMED_POLICY_NON_RETURN), "{lock}");

    assert!(lock.contains("// Soroban 30; Certora "), "{lock}");
    for changed in [
        good.replace("Disabled = 2", "Disabled = 7"),
        good.replace("read stop ?? false", "read stop ?? true"),
    ] {
        let changed = Source::new(&changed, &root).guarantees().unwrap();
        assert_ne!(
            lock,
            changed.render_lock_with_coverage(
                soro::certora::lock_metadata(),
                &checked,
                &Default::default()
            )
        );
    }
    // The wrong-error mutant changes the proof obligation and the lock.
    let mutant = Source::new(&wrong, &root);
    let mutant_lock = mutant.guarantees().unwrap().render_lock_with_coverage(
        soro::certora::lock_metadata(),
        &checked,
        &Default::default(),
    );
    assert!(mutant_lock.contains("else Other"), "{mutant_lock}");
    assert_ne!(lock, mutant_lock);

    // An `else trap` policy is a single non-return claim.
    let trap = good.replace("else Disabled: enable", "else trap: enable");
    let message = trap.replace("else trap: enable", "else \"bad\": enable");
    let message_policy = Source::new(&message, &root).guarantees().unwrap();
    let (trap_bundle, trap_policy) = Source::new(&trap, &root)
        .emit_certora_with_guarantees()
        .unwrap();
    assert!(!message_policy.policies[0].names_error());
    assert_eq!(
        message_policy.policies[0].id(),
        trap_policy.policies[0].id()
    );
    assert_ne!(message_policy.render_lock(), trap_policy.render_lock());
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

/// Each first guard proves its declared code. Changing that declaration must
/// invalidate the previous lock even when the new implementation proves it.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn named_policy_errors_are_proved_and_locked() {
    let (root, good, wrong) = named_policy_sources("prover");
    let opts = ProveOptions::default();
    let mut locks = vec![];
    for (src, label) in [(&good, "Disabled"), (&wrong, "Other")] {
        let source = Source::new(src, &root);
        let (bundle, guarantees) = source.emit_certora_with_guarantees().unwrap();
        let report = prove_bundle(&bundle, &opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert_eq!(report.status, ProofStatus::Checked, "{label}");
        assert!(
            report
                .checked_claims
                .iter()
                .any(|id| id.statement() == NAMED_POLICY.replace("Disabled", label)),
            "{label}: {:?}",
            report.checked_claims
        );
        let lock = guarantees.render_lock_with_coverage(
            soro::certora::lock_metadata(),
            &report.checked_claims,
            &report.partial_claims,
        );
        assert!(lock.contains(&format!("else {label}")), "{lock}");
        locks.push(lock);
    }
    // Each source declares its own code. The baseline distinguishes them.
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
        pub fn get() -> u32 { return read x ?? 0 }
        spec {
            invariant false
        }
    }"#;
    let false_inv_bundle = Source::new(false_inv, Path::new("."))
        .emit_certora()
        .unwrap();
    let err = prove_bundle(&false_inv_bundle, &opts).unwrap_err();
    assert_refuted(&err, &["__certora_inv_0_init"], &["__certora_inv_0_sat"]);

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
    let dead_bundle = Source::new(dead_policy, &dead_root).emit_certora().unwrap();
    let err = prove_bundle(&dead_bundle, &opts).unwrap_err();
    assert_refuted(&err, &[], &["__certora_policy_sat_blocked_neg"]);
    std::fs::remove_dir_all(dead_root).unwrap();

    // Negative control 1: a deliberately false explicit spec MUST fail verification.
    let broken = r#"
    contract Broken {
        instance count: u32 key 'C'
        pub fn inc(n: u32) -> u32 {
            let next = (read count ?? 0) + n
            write count = next
            return next
        }
        spec {
            inc(n) {
                ensures result == old(read count ?? 0) + n + 1
            }
        }
    }"#;
    let bad_bundle = Source::new(broken, Path::new(".")).emit_certora().unwrap();
    let err = prove_bundle(&bad_bundle, &opts).unwrap_err();
    assert_refuted(&err, &["__certora_method_inc"], &[]);

    // Negative control 2: a broken invariant MUST fail verification.
    let bad_inv = r#"
    contract BadInv {
        instance bal: i32 key 'B'
        pub fn sub(n: i32) {
            write bal = (read bal ?? 0i32) - n
        }
        spec {
            invariant read bal ?? 0i32 >= 0
        }
    }"#;
    let bad_inv_bundle = Source::new(bad_inv, Path::new(".")).emit_certora().unwrap();
    let err = prove_bundle(&bad_inv_bundle, &opts).unwrap_err();
    assert_refuted(&err, &["__certora_inv_0_step_sub"], &[]);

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
        .emit_certora()
        .unwrap();
    let err = prove_bundle(&missing_auth_bundle, &opts).unwrap_err();
    assert_refuted(&err, &["__certora_method_set_owner"], &[]);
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

// Link the release call sequence to the fork's transfer journal. Amounts
// are arbitrary positive u32s encoded as canonical i128 Vals. Funding the
// second seller one unit short forces failure after the first leg settled.
#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn swap_transfer_journal() {
    use wasm_encoder::{
        Function, Instruction as I,
        ValType::{I32, I64},
    };
    let src = include_str!("../examples/swap/swap.soro");
    let import = |name: &str, n| {
        (
            "env".into(),
            format!("CERTORA_SOROBAN_{name}"),
            vec![I64; n],
            vec![I64],
        )
    };
    let imports = [
        ("env".into(), "CERTORA_assume_c".into(), vec![I32], vec![]),
        ("env".into(), "CERTORA_assert_c".into(), vec![I32], vec![]),
        import("digest_cmp", 2),
        ("x".into(), "7".into(), vec![], vec![I64]),
        import("token_fund", 3),
        import("token_step", 0),
        import("token_failed", 0),
        import("token_balance", 2),
        import("call_target", 1),
        import("call_args", 1),
        ("v".into(), "1".into(), vec![I64, I64], vec![I64]),
    ];
    let run = |source: &str, witness: bool| {
        let wasm = Source::new(source, Path::new("examples/swap"))
            .compile()
            .unwrap();
        let wasm = soro::certora::instrument_sunbeam(&wasm, &imports, |entries, ids| {
            let [
                assume,
                assert,
                cmp,
                me,
                fund,
                step,
                failed,
                balance,
                target,
                args,
                get,
            ] = *<&[u32; 11]>::try_from(ids).unwrap();
            [("settled", false), ("rolled_back", true)]
                .into_iter()
                .map(|(name, short)| {
                    let mut f = Function::new([(5, I64)]);
                    let mut emit = |ops: &[I]| {
                        for op in ops {
                            f.instruction(op);
                        }
                    };
                    emit(&[I::Call(me), I::LocalSet(8)]);
                    for i in 0..4 {
                        emit(&[
                            I::LocalGet(i),
                            I::I64Const(255),
                            I::I64And,
                            I::I64Const(77),
                            I::I64Eq,
                            I::Call(assume),
                        ]);
                        for j in (0..i).chain([8]) {
                            emit(&[
                                I::LocalGet(i),
                                I::LocalGet(j),
                                I::Call(cmp),
                                I::I64Eqz,
                                I::I32Eqz,
                                I::Call(assume),
                            ]);
                        }
                    }
                    for i in 4..8 {
                        emit(&[
                            I::LocalGet(i),
                            I::I32Const(0),
                            I::I32GtU,
                            I::Call(assume),
                            I::LocalGet(i),
                            I::I64ExtendI32U,
                            I::I64Const(8),
                            I::I64Shl,
                            I::I64Const(11),
                            I::I64Or,
                            I::LocalSet(i + 5),
                        ]);
                    }
                    for (asset, seller, offer, due) in [(2, 0, 9, 12), (3, 1, 11, 10)] {
                        emit(&[
                            I::LocalGet(offer),
                            I::LocalGet(due),
                            I::I64GeU,
                            I::Call(assume),
                            I::LocalGet(asset),
                            I::LocalGet(seller),
                            I::LocalGet(offer),
                        ]);
                        if short && asset == 3 {
                            emit(&[I::I64Const(256), I::I64Sub]);
                        }
                        emit(&[I::Call(fund), I::Drop]);
                    }
                    for i in [0, 1, 2, 3, 9, 10, 11, 12] {
                        emit(&[I::LocalGet(i)]);
                    }
                    emit(&[I::Call(entries["swap"]), I::Drop]);
                    // Check the exact sequence accepted by the compiled token
                    // leg, including a zero refund. Totals alone admit reordered calls.
                    for (asset, seller, buyer, offer, due) in [(2, 0, 1, 9, 12), (3, 1, 0, 11, 10)]
                    {
                        for (n, (from, to)) in [(seller, 8), (8, buyer), (8, seller)]
                            .into_iter()
                            .enumerate()
                        {
                            let slot = I::I64Const((asset as i64 - 2) * 3 + n as i64);
                            emit(&[
                                slot.clone(),
                                I::Call(target),
                                I::LocalGet(asset),
                                I::I64Eq,
                                I::Call(assert),
                            ]);
                            for (k, arg) in [from, to, if n == 1 { due } else { offer }]
                                .into_iter()
                                .enumerate()
                            {
                                emit(&[
                                    slot.clone(),
                                    I::Call(args),
                                    I::I64Const(((k as i64) << 32) | 4),
                                    I::Call(get),
                                    I::LocalGet(arg),
                                ]);
                                if n == 2 && k == 2 {
                                    emit(&[
                                        I::LocalGet(due),
                                        I::I64Sub,
                                        I::I64Const(11),
                                        I::I64Add,
                                    ]);
                                }
                                emit(&[I::I64Eq, I::Call(assert)]);
                            }
                            emit(&[I::Call(step), I::Drop]);
                        }
                    }
                    emit(&[I::Call(failed), I::I64Const(short as i64), I::I64Eq]);
                    if witness {
                        emit(&[I::Call(assume), I::I32Const(0)]);
                    }
                    emit(&[I::Call(assert)]);
                    for (asset, seller, offer, due) in [(2, 0, 9, 12), (3, 1, 11, 10)] {
                        for account in [0, 1, 8] {
                            emit(&[I::LocalGet(asset), I::LocalGet(account), I::Call(balance)]);
                            if account == seller {
                                emit(&[I::LocalGet(offer)]);
                                if !short {
                                    emit(&[
                                        I::LocalGet(due),
                                        I::I64Sub,
                                        I::I64Const(11),
                                        I::I64Add,
                                    ]);
                                } else if asset == 3 {
                                    emit(&[I::I64Const(256), I::I64Sub]);
                                }
                            } else if account == 8 || short {
                                emit(&[I::I64Const(11)]);
                            } else {
                                emit(&[I::LocalGet(due)]);
                            }
                            emit(&[I::I64Eq, I::Call(assert)]);
                        }
                    }
                    emit(&[I::End]);
                    (name.into(), vec![I64, I64, I64, I64, I32, I32, I32, I32], f)
                })
                .collect()
        })
        .unwrap();
        prove_harness(&wasm, &["settled", "rolled_back"], &ProveOptions::default())
    };
    run(src, false).unwrap();
    let reach = run(src, true).unwrap_err();
    assert_refuted(&reach, &["settled", "rolled_back"], &[]);
    let mutant = src.replace("settle(token_b, b, a,", "settle(token_b, b, b,");
    let error = run(&mutant, false).unwrap_err();
    // Even when rollback masks the balance difference, the request trace
    // must expose the changed recipient in the attempted batch.
    assert_refuted(&error, &["settled", "rolled_back"], &[]);
}

const STORED_PRINCIPAL: &str = r#"contract Transfer {
    instance owner: Address
    pub fn assign(who: Address, keep: bool) {
        auth who
        if keep { write owner = who } else { delete owner }
    }
    spec {
        assign(who, keep) { ensures authorized(owner) }
        rule check(who: Address, keep: bool) {
            call assign(who, keep)
            assert authorized(owner)
        }
    }
}"#;

#[test]
fn stored_principal_requires_an_address_in_the_selected_state() {
    let after_delete = format!(
        r#"{STORED_PRINCIPAL}
        test "delete" {{
            mock auth
            assert assign(env::address(1), true) == unit
            assert assign(env::address(1), false) == unit
        }}"#
    );
    let error = soro::run_tests(&after_delete).unwrap_err();
    assert!(
        error.contains("violated ensures authorized(owner)"),
        "{error}"
    );
    soro::run_tests(&after_delete.replace("delete owner", "write owner = who")).unwrap();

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

#[test]
#[ignore = "requires Certora Prover"]
fn stored_permission_requires_a_present_address() {
    // A successful write witnesses both rules. Calling is_auth on the
    // missing address can lose the other path before the assertion runs.
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    prove(&STORED_PRINCIPAL.replace("delete owner", "write owner = who")).unwrap();
    let error = prove(STORED_PRINCIPAL).unwrap_err();
    assert_refuted(
        &error,
        &["__certora_method_assign", "__certora_rule_check"],
        &[],
    );
}

const CONDITIONAL_SPEC: &str = r#"contract Change {
    const EMPTY = 0
    instance n: u32
    pub fn invariant(result: u32) -> u32 {
        let before: u32 = read n ?? EMPTY
        write n = result
        return before
    }
    spec {
        invariant (read n ?? EMPTY >= 0)
        invariant(x) {
            ensures exists n
            ensures read n ?? EMPTY == x
            ensures result == if old(exists n) { old(read n ?? EMPTY) } else { EMPTY }
        }
        rule replace(x: u32) {
            let y = if x == EMPTY { 1 } else { x }
            call invariant(y)
            let last: u32 = call invariant(x)
            assert last == y && exists n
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
    let wrong = CONDITIONAL_SPEC.replace("old(exists n)", "!old(exists n)");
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
    let wrong = CONDITIONAL_SPEC.replace("old(exists n)", "!old(exists n)");
    assert_refuted(
        &prove(&wrong).unwrap_err(),
        &["__certora_method_invariant"],
        &[],
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn stored_record_permissions_survive_local_record_allocation() {
    let owner = r#"contract Owner {
        local struct Cache { owner: Address }
        struct Row { owner: Address }
        instance current: Row
        pub fn check_owner(other: Address) -> Address {
            let row = read current else trap
            let tmp = Cache(owner: row.owner)
            auth row.owner
            return tmp.owner
        }
        spec {
            check_owner(other) { ensures authorized(old(current.owner)) }
        }
    }"#;
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    prove(owner).unwrap();
    let wrong = owner.replace("auth row.owner", "auth other");
    // The direct path provides a success witness even if the prover
    // mistakenly loses the path through the temporary storage read.
    let branch = r#"contract Owner {
        local struct Cache { owner: Address }
        struct Row { owner: Address }
        temporary current: Row key ['Current']
        pub fn check_owner(other: Address, direct: bool) -> Address {
            if direct { auth other; return other }
            let row = read current else trap
            let tmp = Cache(owner: row.owner)
            auth row.owner
            return tmp.owner
        }
        spec {
            check_owner(other, direct) { ensures authorized(other) }
        }
    }"#;
    let explicit = branch.replace("auth row.owner", "unpack(row); auth row.owner");
    let stale = branch
        .replace(
            "temporary current: Row key ['Current']",
            "instance current: Row\n        instance state: [u32?]",
        )
        .replace("let row =", "write state = [none as u32?]; let row =");
    for src in [wrong.as_str(), branch, &explicit, &stale] {
        let err = prove(src).unwrap_err();
        assert_refuted(&err, &["__certora_method_check_owner"], &[]);
    }
}

#[test]
#[ignore = "requires Certora Prover"]
fn stored_permission_cannot_be_supplied_by_the_new_seller() {
    // The replacement has permission at return. A post-state projection
    // substituted for old(current.seller) would let this mutation pass.
    let original = include_str!("../examples/soroban-examples/single_offer/single_offer.soro");
    let update = "auth offer.seller\n        write current = Offer(";
    assert_eq!(original.matches(update).count(), 1);
    let source = original.replace(
        update,
        "auth offer.buy_token\n        write current = Offer(seller: offer.buy_token, ",
    );
    let bundle = soro::emit_certora(&source).unwrap();
    let err = prove_bundle(&bundle, &ProveOptions::default()).unwrap_err();
    assert_refuted(&err, &["__certora_method_updt_price"], &[]);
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
                "ensures authorized(token_a)",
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
        assert_refuted(&err, &[&format!("__certora_method_{method}")], &[]);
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
        view fn allowed() -> bool { return read ok ?? true }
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
        view fn blocked() -> bool { return read stop ?? false }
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
    let bad = upgrade.replace("auth admin", "");
    let out = verify(&bad);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    let (_, failure) = stderr
        .split_once("verification incomplete: Certora Prover reported rule failures:\n")
        .unwrap_or_else(|| panic!("{stderr}"));
    assert!(
        failure.lines().count() == 1
            && failure.starts_with(
                "  __certora_method_upgrade (upgrade) failed: expected SUCCESS, got FAIL ["
            )
            && failure.contains("ensures authorized(old(owner))"),
        "{stderr}"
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
        assert_eq!(
            output.status.code(),
            Some(if expected { 0 } else { 1 }),
            "{output:?}"
        );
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
    assert!(report.contains("ensures read_or(totals[user], 0) >= old(read_or(totals[user], 0))"));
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
    let stderr = verify(&broken_spec, &[], false);
    let (_, failure) = stderr
        .split_once("verification incomplete: Certora Prover reported rule failures:\n")
        .unwrap_or_else(|| panic!("{stderr}"));
    let mut lines = failure.lines();
    assert!(
        lines.next().is_some_and(|line| line.starts_with(
            "  __certora_method_increment (increment) failed: expected SUCCESS, got FAIL ["
        ))
            && lines.next().is_some_and(
                |line| line.starts_with("Arithmetic failures include definedness checks:")
            )
            && lines.next().is_none(),
        "{stderr}"
    );
    std::fs::remove_dir_all(root).unwrap();
}

const SCENARIO: &str = r#"contract Scenario {
    instance count: u32 key 'N'
    pub fn increment(by: u32) -> u32 {
        let next = (read count ?? 0) + by
        write count = next
        return next
    }
    spec {
        rule twice(x: u32) {
            assume x > 0
            let first = call increment(x)
            call increment(x)
            assert result == first + x && first == old(read count ?? 0) + x
        }
        rule possible(x: u32) {
            call increment(x)
            satisfy result == 42
        }
        rule overflow(x: u32) {
            assume read count ?? 0 == 4294967295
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
            let existed: bool = exists n[probe]
            let before: u32 = read n[probe] ?? x
            call put(k, if x == 0 { 7 } else { x - 1 })
            let seen: bool = exists n[probe]
            let after: u32 = read n[probe] ?? x
            let expected: u32 = if k == probe { result } else { before }
            assert after == expected && seen == (existed || k == probe)
        }
        rule snapshot(x: u32) {
            assume x < 100
            call put(x + 1, x)
            let saved: u32 = read n[x + 1] ?? 42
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
        POINTS.replace("exists n[probe]", "exists n[x]"),
        POINTS.replace("result + 1", "result + 2"),
        POINTS.replace("read n[x + 1] ?? 42", "read n[x + 1] ?? 43"),
    ] {
        assert_ne!(baseline.lines().last(), lock(&change).lines().last());
    }
    for bad in [
        POINTS.replace("let saved: u32", "let saved: i32"),
        POINTS.replace("{ 7 }", "{ true }"),
        POINTS.replace("{ 7 }", "{ 7i32 }"),
        POINTS.replace("exists n[probe]", "exists n[true]"),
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
    assert_refuted(
        &err,
        &["__certora_rule_frame", "__certora_rule_snapshot"],
        &[],
    );
    let (prefix, _) = POINTS.split_once("assume x < 100").unwrap();
    let invalid = format!(
        "{} assume x == 4294967295; call put(x + 1, x); rejects }}
          rule high(x: u32) {{ call put(x + 18446744073709551616, x); assert true }} }} }}",
        prefix.replace("{ 7 }", "{ x - 1 }")
    );
    let err = prove(&invalid).unwrap_err();
    assert_refuted(
        &err,
        &[
            "__certora_rule_frame",
            "__certora_rule_snapshot",
            "__certora_witness_snapshot",
            "__certora_rule_high",
            "__certora_witness_high",
        ],
        &[],
    );
}

#[test]
fn rule_limit_diagnostics_distinguish_deployment_and_wide_operands() {
    for (slot, reason) in [
        (
            "persistent key[i: u32]: u32 key ['K', i]",
            "requires unindexed storage",
        ),
        (r#"instance key: u32 key "k""#, "storage key shape"),
    ] {
        let src = format!(
            "contract C {{ {slot} init() {{}}
             spec {{ rule deploy() {{ call init(); assert true }} }} }}"
        );
        let err = soro::emit_certora(&src).unwrap_err();
        assert!(
            err.contains("rule deploy: call init") && err.contains(reason),
            "{err}"
        );
    }
    let source = |steps: &str| {
        format!(
            "contract Wide {{
            persistent n[k: u128]: bool key k
            pub fn get() -> u128 {{ return 1u128 }}
            pub fn take(x: u128) {{}}
            spec {{ rule check() {{ {steps} }} }}
        }}"
        )
    };
    for steps in [
        "call take(1); assert true",
        "call get(); assert result == 1",
        "let x = call get(); assume x > 0; assert true",
        "let p = exists n[1]; call get(); assert p",
    ] {
        let error = soro::emit_certora(&source(steps)).unwrap_err();
        assert!(
            error.contains("rule check:") && error.contains("use host tests for u128"),
            "{error}"
        );
    }
    // A raw forwarding step does not decode or construct a wide integer.
    for steps in [
        "let x = call get(); call take(x); assert true",
        "call get(); call take(result); assert true",
        "let x = call get(); let p = exists n[x]; call take(x); assert p",
    ] {
        soro::emit_certora(&source(steps)).unwrap();
    }
}

const FORWARDED_SLOT: &str = r#"contract Store {
    instance slot: MuxedAddress
    pub fn set(x: MuxedAddress) { write slot = x }
    spec {
        rule observe(x: MuxedAddress, other: MuxedAddress) {
            let input = wasm_low(x)
            call set(x)
            let after = read slot ?? other
            let stored = wasm_low(after)
            call set(after)
            assert input == stored
        }
        rule fresh(x: MuxedAddress) {
            assume exists slot
            let before = read slot ?? x
            let addr = wasm_low(before)
            assume addr == 78
            call set(before)
            let after = read slot ?? x
            let stored = wasm_low(after)
            satisfy stored == 78
        }
    }
}"#;

#[test]
fn rule_storage_can_forward_opaque_values_before_and_after_calls() {
    for (ty, tag) in [
        ("Bytes", 72),
        ("Bytes32", 72),
        ("String", 73),
        ("Symbol", 14),
        ("Symbol", 74),
        ("Address", 77),
        ("MuxedAddress", 77),
        ("MuxedAddress", 78),
    ] {
        let source = FORWARDED_SLOT
            .replace("MuxedAddress", ty)
            .replace("78", &tag.to_string());
        let bundle = soro::emit_certora(&source).unwrap();
        wasmparser::Validator::new()
            .validate_all(bundle.wasm())
            .unwrap();
    }
}

#[test]
#[ignore = "requires Certora Prover"]
fn stored_muxed_addresses_accept_both_wire_tags() {
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    for tag in ["77", "78"] {
        let result = prove(&FORWARDED_SLOT.replace("78", tag)).unwrap();
        assert_eq!(result.results["__certora_witness_fresh"], "SUCCESS");
        assert_eq!(result.results["__certora_rule_observe"], "SUCCESS");
    }
    let error = prove(&FORWARDED_SLOT.replace("write slot = x", "delete slot")).unwrap_err();
    assert_refuted(&error, &["__certora_rule_observe"], &[]);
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
    assert!(
        soro::compile(ambiguous)
            .unwrap_err()
            .contains("`init` is reserved")
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn pre_call_storage_is_typed_after_bindings_and_in_branches() {
    let source = r#"contract Ledger {
        persistent balances[id: u32]: u32 key ['B', id]
        pub fn reset(id: u32) { write balances[id] = 0 }
        spec {
            rule reset_nonzero() {
                let k = symbolic<u32>()
                assume read balances[k] ?? 0 > 0
                call reset(k)
                assert read balances[k] ?? 0 == 0
            }
            rule choose(k: u32) {
                if read balances[k] ?? 0 > 0 {
                    call reset(k)
                    assert read balances[k] ?? 0 == 0
                } else {
                    call reset(k)
                    assert exists balances[k]
                }
            }
        }
    }"#;
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    let results = prove(source).unwrap().results;
    for name in ["reset_nonzero", "choose__then", "choose__else"] {
        for kind in ["rule", "witness"] {
            assert_eq!(results[&format!("__certora_{kind}_{name}")], "SUCCESS");
        }
    }
    let err =
        prove(&source.replace("write balances[id] = 0", "write balances[id] = 1")).unwrap_err();
    assert_refuted(
        &err,
        &[
            "__certora_rule_reset_nonzero",
            "__certora_rule_choose__then",
        ],
        &[],
    );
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
    assert_refuted(&err, &["__certora_rule_must_be_true"], &[]);
}

const BRANCHES: &str = r#"contract Branches {
    pub fn echo(x: u32) -> u32 { return x }
    pub fn positive(x: u32) -> u32 {
        check x > 0 else trap
        return x
    }
    spec {
        rule choose(x: u32) {
            let first = call echo(x)
            let amount = symbolic<u32>()
            assume amount <= first
            if amount > 0 {
                let y = call positive(amount)
                let tag = wasm_low(y)
                let value = wasm_high(y)
                assert tag == 4 && value == amount && value <= first
            } else {
                call positive(amount)
                rejects
            }
        }
    }
}"#;

const OBJECTS: &str = r#"contract Objects {
    pub fn size(b: Bytes32, m: [Any: Any]) -> u32 {
        return m.length
    }
    spec {
        rule fresh_objects() {
            let b = symbolic<Bytes32>()
            let m = symbolic<[Any: Any]>()
            call size(b, m)
            satisfy result == 0
        }
    }
}"#;

#[test]
fn symbolic_object_types_match_host_imports_and_lock_spelling() {
    let source = Source::new(OBJECTS, Path::new("."));
    let (bundle, guarantees) = source.emit_certora_with_guarantees().unwrap();
    let lock = guarantees.render_lock();
    assert!(lock.contains("let b = symbolic<Bytes32>(); let m = symbolic<[Any: Any]>();"));
    let imports = wasmparser::Parser::new(0)
        .parse_all(bundle.wasm())
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::ImportSection(section) => Some(section),
            _ => None,
        })
        .unwrap()
        .into_imports()
        .map(|import| import.unwrap().name)
        .filter(|name| name.starts_with("CVT_nondet_"))
        .collect::<Vec<_>>();
    assert_eq!(imports, ["CVT_nondet_bytes_n_32", "CVT_nondet_map"]);
    for other in ["[Any: u32]", "[u32: Any]", "[Any: [Any: Any]]"] {
        let src = OBJECTS.replace("[Any: Any]", other);
        soro::compile(&src).unwrap();
        let err = soro::emit_certora(&src).unwrap_err();
        assert!(err.contains("unsupported symbolic input type"), "{err}");
    }
}

#[test]
#[ignore = "requires Certora Prover"]
fn symbolic_objects_use_sunbeam_allocations() {
    let b = soro::emit_certora(OBJECTS).unwrap();
    let report = prove_bundle(&b, &ProveOptions::default()).unwrap();
    assert_eq!(report.results["__certora_witness_fresh_objects"], "SUCCESS");
}

#[test]
fn rule_paths_have_independent_witnesses_and_lexical_bindings() {
    for source in [BRANCHES, OBJECTS] {
        let formatted = soro::format_source(source).unwrap();
        let lock = |text: &str| {
            Source::new(text, Path::new("."))
                .guarantees()
                .unwrap()
                .render_lock()
        };
        assert_eq!(lock(source), lock(&formatted));
        let baseline = lock(source);
        let (formal, runtime) = baseline.split_once("\nrequirements {").unwrap();
        assert!(!formal.contains("on_failure rollback"));
        assert!(runtime.contains("runtime *: on_failure rollback"));
    }
    let plain = format!("{} }}", BRANCHES.split_once("spec {").unwrap().0);
    assert_eq!(
        soro::compile(BRANCHES).unwrap(),
        soro::compile(&plain).unwrap()
    );
    let b = soro::emit_certora(BRANCHES).unwrap();
    for path in ["then", "else"] {
        for kind in ["rule", "witness"] {
            assert!(
                b.rules()
                    .iter()
                    .any(|r| r.name == format!("__certora_{kind}_choose__{path}"))
            );
        }
    }
    for bad in [
        BRANCHES.replace("amount <= first", "old(amount) <= first"),
        BRANCHES.replace("symbolic<u32>", "symbolic<u256>"),
        BRANCHES.replace(
            "rule choose",
            "rule choose__then() { call echo(0); assert true }\nrule choose",
        ),
        BRANCHES.replace("let amount", "let first"),
        BRANCHES.replace(
            "positive(amount)\n                rejects",
            "positive(y)\n                rejects",
        ),
        BRANCHES.replace("wasm_low(y)", "wasm_low(missing)"),
        BRANCHES.replace("amount <= first", "amount <= true"),
        BRANCHES.replace("symbolic<u32>", "symbolic<bool>"),
        BRANCHES.replace("let tag =", "let tag: bool ="),
    ] {
        assert!(soro::compile(&bad).is_err(), "{bad}");
    }
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn prove_rule_paths_and_reject_unreachable_or_incorrect_branches() {
    let prove = |s: &str| prove_bundle(&soro::emit_certora(s).unwrap(), &ProveOptions::default());
    let results = prove(BRANCHES).unwrap().results;
    for path in ["then", "else"] {
        for kind in ["rule", "witness"] {
            assert_eq!(
                results[&format!("__certora_{kind}_choose__{path}")],
                "SUCCESS"
            );
        }
    }
    for (change, expected) in [
        (
            BRANCHES.replace("tag == 4", "tag == 5"),
            &["__certora_rule_choose__then"][..],
        ),
        (
            BRANCHES.replace("amount <= first", "amount > 0"),
            &[
                "__certora_rule_choose__then",
                "__certora_witness_choose__else",
            ][..],
        ),
        (
            BRANCHES.replace(
                "call positive(amount)\n                rejects",
                "call echo(amount)\n                rejects",
            ),
            &["__certora_rule_choose__else"][..],
        ),
    ] {
        let error = prove(&change).unwrap_err();
        assert_refuted(&error, expected, &[]);
    }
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
    assert_refuted(
        &err,
        &[
            "__certora_rule_twice",
            "__certora_witness_possible",
            "__certora_rule_overflow",
        ],
        &[],
    );
    let err = prove(&SCENARIO.replace("x > 0", "x < 0")).unwrap_err();
    assert_refuted(
        &err,
        &["__certora_witness_twice", "__certora_witness_overflow"],
        &[],
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn deployment_rules_and_raw_sunbeam_harnesses() {
    let src = r#"contract Deploy {
    instance n: u32 key 'N'
    init(x: u32) { write n = x }
    pub fn get() -> u32 { return read n ?? 0 }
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
            assert_refuted(&result.unwrap_err(), &["raw_identity"], &[]);
        }
    }
}

#[test]
fn unused_permission_is_not_an_auth_request() {
    let src = "contract NoAuth { pub fn f(a: Address) -> bool { return true } spec { f(a) { ensures !authorized(a) } } }";
    soro::compile(src).unwrap();
    let b = soro::emit_certora(src).unwrap();
    assert!(b.rules().iter().any(|r| r.kind == RuleKind::Method));
}

#[test]
fn principal_selection_can_depend_on_another_request() {
    let permission = "authorized(if authorized(b) { a } else { b })";
    for claim in [
        format!("f(a, b) {{ ensures {permission} }}"),
        format!("rule check(a: Address, b: Address) {{ call f(a, b); assert {permission} }}"),
    ] {
        let source = format!(
            "contract C {{
                pub fn f(a: Address, b: Address) {{ auth a }}
                spec {{ {claim} }}
            }}"
        );
        soro::compile(&source).unwrap();
        soro::emit_certora(&source).unwrap();
    }
}

#[test]
#[ignore = "requires SORO_CERTORA_JAR and Certora solver tools on PATH"]
fn invariant_bounds_apply_even_while_a_field_is_hidden() {
    // hide() establishes a state which show() would otherwise exclude from
    // its induction hypothesis. The range must hold after initialization too.
    for (entry, rule) in [
        ("pub fn hide()", "__certora_inv_0_step_hide"),
        ("init()", "__certora_inv_0_init"),
    ] {
        let source = format!(
            "contract Hidden {{
                instance active: bool
                instance n: i128
                {entry} {{ write active = false; write n = 281474976710657i128 }}
                pub fn show() {{ write active = true }}
                spec {{
                    show() {{ ensures true }}
                    invariant if read active ?? false {{
                        (read n ?? 0) <= 281474976710656
                    }} else {{ true }}
                }}
            }}"
        );
        let check = |src: &str| {
            let (bundle, _) = Source::new(src, Path::new("."))
                .certora_domain(true)
                .unwrap();
            prove_bundle(&bundle, &ProveOptions::default())
        };
        let disjunction = source
            .replace("if read active ?? false {", "!(read active ?? false) ||")
            .replace("} else { true }", "");
        for invariant in [source, disjunction] {
            let error = check(&invariant).unwrap_err();
            assert_refuted(&error, &[rule], &[]);
            check(&invariant.replace("281474976710657", "281474976710656")).unwrap();
        }
    }
}

#[test]
fn constructor_freshness_respects_literal_key_limits() {
    let numbers = i128_storage_limits()
        .into_iter()
        .map(|(n, full, bounded)| ("i128", format!("{n}i128"), full, bounded));
    for (ty, key, full, bounded) in numbers.chain([
        ("Symbol", "'Open'".into(), true, true),
        ("Symbol", "'123456789'".into(), true, true),
        ("Symbol", "'1234567890'".into(), false, false),
    ]) {
        let src = format!(
            "contract Init {{
            persistent gates[id: {ty}]: u32 key ['G', id]
            instance n: u32
            init() {{ let k = {key}; write n = read gates[k] ?? 0 }}
            pub fn get() -> u32 {{ return read n ?? 0 }}
            spec {{ invariant read n ?? 0 >= 0 }}
        }}"
        );
        for (mode, supported) in [(false, full), (true, bounded)] {
            let (bundle, _) = Source::new(&src, Path::new("."))
                .certora_domain(mode)
                .unwrap();
            for name in ["__certora_inv_0_init", "__certora_inv_0_init_reach"] {
                assert_eq!(
                    bundle.rules().iter().any(|r| r.name == name),
                    supported,
                    "{key}, bounded={mode}"
                );
            }
            assert_eq!(bundle.skipped().iter().any(|s| s.required), !supported);
        }
    }
}

#[test]
fn constructor_freshness_uses_only_in_scope_aliases() {
    let source = |body: &str| {
        format!(
            r#"contract ScopedInit {{
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        view fn load(slot: u32) -> u32 {{ return read gates[slot] else trap }}
        init(k: u32) {{ {body} }}
        pub view fn value() -> u32 {{ return read n ?? 0 }}
        spec {{ invariant read n ?? 0 >= 0 }}
    }}"#
        )
    };
    for body in [
        "if false { let x = k }; write n = (let x = k + 1; read gates[x] else trap)",
        "if k == 0 { let x = k } else { write n = (let x = k + 1; load(x)) }",
        "if false {} else { let x = k }; write n = (let x = k + 1; load(x))",
    ] {
        let bundle = soro::emit_certora(&source(body)).unwrap();
        assert!(
            !bundle
                .rules()
                .iter()
                .any(|r| r.name.starts_with("__certora_inv_0_init")),
            "{body}"
        );
        assert!(
            bundle.skipped().iter().any(|s| s.required
                && s.id.method == "*"
                && s.reason
                    == "partial invariant preservation only; uncovered entries: __constructor"),
            "{body}: {:?}",
            bundle.skipped()
        );
    }
    let nested = source(
        "let outer = k
         if k > 0 {
             let x = outer
             if k == 1 { write n = load(x) }
         } else {
             let x = outer
             write n = read gates[x] else trap
         }",
    );
    let bundle = soro::emit_certora(&nested).unwrap();
    for name in ["__certora_inv_0_init", "__certora_inv_0_init_reach"] {
        assert!(
            bundle.rules().iter().any(|r| r.name == name),
            "{name}: {:?}",
            bundle.skipped()
        );
    }
}

#[test]
fn constructor_freshness_follows_callbacks_after_pruning() {
    let source = r#"contract InitLoop {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        view fn unused() -> u32 { return 0 }
        view fn step(acc: u32, i: u32) -> u32 {
            let key = i
            return read gates[key] ?? acc
        }
        init(k: u32) { write n = repeat(2, k, step) }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
    }"#;
    let dynamic = soro::emit_certora(source).unwrap();
    assert!(dynamic.skipped().iter().any(|s| s.required
        && s.reason == "partial invariant preservation only; uncovered entries: __constructor"));
    let fixed = soro::emit_certora(&source.replace("key = i", "key = 7")).unwrap();
    for name in ["__certora_inv_0_init", "__certora_inv_0_init_reach"] {
        assert!(!dynamic.rules().iter().any(|r| r.name == name));
        assert!(
            fixed.rules().iter().any(|r| r.name == name),
            "{name}: {:?}",
            fixed.skipped()
        );
    }
}

#[test]
fn constructor_computed_storage_reads_fail_closed() {
    let computed = r#"contract ComputedInit {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        init(k: u32) { let v = read gates[k + 1] else trap; write n = v }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
    }"#;
    let b = soro::emit_certora(computed).unwrap();
    assert!(!b.rules().iter().any(|r| r.name == "__certora_inv_0_init"));
    assert!(b.skipped().iter().any(|s| s.required));
    let err = prove_bundle(&b, &ProveOptions::default()).unwrap_err();
    assert!(
        err.mismatches.is_empty()
            && err
                .to_string()
                .contains("required specification claims are not supported"),
        "{err}"
    );

    // The constructor witness must account for reads on every path.
    let nested = computed.replace(
        "let v = read gates[k + 1] else trap; write n = v",
        "if k == 0 { write n = 0 } else { if k > 1 { write n = read gates[k + 1] else trap } }",
    );
    let b = soro::emit_certora(&nested).unwrap();
    assert!(!b.rules().iter().any(|r| r.name == "__certora_inv_0_init"));
    assert!(b.skipped().iter().any(|s| s.required));

    let resolvable = r#"contract ResolvableInit {
        persistent gates[account: Address]: u32 key ['G', account]
        instance n: u32 key 'N'
        init(a: Address) { check read gates[a] ?? 0 > 0 else trap; write n = 1 }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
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
        view fn load(slot: u32) -> u32 { return read gates[slot] else trap }
        init(k: u32) { let alias = k; write n = load(alias) }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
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
        init(k: u32) { let v = read gates[k] else trap; write n = v }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
    }"#;
    let err = prove_bundle(
        &soro::emit_certora(invariant_only).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    assert_refuted(&err, &[], &["__certora_inv_0_init_reach"]);

    let with_method_claim = r#"contract ImpossibleMethod {
        persistent gates[account: Address]: u32 key ['G', account]
        instance n: u32 key 'N'
        init(a: Address) { check read gates[a] ?? 0 > 0 else trap; write n = 1 }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
    }"#;
    let err = prove_bundle(
        &soro::emit_certora(with_method_claim).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    assert_refuted(
        &err,
        &[],
        &[
            "__certora_reach___constructor",
            "__certora_inv_0_init_reach",
        ],
    );
    let literal_helper = r#"contract ImpossibleLiteral {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        view fn load(slot: u32) -> u32 { return read gates[slot] else trap }
        init() { let slot = 0; write n = load(slot) }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
    }"#;
    let symbol = literal_helper
        .replace("id: u32", "id: Symbol")
        .replace("slot: u32", "slot: Symbol")
        .replace("slot = 0", "slot = 'Open'");
    for source in [literal_helper, &symbol] {
        let err = prove_bundle(
            &soro::emit_certora(source).unwrap(),
            &ProveOptions::default(),
        )
        .unwrap_err();
        assert_refuted(&err, &[], &["__certora_inv_0_init_reach"]);
    }

    let write_then_read = r#"contract FreshWrite {
        persistent gates[id: u32]: u32 key ['G', id]
        instance n: u32 key 'N'
        init(k: u32, v: u32) { write gates[k] = v; write n = read gates[k] else trap }
        pub view fn value() -> u32 { return read n ?? 0 }
        spec { invariant read n ?? 0 >= 0 }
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
    assert!(stdout.contains("4/4 formal claims proven"), "{stdout}");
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
    assert_eq!(checked_count, 4, "{claims:?}");
    let rollback = claims
        .iter()
        .find(|r| r["claim"] == "on_failure rollback")
        .unwrap();
    assert_eq!(rollback["observations"].as_u64().unwrap(), 0, "{rollback}");
    assert_eq!(rollback["host"], "not observed", "{rollback}");
    assert_eq!(rollback["proof"], "not applicable", "{rollback}");
    assert_eq!(rollback["channel"], "runtime");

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
    assert_eq!(rollback["proof"], "not applicable", "{rollback}");
    assert_eq!(rollback["channel"], "runtime");

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn certora_tracks_whether_i128_is_bounded() {
    let i128 = soro::emit_certora(
        r#"contract Bounded {
            pub fn f(x: i128) -> i128 { return x }
            spec { f(x) { ensures result == x } }
        }"#,
    )
    .unwrap();
    assert!(!i128.bounded_i128());
    assert!(i128.full_width_i128());
    assert!(i128.lock_metadata().assumptions.contains("full i128"));
    let u32 = soro::emit_certora("contract Wide { pub fn f(x: u32) -> u32 { return x } }").unwrap();
    assert!(!u32.bounded_i128());
    assert!(!u32.full_width_i128());
    assert!(soro::verification::help().contains("--bounded-i128"));
}
