//! Optional executable parity. Run with Lean 4.36 on PATH and --ignored.
use soroban_sdk::{
    Address, Env, IntoVal, Symbol,
    testutils::{Address as _, Events as _},
    token,
};
use std::{
    io::Write,
    process::{Command, Stdio},
};

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn execution_checks_decoded_code_and_both_source_tables() {
    let root = std::env::temp_dir().join(format!("soro-execution-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let counter = include_str!("../examples/counter/counter.soro");
    let child = include_str!("../examples/deployer/contract.soro");
    let artifact = root.join("counter.wasm");
    let output = root.join("counter.lean");
    let bytes = soro::compile(counter).unwrap();
    std::fs::write(&artifact, &bytes).unwrap();
    assert!(
        Command::new("python3")
            .args([
                "-B",
                "lean/execution.py",
                "--soro",
                env!("CARGO_BIN_EXE_soro"),
                "--out"
            ])
            .arg(&output)
            .arg(&artifact)
            .status()
            .unwrap()
            .success()
    );
    let proof = std::fs::read_to_string(output).unwrap();
    std::fs::remove_dir_all(root).unwrap();
    let changed = soro::compile(&counter.replace("threshold: 50", "threshold: 51")).unwrap();
    assert_ne!(changed, bytes);
    reject_proof(&proof.replace(&format!("{bytes:?}"), &format!("{changed:?}")));
    for (src, other) in [
        (counter, counter.replace("+ 1", "+ 2")),
        (
            child,
            child.replace("write stored = value", "write stored = 0"),
        ),
        (
            child,
            child.replace("require stored else trap", "read_or(stored, 0)"),
        ),
    ] {
        let table = |s: &str| {
            soro::Source::new(s, std::path::Path::new("."))
                .emit_checked_ir()
                .unwrap()
        };
        let original = table(src);
        assert_eq!(proof.matches(&original).count(), 1);
        let changed = table(&other);
        assert_ne!(original, changed);
        reject_proof(&proof.replace(&original, &changed));
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn child_execution_rejects_changed_getter() {
    let child = include_str!("../examples/deployer/contract.soro");
    let changed = child.replace("require stored else trap", "read_or(stored, 0)");
    let bytes = soro::compile(child).unwrap();
    let altered = soro::compile(&changed).unwrap();
    assert_ne!(bytes, altered);
    let root = std::env::temp_dir().join(format!("soro-child-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let wasm = root.join("child.wasm");
    let proof = root.join("child.lean");
    std::fs::write(&wasm, &bytes).unwrap();
    let status = Command::new("python3")
        .args([
            "-B",
            "lean/execution.py",
            "--child",
            "--soro",
            env!("CARGO_BIN_EXE_soro"),
            "--out",
        ])
        .arg(&proof)
        .arg(wasm)
        .status()
        .unwrap();
    assert!(status.success());
    let text = std::fs::read_to_string(proof).unwrap();
    std::fs::remove_dir_all(root).unwrap();
    assert_eq!(text.matches(&format!("{bytes:?}")).count(), 1);
    reject_proof(&text.replace(&format!("{bytes:?}"), &format!("{altered:?}")));
}

#[test]
#[ignore = "requires Lean 4"]
fn account_composition_rejects_swapped_verification_arguments() {
    reject_composition_change(
        "examples/simple_account/simple_account.soro",
        "lean/composition.py",
        "--account",
        "require owner else trap, signature_payload",
        "signature_payload, require owner else trap",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn ml_dsa_composition_rejects_payload_as_context() {
    reject_composition_change(
        "examples/ml_dsa_account/ml_dsa_account.soro",
        "lean/composition.py",
        "--ml-dsa",
        "empty_bytes()",
        "bytes(signature_payload)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn lifetime_composition_rejects_changed_durability() {
    reject_composition_change(
        "examples/ttl/ttl.soro",
        "lean/execution.py",
        "--ttl",
        "extend durable(",
        "extend transient(",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn local_call_composition_rejects_changed_helper() {
    reject_composition_change(
        "examples/math/math.soro",
        "lean/execution.py",
        "--math",
        "n * 2",
        "n * 3",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn flag_composition_rejects_inverted_default() {
    reject_composition_change(
        "examples/pause/pause.soro",
        "lean/execution.py",
        "--pause",
        "read_or(flag, false)",
        "read_or(flag, true)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn dispatch_composition_rejects_changed_method_in_memory() {
    reject_composition_change(
        "examples/deep_contract_auth/b.soro",
        "lean/execution.py",
        "--dispatch",
        "authorized_fn_c",
        "authorized_fn_d",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn memory_composition_rejects_changed_literals() {
    for (source, flag) in [
        ("examples/hello_world/hello_world.soro", "--hello"),
        ("examples/logging/logging.soro", "--logging"),
    ] {
        reject_composition_change(source, "lean/execution.py", flag, "\"Hello", "\"Hallo");
    }
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn word_dispatch_preserves_argument_order() {
    reject_composition_change(
        "examples/cross_contract/contract_b.soro",
        "lean/execution.py",
        "--word-dispatch",
        ".add(x, y)",
        ".add(y, x)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn upgrade_composition_requires_authorization_before_install() {
    reject_composition_change(
        "examples/upgrade/old_contract.soro",
        "lean/execution.py",
        "--owner",
        "auth admin\n        host::upgrade(new_wasm_hash)",
        "host::upgrade(new_wasm_hash)\n        auth admin",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn migration_composition_preserves_existing_successor() {
    reject_composition_change(
        "examples/upgrade/new_contract.soro",
        "lean/execution.py",
        "--migration",
        "read_or(next_owner, admin)",
        "read_or(owner, admin)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn indexed_composition_preserves_missing_default() {
    reject_composition_change(
        "examples/tallies/tallies.soro",
        "lean/execution.py",
        "--indexed",
        "read_or(totals[user], 0)",
        "read_or(totals[user], 1)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn guarded_increment_preserves_child_method() {
    reject_composition_change(
        "examples/increment_with_pause/increment_with_pause.soro",
        "lean/execution.py",
        "--guarded",
        "paused()",
        "halted()",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn parity_composition_preserves_even_branch() {
    reject_composition_change(
        "examples/alloc/alloc.soro",
        "lean/execution.py",
        "--parity",
        "count - 1",
        "count - 2",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn byte_sum_preserves_second_operand() {
    reject_composition_change(
        "examples/eth_abi/eth_abi.soro",
        "lean/execution.py",
        "--byte-sum",
        "wrapping_add(b, c)",
        "wrapping_add(b, b)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn pair_preserves_last_increment_field() {
    reject_composition_change(
        "examples/custom_types/custom_types.soro",
        "lean/execution.py",
        "--pair",
        "last_incr: incr",
        "last_incr: next",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn deployment_preserves_hash_and_salt_order() {
    reject_composition_change(
        "examples/deployer/deployer.soro",
        "lean/execution.py",
        "--deploy",
        "host::deploy(wasm_hash, salt, constructor_args)",
        "host::deploy(salt, wasm_hash, constructor_args)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn scoped_grant_preserves_nested_destination() {
    reject_composition_change(
        "examples/deep_contract_auth/a.soro",
        "lean/execution.py",
        "--scoped",
        "contract: contract_c_address",
        "contract: contract_b_address",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn upgrader_migrates_the_upgraded_target() {
    reject_composition_change(
        "examples/openzeppelin/upgradeable/upgrader.soro",
        "lean/execution.py",
        "--upgrader",
        "invoke(contract_address, 'migrate', migration_data)",
        "invoke(operator, 'migrate', migration_data)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn indexed_record_renews_the_written_key() {
    reject_composition_change(
        "examples/records/records.soro",
        "lean/execution.py",
        "--records",
        "extend entries[id]",
        "extend entries[amount]",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn key_fold_composition_preserves_signed_payload() {
    reject_composition_change(
        "examples/openzeppelin/multisig_smart_account/ed25519_verifier.soro",
        "lean/execution.py",
        "--key-fold",
        "key_data, signature_payload, sig_data",
        "key_data, bytes(key_data), sig_data",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn signer_membership_uses_the_verification_key() {
    reject_composition_change(
        "examples/multisig_1_of_n_account/multisig_1_of_n_account.soro",
        "lean/execution.py",
        "--signers",
        "keys[signature.public_key]",
        "keys[signature_payload]",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn modular_account_validates_all_members_before_delegating() {
    reject_composition_change(
        "examples/modular_account/modular_account.soro",
        "lean/execution.py",
        "--delegates",
        "unit, verify)\n        _ = fold(signers, verified, delegate)",
        "unit, delegate)\n        _ = fold(signers, verified, verify)",
    );
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn settlement_refunds_the_seller() {
    reject_composition_change(
        "examples/swap/swap.soro",
        "lean/execution.py",
        "--swap",
        "self, seller, offered - due",
        "self, buyer, offered - due",
    );
}

fn reject_composition_change(source: &str, script: &str, flag: &str, from: &str, to: &str) {
    let src = std::fs::read_to_string(source).unwrap();
    let other = src.replace(from, to);
    let project = |text: &str| {
        soro::Source::new(text, std::path::Path::new("."))
            .emit_checked_ir()
            .unwrap()
    };
    let table = project(&src);
    let altered = project(&other);
    assert_ne!(table, altered);
    let root = std::env::temp_dir().join(format!("soro{flag}-{}", std::process::id()));
    std::fs::create_dir(&root).unwrap();
    let wasm = root.join("account.wasm");
    let output = root.join("account.lean");
    let bytes = soro::compile(&src).unwrap();
    std::fs::write(&wasm, &bytes).unwrap();
    assert!(
        Command::new("python3")
            .args(["-B", script, "--soro", env!("CARGO_BIN_EXE_soro"), flag])
            .arg(&wasm)
            .arg("--out")
            .arg(&output)
            .status()
            .unwrap()
            .success()
    );
    let proof = std::fs::read_to_string(output).unwrap();
    std::fs::remove_dir_all(root).unwrap();
    assert_eq!(proof.matches(&table).count(), 1);
    reject_proof(&proof.replace(&table, &altered));
    let changed = soro::compile(&other).unwrap();
    assert_ne!(changed, bytes);
    assert_eq!(proof.matches(&format!("{bytes:?}")).count(), 1);
    reject_proof(&proof.replace(&format!("{bytes:?}"), &format!("{changed:?}")));
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_exports_reject_rebound_migration_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/upgradeable/lazy_v2.soro");
    let dir = std::path::Path::new("examples/openzeppelin/upgradeable");
    let extra = text.replace(
        "pub fn upgrade",
        "pub fn sibling() -> u32 { return 1 }\n    pub fn upgrade",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );

    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // Reverse only the migration condition, retaining a valid, uploadable
    // module and the exact interface. Rebind both witnesses to the new bytes.
    let mut changed = bytes.clone();
    let branch = [
        5, 66, 132, 128, 128, 128, 16, 11, 66, 132, 128, 128, 128, 16, 81,
    ];
    let pos = changed
        .windows(branch.len())
        .position(|w| w == branch)
        .unwrap();
    changed[pos + branch.len() - 1] = 82;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_policy_rejects_rebound_seed_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/confidential/allowlist_policy.soro");
    let dir = std::path::Path::new("examples/openzeppelin/confidential");
    let extra = text.replace(
        "fn authorize",
        "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // Skip the singleton role by testing index <= length instead of >=.
    let guard = [32, 5, 32, 6, 90, 13, 1, 32, 4, 32, 3, 32, 5];
    let mut changed = bytes.clone();
    let pos = changed
        .windows(guard.len())
        .position(|w| w == guard)
        .unwrap();
    changed[pos + 4] = 88;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_auditor_rejects_rebound_rotation_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/confidential/auditor.soro");
    let dir = std::path::Path::new("examples/openzeppelin/confidential");
    let extra = text.replace(
        "fn authorize",
        "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // Publish the new point in place of the old one. Both have type Bytes64.
    let field = [32, 5, 16, 14, 66, 142];
    let mut changed = bytes.clone();
    let pos = changed
        .windows(field.len())
        .position(|w| w == field)
        .unwrap();
    changed[pos + 1] = 1;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_transfer_allow_rejects_rebound_recipient_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/rwa/compliance_transfer_allow.soro");
    let dir = std::path::Path::new("examples/openzeppelin/rwa");
    let extra = text.replace(
        "fn authorize",
        "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // A second sender probe type-checks but loses the recipient's renewal.
    let probes = [32, 0, 32, 1, 16, 27, 33, 3, 32, 0, 32, 2, 16, 27];
    let mut changed = bytes.clone();
    let pos = changed
        .windows(probes.len())
        .position(|w| w == probes)
        .unwrap();
    changed[pos + 11] = 1;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_asset_rejects_rebound_operator_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/sac_admin_wrapper/sac_admin_wrapper.soro");
    let dir = std::path::Path::new("examples/openzeppelin/sac_admin_wrapper");
    let extra = text.replace(
        "fn manager_auth",
        "pub fn sibling() -> u32 { return 1 }\n    fn manager_auth",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // Keep the admin check and call intact but send the operator instead of new_admin.
    let call = [
        66, 142, 230, 174, 185, 234, 140, 228, 213, 56, 16, 0, 32, 0, 16, 1, 16, 7,
    ];
    let mut changed = bytes.clone();
    let pos = changed.windows(call.len()).position(|w| w == call).unwrap();
    changed[pos + 13] = 1;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_supply_rejects_rebound_unsigned_comparison_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/rwa/compliance_supply_limit.soro");
    let dir = std::path::Path::new("examples/openzeppelin/rwa");
    let extra = text.replace(
        "fn authorize",
        "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
    );
    let unsupported = soro::Source::new(&extra, dir);
    assert!(
        soro::verification::compile_certified(&unsupported, 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // A negative obj_cmp result must pass the limit check, not fail as a large u64.
    let comparison = [32, 9, 32, 10, 16, 8, 66, 0, 87];
    let mut changed = bytes.clone();
    let pos = changed
        .windows(comparison.len())
        .position(|w| w == comparison)
        .unwrap();
    changed[pos + 8] = 88;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_balance_rejects_rebound_identity_branch_and_unproved_siblings() {
    let text = include_str!("../examples/openzeppelin/rwa/compliance_max_balance.soro");
    let dir = std::path::Path::new("examples/openzeppelin/rwa");
    let extra = text.replace(
        "fn authorize",
        "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
    );
    assert!(
        soro::verification::compile_certified(&soro::Source::new(&extra, dir), 30)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
    let source = soro::Source::new(text, dir);
    let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    // Invert the same-identity skip while preserving the ABI and all call targets.
    let branch = [34, 14, 32, 9, 16, 8, 66, 0, 82, 4, 64];
    let pos = bytes
        .windows(branch.len())
        .position(|w| w == branch)
        .unwrap();
    let mut changed = bytes.clone();
    changed[pos + 8] = 81;
    reject_rebound(&source, bytes, proof, changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn complete_country_rejects_rebound_policy_and_unproved_siblings() {
    let dir = std::path::Path::new("examples/openzeppelin/rwa");
    for (text, flag) in [
        (
            include_str!("../examples/openzeppelin/rwa/compliance_country_allow.soro"),
            0,
        ),
        (
            include_str!("../examples/openzeppelin/rwa/compliance_country_restrict.soro"),
            1,
        ),
    ] {
        let extra = text.replace(
            "fn authorize",
            "pub fn sibling() -> u32 { return 1 }\n    fn authorize",
        );
        assert!(
            soro::verification::compile_certified(&soro::Source::new(&extra, dir), 30)
                .unwrap_err()
                .contains("outside translation proof coverage")
        );
        let source = soro::Source::new(text, dir);
        let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
        // Invert the policy passed to the transfer helper without changing the ABI.
        let call = [32, 6, 32, 3, 66, flag, 16, 51, 26, 66, 2];
        let pos = bytes.windows(call.len()).position(|w| w == call).unwrap();
        let mut changed = bytes.clone();
        changed[pos + 5] ^= 1;
        reject_rebound(&source, bytes, proof, changed);
    }
}

fn reject_rebound(source: &soro::Source<'_>, bytes: Vec<u8>, proof: String, changed: Vec<u8>) {
    use sha2::{Digest, Sha256};
    soro::verification::check_interface(source, &changed).unwrap();
    let rebound = proof
        .replace(&format!("{bytes:?}"), &format!("{changed:?}"))
        .replace(
            &format!("{:x}", Sha256::digest(&bytes)),
            &format!("{:x}", Sha256::digest(&changed)),
        );
    let reason = soro::verification::check_translation(source, 30, &changed, &rebound).unwrap_err();
    assert!(
        reason.contains("WASM preservation proof failed"),
        "{reason}"
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn independent_replay_checks_linkage_and_actual_spec() {
    use sha2::{Digest, Sha256};
    use soroban_env_host::{Env as _, EnvBase as _, Host};
    use wasm_encoder::{Module, RawSection};
    use wasmparser::{Parser, Payload};
    let uploads = |bytes: &[u8]| {
        let h = Host::test_host_with_recording_footprint();
        h.upload_wasm(h.bytes_new_from_slice(bytes).unwrap())
            .is_ok()
    };
    for (link, src) in [
        (true, include_str!("../examples/deep_contract_auth/a.soro")),
        (
            false,
            include_str!("../examples/modular_account/modular_account.soro"),
        ),
    ] {
        let source = soro::Source::new(src, std::path::Path::new("."));
        let (bytes, proof) = soro::verification::compile_certified(&source, 30).unwrap();
        assert!(uploads(&bytes));
        soro::verification::check_interface(&source, &bytes).unwrap();
        soro::verification::check_translation(&source, 30, &bytes, &proof).unwrap();
        let mut module = Module::new();
        let mut metadata_start = 8;
        for payload in Parser::new(0).parse_all(&bytes) {
            let payload = payload.unwrap();
            let Some((id, range)) = payload.as_section() else {
                continue;
            };
            let mut data = bytes[range.start as usize..range.end as usize].to_vec();
            match payload {
                Payload::ImportSection(_) if link => {
                    data[0] += 1;
                    data.extend([1, b'z', 1, b'z', 0, 0]);
                }
                Payload::ExportSection(exports) if link => {
                    let mut section = wasm_encoder::ExportSection::new();
                    for export in exports {
                        let e = export.unwrap();
                        let function = e.kind == wasmparser::ExternalKind::Func;
                        section.export(
                            e.name,
                            if function {
                                wasm_encoder::ExportKind::Func
                            } else {
                                wasm_encoder::ExportKind::Memory
                            },
                            e.index + u32::from(function),
                        );
                    }
                    module.section(&section);
                    continue;
                }
                Payload::CustomSection(s) if !link && s.name() == "contractenvmetav0" => {
                    metadata_start = module.as_slice().len()
                }
                Payload::CustomSection(s) if !link && s.name() == "contractspecv0" => {
                    data.truncate(data.len() - s.data().len());
                    data.push(255);
                    data.extend_from_slice(&bytes[metadata_start..]);
                }
                _ => {}
            }
            module.section(&RawSection { id, data: &data });
        }
        let altered = module.finish();
        wasmparser::Validator::new().validate_all(&altered).unwrap();
        assert_eq!(uploads(&altered), !link);
        let reason = soro::verification::check_interface(&source, &altered).unwrap_err();
        assert!(
            reason.contains(if link {
                "protocol 30 upload rejected"
            } else {
                "custom sections differ"
            }),
            "{reason}"
        );
        let updated = proof
            .replace(&format!("{bytes:?}"), &format!("{altered:?}"))
            .replace(
                &format!("{:x}", Sha256::digest(&bytes)),
                &format!("{:x}", Sha256::digest(&altered)),
            );
        assert!(updated.contains(&format!("{altered:?}")));
        let result = soro::verification::check_translation(&source, 30, &altered, &updated);
        let error = result.unwrap_err();
        assert!(
            error.contains(if link {
                "protocol 30 upload rejected"
            } else {
                "WASM preservation proof failed"
            }),
            "{error}"
        );
    }
}

fn run_lean(src: &str, vector: &str) -> String {
    let mut model = soro::emit_lean(src).unwrap();
    model += "\n";
    model += vector;
    run_model(&model)
}

fn run_model(model: &str) -> String {
    let mut lean = Command::new("lean")
        .arg("-DwarningAsError=true")
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(model.as_bytes())
        .unwrap();
    let out = lean.wait_with_output().unwrap();
    let actual = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{actual}");
    actual
}

#[test]
#[ignore = "requires Lean 4"]
fn lazy_score_upgrade_reads_only_the_selected_fields() {
    let cli = env!("CARGO_BIN_EXE_soro");
    let dir = "examples/openzeppelin/upgradeable";
    // The original host scenario installs V2 over V1's points-only storage.
    assert!(
        Command::new(cli)
            .args(["test", &format!("{dir}/lazy_v1.soro")])
            .status()
            .unwrap()
            .success()
    );
    let out = Command::new(cli)
        .args(["emit-lean", &format!("{dir}/lazy_v2.soro")])
        .output()
        .unwrap();
    assert!(out.status.success());
    let mut model = String::from_utf8(out.stdout).unwrap();
    model.push_str(
        r#"
def scoreKey := Location.mk 1 "Score" [.text "Address" "A"]
def versionKey := Location.mk 1 "ScoreVersion" [.text "Address" "A"]
def legacy := Val.dict [(.text "Symbol" "points",.number "u32" 100)]
def initial (score : Val) (version : Option Val) : State := {
  linked := true, liveUntil := fun _ => some 2000000
  cells := fun _ k => if k == scoreKey then some score else if k == versionKey then version else none}
def getA := entry_get_score "A"
def v2 := Val.number "u32" 2
def migrated := (R_Score.mk 100 0).toVal
#guard (getA.run (initial legacy none)).map (fun (x,s) =>
    (x.toVal,s.cells s.self scoreKey,s.cells s.self versionKey)) ==
  .ok (migrated,some migrated,some v2)
#guard getA.attempted (initial legacy (some (.number "u32" 1))) ==
  [.read scoreKey,.read versionKey,.write versionKey (some v2),.write scoreKey (some migrated)]
#guard getA.attempted (initial (R_Score.mk 300 5).toVal (some v2)) ==
  [.read scoreKey,.read versionKey]
#guard (getA.run (initial legacy (some v2))).map (fun _ => ()) == .error .decode
#guard (getA.run (initial (.dict []) none)).map (fun _ => ()) == .error .decode
"#,
    );
    run_model(&model);
}

fn compare(src: &str, vector: &str, observed: &[i128]) {
    assert_eq!(run_lean(src, vector).trim(), format!("{observed:?}"));
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
fn arithmetic_certificates_bind_the_compiled_module() {
    let root = std::env::temp_dir().join(format!("soro-calc-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    for op in ["+", "-"] {
        let src = format!(
            "contract Arithmetic {{ pub fn calc(a: u32, b: u32) -> u32 {{ return a {op} b }} }}"
        );
        let wasm = soro::compile(&src).unwrap();
        std::fs::write(root.join("main.soro"), src).unwrap();
        std::fs::write(root.join("calc.wasm"), &wasm).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&root)
            .args(["verify", "--artifact", "calc.wasm"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let dir = root.join("target/verification/Arithmetic");
        let report: serde_json::Value =
            serde_json::from_slice(&std::fs::read(dir.join("report.json")).unwrap()).unwrap();
        let certificate = dir.join(report["artifacts"]["certificate"].as_str().unwrap());
        let proof = std::fs::read_to_string(certificate).unwrap();
        let literal = format!("def bytes : List UInt8 := {wasm:?}");
        assert!(proof.contains(&literal));
        // Alter only the artifact in the certificate, bypassing the Rust
        // template checker. Swap the opcode or replace unreachable with nop.
        let mut mutant = wasm;
        if op == "+" {
            mutant[71] = 0x7d;
        } else {
            mutant[83] = 0x01;
        }
        let tampered = proof.replace(&literal, &format!("def bytes : List UInt8 := {mutant:?}"));
        std::fs::write(root.join("Tampered.lean"), tampered).unwrap();
        let result = Command::new("lean")
            .current_dir(&root)
            .arg("Tampered.lean")
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stdout).contains("decide"));
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "requires Lean 4"]
fn bitwise_certificates_preserve_tags_across_composition() {
    let src = "contract Masks {
        fn mix(a:u32,b:u32) -> u32 { return bit_xor(bit_or(a,b),bit_and(a,b)) }
        pub fn calc(a:u32,b:u32) -> u32 {
            return if bit_and(a,1) == 0 { mix(a,b) } else { mix(a,b) + 1 }
        }
    }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "calc");
    for (a, b) in [(0u32, u32::MAX), (1, 3), (1 << 31, 1), (u32::MAX, u32::MAX)] {
        assert_eq!(
            env.invoke_contract::<u32>(&id, &op, (a, b).into_val(&env)),
            (a ^ b) + (a & 1)
        );
    }
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    let pos = wasm
        .windows(4)
        .position(|w| w == [133, 66, 4, 132])
        .unwrap();
    wasm[pos + 2] = 5;
    reject_modified_module(&proof, &literal, &wasm);
}

#[test]
#[ignore = "requires Lean 4"]
fn protocol_28_checks_the_binary_target_and_rejects_cross_replay() {
    let src = "contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 28).unwrap();
    assert_eq!(wasm, source.compile(28).unwrap());
    soro::verification::check_translation(&source, 28, &wasm, &proof).unwrap();
    assert!(soro::verification::check_translation(&source, 30, &wasm, &proof).is_err());
    let other = source.compile(30).unwrap();
    assert_ne!(wasm, other);
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    reject_modified_module(&proof, &literal, &other);
    let host = soro::Source::new(
        "contract Data { pub fn op(xs: Bytes) -> u32 { return len(xs) } }",
        std::path::Path::new("."),
    );
    assert!(
        soro::verification::compile_certified(&host, 28)
            .unwrap_err()
            .contains("outside translation proof coverage")
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn signed_remainder_keeps_the_widened_quotient() {
    let src = "contract Signed { pub fn rem(a:i128,b:i128) -> i128 { return a % b } }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "rem");
    for (a, b, expected) in [
        (i128::MIN, -1i128, 0i128),
        (-7, 3, -1),
        (7, -3, 1),
        (i128::MIN, 3, -2),
    ] {
        assert_eq!(
            env.invoke_contract::<i128>(&id, &op, (a, b).into_val(&env)),
            expected
        );
    }
    assert!(
        env.try_invoke_contract::<i128, soroban_sdk::Error>(
            &id,
            &op,
            (i128::MIN, 0i128).into_val(&env)
        )
        .is_err()
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn wide_certificates_resolve_helpers_and_host_operations() {
    for t in ["u64", "i64", "u128", "i128", "u256", "i256"] {
        let src = format!(
            "contract Wide {{ pub fn calc(a: {t}, b: {t}) -> {t} {{
                return (((a + b) - b) * a / b) % a
            }} }}"
        );
        let source = soro::Source::new(&src, std::path::Path::new("."));
        let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn bounded_loop_certifies_exit_and_callback_traps() {
    let src = r#"contract Iterate {
        pub fn sum(n: u32, x: u32) -> u32 { return repeat(n, x, accumulate) }
        fn accumulate(acc: u32, i: u32) -> u32 {
            return if i == 0 { acc } else { acc + i }
        }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let recursive = proof.replace("(.repeatCall 1)", "(.repeatCall 0)");
    assert_ne!(recursive, proof);
    reject_proof(&recursive);
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let sum = |n: u32, x: u32| {
        env.invoke_contract::<u32>(&id, &Symbol::new(&env, "sum"), (n, x).into_val(&env))
    };
    assert_eq!(sum(0, 7), 7);
    assert_eq!(sum(4, 7), 13);
    assert!(
        env.try_invoke_contract::<u32, soroban_sdk::Error>(
            &id,
            &Symbol::new(&env, "sum"),
            (2u32, u32::MAX).into_val(&env)
        )
        .is_err()
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn lookup_checks_eager_nested_defaults_and_live_locals() {
    let src = "contract Data {
        pub fn op(m: Map<u32,u32>, i: u32, xs: Vec<u32>) -> u32 {
            return lookup(m,i,lookup(m,1,get(xs,i)))
        }
    }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "op");
    let m = soroban_sdk::Map::from_array(&env, [(1u32, 12u32), (2u32, 34u32)]);
    let xs = soroban_sdk::Vec::from_array(&env, [5u32, 6, 7]);
    let args = |i: u32| (m.clone(), i, xs.clone()).into_val(&env);
    assert_eq!(env.invoke_contract::<u32>(&id, &op, args(0)), 12);
    assert_eq!(env.invoke_contract::<u32>(&id, &op, args(2)), 34);
    let empty = soroban_sdk::Vec::<u32>::new(&env);
    // Even a hit must evaluate the default before membership is tested.
    assert!(
        env.try_invoke_contract::<u32, soroban_sdk::Error>(
            &id,
            &op,
            (m, 2u32, empty).into_val(&env)
        )
        .is_err()
    );
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    // Overwrite the live outer key with the inner key.
    let pos = wasm.windows(2).position(|w| w == [33, 7]).unwrap();
    wasm[pos + 1] = 4;
    reject_modified_module(&proof, &literal, &wasm);
}

#[test]
#[ignore = "requires Lean 4"]
fn collection_certificates_check_imports_and_index_failures() {
    for function in [
        "op(xs: Vec<u32>, i: u32) -> Vec<u32> { return vec(i,get(xs,i),0) }",
        "op(xs: Vec<u32>, i: u32) -> u32 { return get(vec_set(push(xs,i),0,i),i) }",
        "op(xs: Vec<u32>, i: u32) -> bool { return contains(xs,i) }",
        "op(xs: Vec<u32>, i: u32) -> bool { return is_some(index_of(xs,i)) }",
        "op(m: Map<u32,u32>, k: u32) -> Vec<u32> { return keys(erase(put(m,k,1),k)) }",
        "op(xs: Bytes) -> Bytes32 { return sha256(slice(xs,0,len(xs))) }",
    ] {
        let src = format!("contract Data {{ pub fn {function} }}");
        let source = soro::Source::new(&src, std::path::Path::new("."));
        soro::verification::compile_certified(&source, 30).unwrap();
    }
    let src = "contract Data { pub fn op(xs: Bytes,i:u32) -> u32 { return byte_at(xs,i) } }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let args = |i: u32| (soroban_sdk::Bytes::from_slice(&env, &[255]), i).into_val(&env);
    let op = Symbol::new(&env, "op");
    assert_eq!(env.invoke_contract::<u32>(&id, &op, args(0)), 255);
    assert!(
        env.try_invoke_contract::<u32, soroban_sdk::Error>(&id, &op, args(1))
            .is_err()
    );
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    // Keep the entry definition and decoded program intact but change
    // the source expression to read a constant index.
    let wrong_source = proof.replace("(.input x1)", "(.lit ⟨0, by decide⟩)");
    assert_ne!(wrong_source, proof);
    reject_with(&wrong_source, "rfl");
    // Redirect bytes.get to vec.get, retaining the exact same signature.
    let pos = wasm
        .windows(4)
        .position(|w| w == [1, b'b', 1, b'6'])
        .unwrap();
    wasm[pos + 1] = b'v';
    wasm[pos + 3] = b'1';
    reject_modified_module(&proof, &literal, &wasm);
}

#[test]
#[ignore = "requires Lean 4"]
fn signed_certificate_executes_decoded_words() {
    let src = r#"contract Signed {
        pub fn calculate(x: i32, y: i32) -> i32 {
            return ((x + y) * (-3i32) - x) % (x / y)
        }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    // A logical instead of arithmetic right shift is still valid WASM.
    let pos = wasm.windows(3).position(|w| w == [66, 32, 135]).unwrap();
    wasm[pos + 2] = 136;
    reject_modified_module(&proof, &literal, &wasm);
}

fn reject_modified_module(proof: &str, literal: &str, wasm: &[u8]) {
    wasmparser::Validator::new().validate_all(wasm).unwrap();
    let altered = proof.replace(literal, &format!("def wasm : WasmExpr.Bytes := {wasm:?}"));
    reject_proof(&altered);
}

fn reject_proof(altered: &str) {
    reject_with(altered, "decide");
}

fn reject_with(altered: &str, diagnostic: &str) {
    let mut lean = Command::new("lean")
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(altered.as_bytes())
        .unwrap();
    let out = lean.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stdout).contains(diagnostic),
        "{out:?}"
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn certified_build_checks_branch_targets_and_private_calls() {
    let root = std::env::temp_dir().join(format!("soro-expr-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let src = r#"contract Math {
        fn reduce(x: u32, y: u32) -> u32 { return (x % y) + 1 }
        pub fn price(qty: u32, fee: u32) -> u32 {
            return if qty >= fee { reduce(qty - fee, fee) } else { scale(qty, fee) }
        }
        fn scale(x: u32, y: u32) -> u32 { return (x * y) / (x + 4294967295) }
    }"#;
    std::fs::write(root.join("main.soro"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&root)
        .args(["build", "--prove-translation"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let mut wasm = std::fs::read(root.join("main.wasm")).unwrap();
    assert_eq!(wasm, soro::compile(src).unwrap());
    let proof = std::fs::read_to_string(root.join("main.wasm.lean")).unwrap();
    let replay = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_soro"))
            .current_dir(&root)
            .args(["check-translation", "--artifact", "main.wasm"])
            .args(args)
            .output()
            .unwrap()
    };
    let checked = replay(&[]);
    assert!(checked.status.success(), "{checked:?}");
    std::fs::write(root.join("other.soro"), format!("{src}\n")).unwrap();
    // Same checked program and artifact, but different original source bytes.
    assert!(!replay(&["other.soro"]).status.success());
    std::fs::write(root.join("empty.lean"), "example : True := trivial\n").unwrap();
    assert!(!replay(&["--certificate", "empty.lean"]).status.success());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    assert!(proof.contains(&literal));
    // Keep the binary and lowering witness fixed and redirect only the
    // checked source table's private call.
    let wrong_ir = proof.replace("(.call 0 ", "(.call 2 ");
    assert_ne!(wrong_ir, proof);
    reject_proof(&wrong_ir);
    // Redirect reduce to scale: same WASM signature, different behavior.
    let at = wasm.windows(3).position(|b| b == [16, 0, 5]).unwrap();
    wasm[at + 1] = 2;
    wasmparser::Validator::new().validate_all(&wasm).unwrap();
    std::fs::write(root.join("main.wasm"), &wasm).unwrap();
    assert!(!replay(&[]).status.success());
    let tampered = proof.replace(&literal, &format!("def wasm : WasmExpr.Bytes := {wasm:?}"));
    std::fs::write(root.join("Redirected.lean"), tampered).unwrap();
    let replay = Command::new("lean")
        .current_dir(&root)
        .arg("Redirected.lean")
        .output()
        .unwrap();
    assert!(!replay.status.success());
    assert!(String::from_utf8_lossy(&replay.stdout).contains("decide"));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_checks_storage_keys_and_effect_order() {
    let src = r#"contract Vault {
        error Zero = 7
        persistent amount: u32
        temporary owed[Address]: u32 key 'Debt'
        pub fn put(who: Address, next: u32) -> u32 {
            auth who for (next)
            write amount = next
            write owed[who] = 5
            extend amount(threshold: 5, to: 42)
            emit(topics: ['credit', who], data: next)
            check next > 0 else Zero
            delete owed[who]
            return read_or(amount, 0)
        }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    assert!(proof.contains(&literal));
    for changed in [
        src.replace("'Debt'", "'Paid'"),
        src.replace(
            "auth who for (next)\n            write amount = next",
            "write amount = next\n            auth who for (next)",
        ),
    ] {
        let other = soro::compile(&changed).unwrap();
        assert_ne!(wasm, other);
        wasmparser::Validator::new().validate_all(&other).unwrap();
        let altered = proof.replace(&literal, &format!("def wasm : WasmExpr.Bytes := {other:?}"));
        let mut lean = Command::new("lean")
            .arg("--stdin")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        lean.stdin
            .take()
            .unwrap()
            .write_all(altered.as_bytes())
            .unwrap();
        let result = lean.wait_with_output().unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stdout).contains("decide"));
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn signed_storage_binds_key_shape_and_durability() {
    let src = r#"contract Signed {
        persistent count: i32 key ['Count']
        pub fn setup() { write count = -2147483648i32 }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for other in [
        src.replace("['Count']", "'Count'"),
        src.replace("persistent", "temporary"),
        src.replace("-2147483648", "0"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&other).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn memory_certificates_bind_literal_and_log_slot() {
    for (src, pattern, offset) in [
        (
            include_str!("../examples/deep_contract_auth/a.soro"),
            b"authorized_fn_c".as_slice(),
            14,
        ),
        // Change only the principal in the grant, leaving the call intact.
        (
            include_str!("../examples/deep_contract_auth/a.soro"),
            [32, 1, 16, 1, 66].as_slice(),
            1,
        ),
        // Redirect the child call to the authorizer, retaining a valid module.
        (
            include_str!("../examples/deep_contract_auth/b.soro"),
            [26, 32, 1, 66, 4].as_slice(),
            2,
        ),
        (
            include_str!("../examples/hello_world/hello_world.soro"),
            b"Hello".as_slice(),
            0,
        ),
        (
            include_str!("../examples/logging/logging.soro"),
            &[65, 8, 32, 2, 55, 3, 0],
            1,
        ),
    ] {
        let source = soro::Source::new(src, std::path::Path::new("."));
        let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
        let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
        let pos = wasm
            .windows(pattern.len())
            .position(|w| w == pattern)
            .unwrap();
        wasm[pos + offset] ^= 1;
        reject_modified_module(&proof, &literal, &wasm);
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn signer_record_binds_memory_field_and_verified_key() {
    let src = include_str!("../examples/multisig_1_of_n_account/multisig_1_of_n_account.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for (pattern, offset) in [
        (b"public_key".as_slice(), 0),
        ([32, 3, 32, 0, 32, 1, 66].as_slice(), 1),
    ] {
        let mut changed = wasm.clone();
        let i = changed
            .windows(pattern.len())
            .position(|w| w == pattern)
            .unwrap();
        changed[i + offset] ^= if offset == 0 { 1 } else { 3 };
        reject_modified_module(&proof, &literal, &changed);
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn delegation_checks_all_members_before_granting() {
    let src = include_str!("../examples/modular_account/modular_account.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for other in [
        src.replace("unit, verify)", "unit, delegate)")
            .replace("verified, delegate)", "verified, verify)"),
        src.replace("persistent members", "temporary members"),
        src.replace("else UnknownDelegate", "else InsufficientDelegates"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&other).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn key_fold_checks_signature_order_and_loop_exit() {
    let src = include_str!("../examples/openzeppelin/multisig_smart_account/ed25519_verifier.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for (pattern, offset, replacement) in [
        // Pass the payload as the public key.
        ([32, 1, 32, 0, 32, 2, 16, 1].as_slice(), 1, 0),
        // Exit only after reading past the last element.
        ([32, 3, 32, 4, 90, 13, 1].as_slice(), 4, 86),
        // Redirect the fold callback to the three-argument verifier.
        ([32, 5, 32, 3, 16, 8, 33, 2].as_slice(), 5, 6),
    ] {
        let mut changed = wasm.clone();
        let i = changed
            .windows(pattern.len())
            .position(|w| w == pattern)
            .unwrap();
        changed[i + offset] = replacement;
        reject_modified_module(&proof, &literal, &changed);
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn indexed_record_binds_enum_ttl_and_event() {
    let src = include_str!("../examples/records/records.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for other in [
        src.replace("Closed => 0", "Closed => 1"),
        src.replace("threshold: 50", "threshold: 51"),
        src.replace("data: amount", "data: id"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&other).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn record_certificate_binds_defaults_projection_and_written_fields() {
    let src = include_str!("../examples/custom_types/custom_types.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "increment");
    assert_eq!(
        env.invoke_contract::<u32>(&id, &op, (u32::MAX,).into_val(&env)),
        u32::MAX
    );
    assert!(
        env.try_invoke_contract::<u32, soroban_sdk::Error>(&id, &op, (1u32,).into_val(&env))
            .is_err()
    );
    let state = env.invoke_contract::<soroban_sdk::Map<Symbol, u32>>(
        &id,
        &Symbol::new(&env, "get_state"),
        ().into_val(&env),
    );
    assert_eq!(state.get(Symbol::new(&env, "count")), Some(u32::MAX));
    assert_eq!(state.get(Symbol::new(&env, "last_incr")), Some(u32::MAX));
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for changed in [
        src.replace("count: 0", "count: 1"),
        src.replace("get_state().count", "get_state().last_incr"),
        src.replace("last_incr: incr", "last_incr: next"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&changed).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn abi_words_check_length_bounds_and_wrapping_fallback() {
    use soroban_sdk::Bytes;
    let src = include_str!("../examples/eth_abi/eth_abi.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "exec");
    let args = |data: &[u8]| (Bytes::from_slice(&env, data),).into_val(&env);
    let mut data = [0; 129];
    data[..32].fill(42);
    data[32..64].fill(255);
    data[95] = 1;
    let mut expected = [0; 64];
    expected[..32].fill(42);
    for len in [96, 128] {
        assert_eq!(
            env.invoke_contract::<Bytes>(&id, &op, args(&data[..len])),
            Bytes::from_slice(&env, &expected)
        );
    }
    assert!(matches!(
        env.try_invoke_contract::<Bytes,soroban_sdk::Error>(&id,&op,args(&data[..95])),
        Err(Ok(e)) if e == soroban_sdk::Error::from_contract_error(1)
    ));
    assert!(
        env.try_invoke_contract::<Bytes, soroban_sdk::Error>(&id, &op, args(&data))
            .is_err()
    );
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    let mut changed = wasm;
    // Change the tagged U256 one to two only on the overflow path.
    let pos = changed
        .windows(5)
        .position(|w| w == [66, 140, 2, 16, 6])
        .unwrap();
    changed[pos + 2] = 4;
    reject_modified_module(&proof, &literal, &changed);
}

#[test]
#[ignore = "requires Lean 4"]
fn checked_bytes_arithmetic_and_storage_compose() {
    // Use the actual big-endian expression without claiming the rest of
    // the privacy pool's records and cryptography are covered.
    let pool = include_str!("../examples/privacy_pools/privacy_pools.soro");
    let (_, count) = pool
        .split_once("view fn count(data: Bytes, offset: u32) -> u32 {")
        .unwrap();
    let expr = count
        .split_once('}')
        .unwrap()
        .0
        .trim()
        .strip_prefix("return ")
        .unwrap();
    let isolated = format!(
        "contract Header {{ pub view fn count(data: Bytes, offset: u32) -> u32 {{ return {expr} }} }}"
    );
    let header = soro::Source::new(&isolated, std::path::Path::new("."));
    let (bytes, cert) = soro::verification::compile_certified(&header, 30).unwrap();
    soro::verification::check_translation(&header, 30, &bytes, &cert).unwrap();
    let src = format!(
        r#"contract Accumulator {{
        instance total: u32 key 'Total'
        pub fn add(data: Bytes, offset: u32) -> u32 {{
            let prior = read_or(total, 0)
            let size = len(data)
            write total = size
            let amount = {expr}
            let next = prior + amount
            write total = next
            return next
        }}
    }}"#
    );
    let source = soro::Source::new(&src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let env = Env::default();
    let id = env.register(wasm.as_slice(), ());
    let op = Symbol::new(&env, "add");
    let args = |data: &[u8], offset: u32| {
        (soroban_sdk::Bytes::from_slice(&env, data), offset).into_val(&env)
    };
    assert_eq!(
        env.invoke_contract::<u32>(&id, &op, args(&[99, 1, 2, 3, 4], 1)),
        0x01020304
    );
    for data in [&[1, 2, 3][..], &[255; 4]] {
        assert!(
            env.try_invoke_contract::<u32, soroban_sdk::Error>(&id, &op, args(data, 0))
                .is_err()
        );
        env.as_contract(&id, || {
            assert_eq!(
                env.storage()
                    .instance()
                    .get::<_, u32>(&Symbol::new(&env, "Total")),
                Some(0x01020304)
            )
        });
    }
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    let mut altered = wasm.clone();
    let pos = altered
        .windows(4)
        .position(|w| w == [1, b'b', 1, b'6'])
        .unwrap();
    altered[pos + 3] = b'5';
    reject_modified_module(&proof, &literal, &altered);
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_binds_named_event_and_function_docs() {
    let src = include_str!("../examples/events/events.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    assert!(proof.contains(&literal));
    for text in ["IncrementEvent", "Increment increments"] {
        let mut altered = wasm.clone();
        let pos = altered
            .windows(text.len())
            .position(|s| s == text.as_bytes())
            .unwrap();
        altered[pos] = b'X';
        reject_modified_module(&proof, &literal, &altered);
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_checks_local_dataflow() {
    for src in [
        include_str!("../examples/counter/counter.soro"),
        include_str!("../examples/errors/errors.soro"),
        include_str!("../examples/deep_contract_auth/c.soro"),
        r#"contract Flow {
            persistent count[Address]: u32
            pub fn add(who: Address, x: u32) -> u32 {
                auth who
                let a = read_or(count[who], x) + 2
                write count[who] = a
                let b = a + x
                write count[who] = b
                return b
            }
        }"#,
    ] {
        let source = soro::Source::new(src, std::path::Path::new("."));
        let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_links_all_exports_and_local_calls() {
    for src in [
        include_str!("../examples/math/math.soro"),
        include_str!("../examples/tallies/tallies.soro"),
        include_str!("../examples/cross_contract/contract_b.soro"),
    ] {
        let source = soro::Source::new(src, std::path::Path::new("."));
        let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
    let src = "contract Mixed { pub fn ok() -> u32 { return 1 }
        pub fn other(x: String) -> String { return x } }";
    let source = soro::Source::new(src, std::path::Path::new("."));
    source.compile(30).unwrap();
    assert!(soro::verification::compile_certified(&source, 30).is_err());
}

#[test]
#[ignore = "requires Lean 4"]
fn decoded_host_calls_recover_argument_order_and_imports() {
    let src = r#"contract Forward {
        interface Peer { fn quote(x: u32, y: u32) -> u32 }
        pub fn fetch(to: Address, a: u32, b: u32) -> Option<u32> {
            auth to
            return try call Peer(to).quote(a, b)
        }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (_, mut proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let swapped = soro::compile(&src.replace(".quote(a, b)", ".quote(b, a)")).unwrap();
    // Exercise only the independent body reader on a different valid file.
    // No re-encoding or expected-module equality can reject this mutation.
    proof += &format!(
        r#"
open HostCertificate WasmHost
example : ((WasmDecode.parse {swapped:?}).bind fun m =>
    decodeBody m entries HostCertificate.helpers 0) =
    some (Export0.flow, .optionalChild "quote" [.slot 2, .slot 1]) := by decide +kernel
"#
    );
    let mut lean = Command::new("lean")
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(proof.as_bytes())
        .unwrap();
    let result = lean.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stdout)
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn boolean_child_check_binds_method_and_failure() {
    let src = include_str!("../examples/increment_with_pause/increment_with_pause.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for changed in [
        src.replace("paused()", "enabled()"),
        src.replace("else Paused", "else trap"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&changed).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn account_certificates_bind_initialization_and_signature_operands() {
    let input = include_str!("../examples/simple_account/simple_account.soro");
    let source = soro::Source::new(input, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for changed in [
        input.replace("check !present(owner) else trap", ""),
        input.replace(
            "require owner else trap, signature_payload",
            "signature_payload, require owner else trap",
        ),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&changed).unwrap());
    }
    let input = include_str!("../examples/ml_dsa_account/ml_dsa_account.soro");
    let source = soro::Source::new(input, std::path::Path::new("."));
    let (mut wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    // Preserve the WASM types while sending the payload as the signature.
    let pos = wasm
        .windows(8)
        .position(|w| w == [32, 0, 32, 1, 16, 6, 16, 7])
        .unwrap();
    wasm[pos + 3] = 0;
    reject_modified_module(&proof, &literal, &wasm);
}

#[test]
#[ignore = "requires Lean 4"]
fn deployment_distinguishes_hash_and_salt() {
    let src = include_str!("../examples/deployer/deployer.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let swapped =
        soro::compile(&src.replace("deploy(wasm_hash, salt,", "deploy(salt, wasm_hash,")).unwrap();
    assert_ne!(wasm, swapped);
    reject_modified_module(
        &proof,
        &format!("def wasm : WasmExpr.Bytes := {wasm:?}"),
        &swapped,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn forwarding_binds_operator_migration_and_void_receipt() {
    let src = include_str!("../examples/openzeppelin/upgradeable/upgrader.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for other in [
        src.replace("wasm_hash, operator)", "wasm_hash, contract_address)"),
        src.replace("'migrate'", "'migrate2'"),
        src.replace("result == void_val()", "result != void_val()"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&other).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn stored_authority_binds_owner_and_migration_fallback() {
    let src = include_str!("../examples/upgrade/new_contract.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for changed in [
        src.replace("require next_owner", "require owner"),
        src.replace("read_or(next_owner, admin)", "admin"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&changed).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_checks_child_receipts_and_upgrades() {
    for src in [
        r#"contract Queries {
            interface Peer { fn amount(x: u32) -> u32 }
            pub fn fetch(to: Address, x: u32) -> Option<u32> {
                return try call Peer(to).amount(x)
            }
            pub fn available(to: Address, x: u32) -> bool {
                return is_some(try call Peer(to).amount(x))
            }
        }"#,
        "contract Forward { interface Other { fn get(x: u32) -> u32 } pub fn fetch(to: Address, n: u32) -> u32 { auth to; return call Other(to).get(n) } }",
        "contract Plan { pub fn apply(who: Address, hash: Bytes32) { auth who; host::upgrade(hash) } }",
    ] {
        let source = soro::Source::new(src, std::path::Path::new("."));
        let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
        assert_eq!(wasm, source.compile(30).unwrap());
    }
}

#[test]
#[ignore = "requires Lean 4 and Python 3"]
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
            && lock.contains("policy middle.inner.enable when")
    );
    let upgrade = include_str!("../examples/upgrade/old_contract.soro");
    for bad in [
        upgrade.replace("auth admin", ""),
        upgrade.replace("auth admin", "").replace(
            "host::upgrade(new_wasm_hash)",
            "host::upgrade(new_wasm_hash); auth admin",
        ),
    ] {
        let out = verify(&bad);
        assert!(
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("verification incomplete"),
            "{out:?}"
        );
    }
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[cfg(unix)]
#[ignore = "requires Lean 4 and Python 3"]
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
#[ignore = "requires Lean 4 and Python 3"]
fn native_verification_rejects_mutations_and_axioms() {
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
                    && diagnostics.contains("ensures")
                    && !diagnostics.contains("theorem "),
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
    assert!(lock.contains("spec Tallies {") && !lock.contains("theorem "));
    assert!(
        !lock.contains("static ") && !lock.contains(" may {") && !lock.contains("\n        view\n")
    );
    assert_eq!(verify(src, &["--infer"], true), lock);
    verify(&src.replace("next", "updated"), &[], true);
    verify(&src.replace("auth user", ""), &[], false);
    verify(
        &src.replace("total(user) + value", "total(user) + value + 1"),
        &[],
        false,
    );
    let explicit = src.replace(
        "contract Tallies {",
        "contract Tallies {\n    spec { increment(user, value) { ensures authorized(user) } }",
    );
    std::fs::write(root.join("main.spec.lean"),
        "import main\naxiom Soro_Tallies.Native.prove_post_increment : Soro_Tallies.Native.post_increment\n").unwrap();
    assert!(verify(&explicit, &[], false).contains("unexpected axiom"));
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "requires Lean 4"]
fn signature_assumptions_are_exact() {
    let src = r#"contract Signed {
        pub fn verify(key: Bytes32, message: Bytes, sig: Bytes64) {
            verify_ed25519(key, message, sig)
        }
    }"#;
    assert!(
        soro::lean_assumptions(src)
            .unwrap()
            .contains("crypto: verify_ed25519")
    );
    run_lean(
        src,
        r#"
def key : Bytes := List.replicate 32 1
def sig : Bytes := List.replicate 64 2
def assumed (valid : Bool) : State :=
  { facts := [⟨"verify_ed25519",[.bytes "Bytes" key,.bytes "Bytes" [3],.bytes "Bytes" sig],
      .boolean valid⟩] }
#guard (step (entry_verify key [3] sig) (assumed true)).1 == .ok ()
#guard (step (entry_verify key [3] sig) (assumed false)).1 == .error .host
#guard (step (entry_verify key [4] sig) (assumed true)).1 == .error (.unmodeled "@verify_ed25519")
"#,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn wire_and_crypto_against_host() {
    let src = r#"contract WireTest {
        pub fn predict(deployer: Address, salt: Bytes32) -> Address {
            return contract_id(deployer, salt)
        }
        pub fn create(hash: Bytes32, salt: Bytes32) -> Address {
            return host::deploy(hash, salt, values())
        }
        pub fn digest(a: Address, n: i128) -> Bytes {
            let raw = to_xdr(values(a, n, 'test', true))
            return concat(bytes(sha256(raw)), bytes(keccak256(to_xdr(from_xdr(raw)))))
        }
        pub fn fields(x: Bytes32) -> Bytes {
            let n = from_be(bytes(x))
            let a = poseidon(vec(n,n,n), 'BLS12_381', 3, 5, 8, 56, bls_mds3(), bls_rounds3())
            let b = poseidon2(vec(n,n,n,n), 'BN254', 4, 5, 8, 56, bn_diag4(), bn_rounds4())
            return concat(to_be(get(a, 0)), to_be(bn_fr_inv(get(b, 1))))
        }
    }"#;
    let e = Env::default();
    e.cost_estimate().budget().reset_unlimited();
    let id = e.register(soro::compile(src).unwrap().as_slice(), ());
    let digest = e.invoke_contract::<soroban_sdk::Bytes>(
        &id,
        &Symbol::new(&e, "digest"),
        (id.clone(), i128::MIN).into_val(&e),
    );
    let input = soroban_sdk::BytesN::from_array(&e, &[1; 32]);
    let predicted =
        e.invoke_contract::<Address>(&id, &Symbol::new(&e, "predict"), (&id, &input).into_val(&e));
    let fields = e.invoke_contract::<soroban_sdk::Bytes>(
        &id,
        &Symbol::new(&e, "fields"),
        (input,).into_val(&e),
    );
    run_lean(
        src,
        &format!(
            r#"
#guard (step (entry_digest "{}" (-(2^127))) {{}}).1 == .ok {:?}
#guard (step (entry_fields (List.replicate 32 1)) {{}}).1 == .ok {:?}
#guard Wire.decode [0,0,0,0,0,0,0,2] == none
#guard Wire.decode [0,0,0,1,0] == none
def salt : Bytes := List.replicate 32 1
#guard (step (entry_predict "{}" salt) {{}}).1 == .ok "{}"
-- No uploaded code: the deployment model must abort, not fall back to an opaque hook.
#guard (step (entry_create salt salt) {{ self := "{}" }}).1 == .error .host
"#,
            id.to_string(),
            digest.iter().collect::<Vec<_>>(),
            fields.iter().collect::<Vec<_>>(),
            id.to_string(),
            predicted.to_string(),
            id.to_string(),
        ),
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn recursive_schemas_and_dynamic_values() {
    let src = r#"contract Shapes {
        struct Forest { trees: Vec<Node> }
        union Node { Leaf(i128), Branch(Forest) }
        pub fn inspect(n: i128) -> i128 {
            let node = Node.Leaf(n)
            let forest = Forest(trees: vec(node))
            let item = get(forest.trees, 0)
            let value = match item { Leaf(x) => x, Branch(..) => 0i128 }
            let raw = get(values(values(value)), 0)
            let signed = get(decode::<Vec<Val>>(raw), 0)
            check is_i128(signed) && node == item else trap
            return decode::<i128>(signed)
        }
    }"#;
    soro::compile(src).unwrap();
    run_lean(
        src,
        r#"
#guard (step (entry_inspect (-17)) {}).1 == .ok (-17)
#guard (step (entry_inspect (2^127)) {}).1 == .error .decode
"#,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn decoding_nested_records() {
    let src = r#"contract Decoding {
        struct Payment { token: Address, kind: Kind, memo: Option<String> }
        union Kind { Direct, Delegated(Address, i128) }
        pub fn read_amount(raw: Val) -> i128 {
            let payment = decode::<Payment>(raw)
            return match payment.kind { Direct => 0i128, Delegated(who, n) => n }
        }
        pub fn roundtrip(n: i128) -> i128 {
            let raw = get(values(Payment(token: self, kind: Kind.Delegated(self, n), memo: some("memo"))), 0)
            check is_map(raw) else trap
            return read_amount(raw)
        }
    }"#;
    soro::compile(src).unwrap();
    run_lean(
        src,
        r#"
#guard (step (entry_roundtrip 1024) {}).1 == .ok 1024
#guard (step (entry_read_amount (Val.dict [])) {}).1 == .error .decode
"#,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn arithmetic_and_iteration() {
    let src = r#"contract Calculation {
        const OFFSET = -3i256
        fn keep(acc:u32,i:u32) -> bool { return acc < 8 }
        pub fn widths(a:i128,b:i128) -> i128 {
            let n = repeat_while(100,1,keep,double)
            let bits = bit_xor(bit_not(shift_left(n,2)),bit_not(0))
            let r = (as_i256(a) * OFFSET) % 4i256
            return wide(as_i64(narrow_i128(r)) + as_i64(b)) + wide(as_i32(wide(bits)))
        }
        pub fn divide(a: i128, b: i128) -> i128 { return a / b }
        pub fn remainder(a: i128, b: i128) -> i128 { return mul_rem(a, 2i128, b) }
        fn add(acc: u32, item: u32, i: u32) -> u32 { return acc + item * i }
        fn double(acc: u32, i: u32) -> u32 { return acc * 2 }
        pub fn weighted() -> u32 {
            return repeat(2, fold(vec(10, 20, 30), 1, add), double)
        }
    }"#;
    let env = Env::default();
    let id = env.register(soro::compile(src).unwrap().as_slice(), ());
    let calc = |name| {
        env.invoke_contract::<i128>(
            &id,
            &Symbol::new(&env, name),
            (-7i128, 3i128).into_val(&env),
        )
    };
    let weighted =
        env.invoke_contract::<u32>(&id, &Symbol::new(&env, "weighted"), ().into_val(&env));
    compare(
        src,
        r#"
#guard match (entry_divide (-(2^127)) (-1)).run {} with
  | .error .arithmetic => true
  | _ => false
#guard match (entry_divide 1 0).run {} with
  | .error .arithmetic => true
  | _ => false
def calculate : SoroM (List Int) := do
  return [← entry_divide (-7) 3, ← entry_remainder (-7) 3, ← entry_weighted, ← entry_widths (-7) 3]
#eval match calculate.run {} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[
            calc("divide"),
            calc("remainder"),
            weighted.into(),
            calc("widths"),
        ],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn successful_nested_check_continues_the_branch() {
    let src = r#"contract Guarded {
        error TooLarge = 42
        persistent count: u32
        pub fn put(x: u32) -> u32 {
            if x > 0 {
                check x < 10 else TooLarge
                write count = x
            }
            return read_or(count, 0)
        }
    }"#;
    let env = Env::default();
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (certified, _) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(certified, source.compile(30).unwrap());
    let id = env.register(soro::compile(src).unwrap().as_slice(), ());
    let put =
        |x: u32| env.invoke_contract::<u32>(&id, &Symbol::new(&env, "put"), (x,).into_val(&env));
    compare(
        src,
        r#"
#guard (step (entry_put 12) {}).1 == .error (.contract .err_TooLarge)
#guard (step (entry_put 3) {}).2.s_count == some 3
def sequenceOfWrites : SoroM (List Int) := do
  return [← entry_put 3, ← entry_put 0, ← entry_put 9]
#eval match sequenceOfWrites.run {} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[put(3).into(), put(0).into(), put(9).into()],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn host_certificate_checks_lazy_reads_and_early_returns() {
    let src = r#"contract Conditional {
        error Missing = 42
        persistent count[Address]: u32
        pub fn value(who: Address, x: u32) -> u32 {
            if x == 0 { auth who; return 0 }
            let z = if x > 1 { read_or(count[who], x / 2) } else { x }
            if z > 5 { write count[who] = z } else { delete count[who] }
            return require count[who] else Missing
        }
        pub fn limit(n: u32) -> u32 {
            if n > 5 { return 5 } else { return n }
        }
    }"#;
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, _) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
}

#[test]
#[ignore = "requires Lean 4"]
fn child_outcomes_and_rollback() {
    let src = r#"contract Child {
        interface Peer { fn pay() fn balance() -> i128 }
        instance count: u32 key 'Count'
        error Bad = 12
        pub fn settle(peer: Address, strict: bool) -> u32 {
            write count = 1
            let code = match try call Peer(peer).pay() {
                Ok => 0, ContractError => 1, InvokeError => 2, DecodeError => 3
            }
            check !strict || code == 0 else Bad
            return code
        }
        pub fn query(peer: Address) -> bool {
            return is_some(try call Peer(peer).balance())
        }
    }"#;
    soro::compile(src).unwrap();
    run_lean(
        src,
        r#"
def committed : World := {external := [.number "u32" 7]}
def withPeer (r : Reply Unit) : State := {hooks := {call_Peer_pay := fun _ _ => r}}
def settle (r : Reply Unit) :=
  let (result,s) := step (entry_settle "peer" false) (withPeer r)
  (result, s.s_count, s.external.length)
#guard settle (.ok () committed) == (.ok 0, some 1, 1)
#guard settle (.rejection 22) == (.ok 1, some 1, 0)
#guard settle .invocation == (.ok 2, some 1, 0)
#guard settle (.unreadable committed) == (.ok 3, some 1, 1)
#guard settle .abort == (.error .host, none, 0)
#guard match (entry_settle "peer" false).run {} with
  | .error (.unmodeled _) => true
  | _ => false
def bad := withPeer (.unreadable committed)
#guard match step (entry_settle "peer" true) bad with
  | (.error (.contract .err_Bad), s) => s.s_count.isNone && s.external.isEmpty
  | _ => false
#guard ((entry_settle "peer" true).attempted bad).length == 2
def query (r : Reply Int) :=
  (step (entry_query "peer") {hooks := {call_Peer_balance := fun _ _ => r}}).1
#guard query (.unreadable committed) == .error .decode
#guard query .invocation == .ok false
#guard query (.ok 0 committed) == .ok true
"#,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn storage_lifetime_scope_and_laziness() {
    let src = r#"contract Store {
        temporary slots[u32]: u32 key 'Slot'
        pub fn save(user: Address, id: u32) -> u32 {
            auth user for (id)
            write slots[id] = 7
            extend slots[id](threshold: 2, to: 10)
            return read_or(slots[id], (1 / 0))
        }
        pub fn load(id: u32) -> u32 { return read_or(slots[id], 42) }
        pub fn clear(id: u32) { delete slots[id] }
    }"#;
    soro::compile(src).unwrap();
    run_lean(
        src,
        r#"
def initial : State := {sequence := 90, permit := some fun c f u sc args =>
  c == "contract" && f == "save" && u == "a" && sc && args == [.number "u32" 3]}
def saved := step (entry_save "a" 3) initial
#guard saved.1 == .ok 7
#guard (step (entry_save "a" 4) initial).1 == .error .unauthorized
#guard (step (entry_load 3) {saved.2 with sequence := 100}).1 == .ok 7
#guard (step (entry_load 3) {saved.2 with sequence := 101}).1 == .ok 42
#guard (step (entry_load 3) {saved.2 with access := fun _ => .malformed}).1 == .error .decode
#guard (step (entry_load 3) (step (entry_clear 3) saved.2).2).1 == .ok 42
"#,
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn tallies() {
    let src = include_str!("../examples/tallies/tallies.soro");
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let id = e.register(soro::compile(src).unwrap().as_slice(), ());
    let inc =
        |v: u32| e.invoke_contract::<u32>(&id, &Symbol::new(&e, "increment"), (&a, v).into_val(&e));
    let first = inc(2);
    let first_auth = e.auths().len();
    let second = inc(40);
    let auth = first_auth + e.auths().len();
    let rejected = e
        .try_invoke_contract::<u32, soroban_sdk::Error>(
            &id,
            &Symbol::new(&e, "increment"),
            (&a, u32::MAX).into_val(&e),
        )
        .is_err();
    compare(
        src,
        r#"
def trace : SoroM (List Int) := do
  let x ← entry_increment "a" 2
  let y ← entry_increment "a" 40
  let fail := match (entry_increment "a" 4294967295).run (← get) with
    | .error .arithmetic => 1
    | _ => 0
  return [x,y,(← get).auth.length,fail]
#eval match trace.run {allowed := ["a"]} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[first.into(), second.into(), auth as i128, rejected as i128],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn swap() {
    let src = include_str!("../examples/swap/swap.soro");
    let source = soro::Source::new(src, std::path::Path::new("."));
    let (wasm, proof) = soro::verification::compile_certified(&source, 30).unwrap();
    assert_eq!(wasm, source.compile(30).unwrap());
    let literal = format!("def wasm : WasmExpr.Bytes := {wasm:?}");
    for changed in [
        src.replace(
            "auth a for (token_a, token_b",
            "auth a for (token_b, token_a",
        ),
        src.replace("settle(token_b, b, a", "settle(token_b, a, b"),
        src.replace("offered - due", "due - offered"),
    ] {
        reject_modified_module(&proof, &literal, &soro::compile(&changed).unwrap());
    }
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let b = Address::generate(&e);
    let x = e.register_stellar_asset_contract_v2(a.clone()).address();
    let y = e.register_stellar_asset_contract_v2(b.clone()).address();
    let tx = token::StellarAssetClient::new(&e, &x);
    let ty = token::StellarAssetClient::new(&e, &y);
    tx.mint(&a, &1000);
    ty.mint(&b, &5000);
    let id = e.register(wasm.as_slice(), ());
    // A valid first settlement is followed by a debit exceeding B's balance.
    assert!(
        e.try_invoke_contract::<(), soroban_sdk::Error>(
            &id,
            &Symbol::new(&e, "swap"),
            (&a, &b, &x, &y, 1000i128, 4500i128, 5001i128, 950i128).into_val(&e),
        )
        .is_err()
    );
    assert_eq!(
        (tx.balance(&a), tx.balance(&b), tx.balance(&id)),
        (1000, 0, 0)
    );
    assert_eq!(
        (ty.balance(&a), ty.balance(&b), ty.balance(&id)),
        (0, 5000, 0)
    );
    e.invoke_contract::<()>(
        &id,
        &Symbol::new(&e, "swap"),
        (&a, &b, &x, &y, 1000i128, 4500i128, 5000i128, 950i128).into_val(&e),
    );
    let roots = e.auths().len() as i128;
    let transfers = e.events().all().events().len() as i128;
    compare(
        src,
        r#"
def initial : State := {
  assets := fun t => if t == "x" || t == "y" then some {sac := true} else none
  allowed := ["a","b"]
  funds := fun t u => if t == "x" && u == "a" then 1000 else if t == "y" && u == "b" then 5000 else 0
}
#eval match (entry_swap "a" "b" "x" "y" 1000 4500 5000 950).run initial with
  | .ok (_,s) => ([s.auth.length, s.transfers.length, s.funds "x" "a", s.funds "x" "b", s.funds "y" "a", s.funds "y" "b"] : List Int)
  | _ => []
"#,
        &[
            roots,
            transfers,
            tx.balance(&a),
            tx.balance(&b),
            ty.balance(&a),
            ty.balance(&b),
        ],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn harbor() {
    let src = include_str!("../examples/harbor/harbor.soro");
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let b = Address::generate(&e);
    let id = e.register(soro::compile(src).unwrap().as_slice(), (&a, 1000i128));
    let tok = token::TokenClient::new(&e, &id);
    e.invoke_contract::<()>(&id, &Symbol::new(&e, "pause"), soroban_sdk::vec![&e]);
    tok.approve(&a, &b, &100, &1000);
    let rejected = tok.try_transfer_from(&b, &a, &b, &5).is_err();
    e.invoke_contract::<()>(&id, &Symbol::new(&e, "unpause"), soroban_sdk::vec![&e]);
    tok.transfer_from(&b, &a, &b, &5);
    compare(
        src,
        r#"
def trace : SoroM (List Int) := do
  entry___constructor "a" 1000
  entry_pause
  entry_approve "a" "b" 100 1000
  let denied := match (entry_transfer_from "b" "a" "b" 5).run (← get) with
    | .error (.contract .err_Paused) => 1
    | _ => 0
  entry_unpause
  entry_transfer_from "b" "a" "b" 5
  return [denied,← entry_balance "a",← entry_balance "b",← entry_allowance "a" "b"]
#eval match trace.run {allowed := ["a","b"]} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[
            rejected as i128,
            tok.balance(&a),
            tok.balance(&b),
            tok.allowance(&a, &b),
        ],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn conditional_returns_and_signed_remainder() {
    let src = r#"contract Fees {
        error Missing = 7
        pub fn charge(n: Option<i128>) -> i128 {
            let value = match n { Some(x) => x, None => fail Missing }
            if value == 0i128 { return 5i128 } else if value == 1i128 { return 6i128 }
            return value % 3i128
        }
    }
    test "values" {
        assert charge(0i128) == 5i128
        assert charge(1i128) == 6i128
        assert charge(-7i128) == -1i128
        assert env::fails(charge(unit)) == env::error(Missing)
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
    run_lean(
        src,
        r#"
#guard (step (entry_charge (some 0)) {}).1 == .ok 5
#guard (step (entry_charge (some 1)) {}).1 == .ok 6
#guard (step (entry_charge (some (-7))) {}).1 == .ok (-1)
#guard (step (entry_charge none) {}).1 == .error (.contract .err_Missing)
"#,
    );
}
