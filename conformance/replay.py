"""Run upstream SDK unit tests against compiled Soro in disposable trees.

Keep upstream clients, fixtures and expected errors. Replace registrations and
imports; check the one WASM-specific TTL assertion against both implementations.
"""
import argparse
from contextlib import ExitStack, contextmanager, nullcontext
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib
from uuid import uuid4

from adapters import sdk30
from adapters.timelock import timelock_tests
from adapters.rwa import rwa_tests
from adapters.accounts import account_storage_tests
from adapters.confidential import confidential_tests
import oz_replay
import oz_upgrade
from scratch import build_dirs, scratch
from sizes import Artifact, replay_header, replay_path
from suites import attempt, passed_tests
from upstream import (ROOT, REFERENCE as OUT, PINS, REPOS, SHA256, STELLAR_PREFIX, VOTES, artifact_stamp,
                      cache_matches, compile_module, exports, extract_archive, soro_cli, tool_stamp)

# Dependency order matters: contractimport! reads the neighboring crate's WASM.
# Empty registration strings denote contracts exercised by a downstream client.
CASES = {
    "stellar": [(case, STELLAR_PREFIX + name, symbol) for case, name, symbol in [
        ("other_custom_types", "other_custom_types/other_custom_types", "CustomTypesContract"),
        ("import_ark_bn254", "import_ark_bn254/import_ark_bn254", "Bn254Contract"),
        ("groth16_verifier/contracts/bn254_verifier", "groth16/bn254", "Groth16Verifier"),
        ("groth16_verifier/contracts/bls12_381_verifier", "groth16/bls12_381", "Groth16Verifier"),
        ("privacy-pools/contract", "privacy_pools/privacy_pools", "PrivacyPoolsContract"),
        ("eth_abi", "eth_abi/eth_abi", "Contract"),
        ("bls_signature", "bls_signature/bls_signature", "IncrementContract"),
        ("mint-lock", "mint_lock/mint_lock", "Contract"),
        ("logging", "logging/logging", "Contract"),
        ("token", "reference_token/reference_token", "Token"),
        ("timelock", "timelock/timelock", "ClaimableBalanceContract"),
        ("single_offer", "single_offer/single_offer", "SingleOffer"),
        ("modular_account", "modular_account/modular_account", "ModularAccount"),
        ("ml_dsa_account", "ml_dsa_account/ml_dsa_account", "MlDsaAccount"),
        ("fuzzing", "fuzzing/fuzzing", "ClaimableBalanceContract"),
        ("alloc", "alloc/alloc", "AllocContract"),
        ("pause", "pause/pause", "Pause"),
        ("increment_with_pause", "increment_with_pause/increment_with_pause", "IncrementContract"),
        ("increment_with_fuzz", "counter/counter", "IncrementContract"),
        ("increment", "counter/counter", "IncrementContract"),
        ("auth", "auth/auth", "IncrementContract"),
        ("hello_world", "hello_world/hello_world", "HelloContract"),
        ("custom_types", "custom_types/custom_types", "IncrementContract"),
        ("events", "events/events", "IncrementContract"),
        ("errors", "errors/errors", "IncrementContract"),
        ("ttl", "ttl/ttl", "TtlContract"),
        ("merkle_distribution", "merkle_distribution/merkle_distribution", "MerkleDistributionContract"),
        ("atomic_swap", "atomic_swap/sdk_swap", "AtomicSwapContract"),
        ("atomic_multiswap", "atomic_multiswap/atomic_multiswap", "AtomicMultiSwapContract"),
        ("liquidity_pool", "liquidity_pool/liquidity_pool", "LiquidityPool"),
        ("account", "account/account", "AccountContract"),
        ("simple_account", "simple_account/simple_account", "SimpleAccount"),
        ("multisig_1_of_n_account/contract", "multisig_1_of_n_account/multisig_1_of_n_account", "Contract"),
        ("deep_contract_auth", "deep_contract_auth/deep_contract_auth", "ContractA"),
        ("cross_contract/contract_a", "cross_contract/contract_a", ""),
        ("cross_contract/contract_b", "cross_contract/contract_b", "ContractB"),
        ("workspace/contract_a", "cross_contract/contract_a", ""),
        ("workspace/contract_b", "cross_contract/contract_b", "ContractB"),
        ("deployer/contract", "deployer/contract", ""),
        ("deployer/deployer", "deployer/deployer", "Deployer"),
        ("upgradeable_contract/new_contract", "upgrade/new_contract", ""),
        ("upgradeable_contract/old_contract", "upgrade/old_contract", "UpgradeableContract"),
    ]],
    "oz": [
        oz_upgrade.REGISTRY[:3],
        ("examples/confidential/compliant-token", "openzeppelin/confidential/compliant_token", "CompliantTokenContract"),
        ("examples/multisig-smart-account/account", "openzeppelin/multisig_smart_account/multisig_account", "MultisigContract"),
        ("examples/multisig-smart-account/webauthn-verifier", "openzeppelin/multisig_smart_account/webauthn_verifier", "WebauthnVerifierContract"),
        ("examples/rwa/token", "openzeppelin/rwa/rwa_token", "RWATokenContract"),
        ("examples/multisig-smart-account/factory", "openzeppelin/multisig_smart_account/account_factory", "AccountFactoryContract"),
        ("examples/confidential/allowlist-policy", "openzeppelin/confidential/allowlist_policy", "AllowlistPolicyContract"),
        ("examples/confidential/factory", "openzeppelin/confidential/confidential_factory", "ConfidentialFactoryContract"),
        ("examples/timelock-controller", "openzeppelin/timelock_controller/timelock_controller", "TimelockController"),
        ("examples/fungible-governor/governor", "openzeppelin/governance/governor", ""),
        ("examples/fungible-governor-timelock/governor", "openzeppelin/governance/governor_timelock", ""),
        ("examples/fungible-votes", "openzeppelin/fungible_votes/fungible_votes", "ExampleContract"),
        ("examples/fungible-governor/token", "openzeppelin/governance/governance_token", "TokenContract"),
        ("examples/fungible-governor-timelock/token", "openzeppelin/governance/governance_token", "TokenContract"),
        ("examples/fungible-vault", "openzeppelin/fungible_vault/fungible_vault", "ExampleContract"),
        ("examples/nft-consecutive", "openzeppelin/nft_consecutive/nft_consecutive", "ExampleContract"),
        ("examples/nft-enumerable", "openzeppelin/nft_enumerable/nft_enumerable", "ExampleContract"),
        ("examples/nft-sequential-minting", "openzeppelin/nft_sequential_minting/nft_sequential_minting", "ExampleContract"),
        ("examples/nft-access-control", "openzeppelin/nft_access_control/nft_access_control", "ExampleContract"),
        ("examples/nft-royalties", "openzeppelin/nft_royalties/nft_royalties", "ExampleContract"),
        ("examples/sac-admin-generic", "openzeppelin/sac_admin_generic/sac_admin_generic", "SacAdminExampleContract"),
        ("examples/multisig-smart-account/spending-limit-policy", "openzeppelin/multisig_smart_account/spending_limit_policy", None),
        ("examples/multisig-smart-account/weighted-threshold-policy", "openzeppelin/multisig_smart_account/weighted_threshold_policy", None),
        ("examples/multisig-smart-account/threshold-policy", "openzeppelin/multisig_smart_account/threshold_policy", None),
        ("examples/multisig-smart-account/ed25519-verifier", "openzeppelin/multisig_smart_account/ed25519_verifier", None),
        ("examples/rwa/identity-registry", "openzeppelin/rwa/identity_registry", "IdentityRegistryContract"),
        ("examples/rwa/identity", "openzeppelin/rwa/identity", "IdentityContract"),
        ("examples/rwa/identity-verifier", "openzeppelin/rwa/identity_verifier", "IdentityVerifierContract"),
        ("examples/rwa/claim-topics-and-issuers", "openzeppelin/rwa/claim_topics_and_issuers", "ClaimTopicsAndIssuersContract"),
        ("examples/rwa/claim-issuer", "openzeppelin/rwa/claim_issuer", "ClaimIssuerContract"),
        ("examples/rwa/compliance", "openzeppelin/rwa/compliance", "ComplianceContract"),
        ("examples/rwa/compliance-country-allow", "openzeppelin/rwa/compliance_country_allow", "CountryAllowContract"),
        ("examples/rwa/compliance-country-restrict", "openzeppelin/rwa/compliance_country_restrict", "CountryRestrictContract"),
        ("examples/rwa/compliance-time-transfers-limits", "openzeppelin/rwa/compliance_time_transfers_limits", "TimeTransfersLimitsContract"),
        ("examples/rwa/compliance-initial-lockup-period", "openzeppelin/rwa/compliance_initial_lockup_period", "InitialLockupPeriodContract"),
        ("examples/rwa/compliance-max-balance", "openzeppelin/rwa/compliance_max_balance", "MaxBalanceContract"),
        ("examples/rwa/compliance-supply-limit", "openzeppelin/rwa/compliance_supply_limit", "SupplyLimitContract"),
        ("examples/rwa/compliance-transfer-allow", "openzeppelin/rwa/compliance_transfer_allow", "TransferAllowContract"),
        ("examples/upgradeable/lazy-v2", "openzeppelin/upgradeable/lazy_v2", ""),
        ("examples/upgradeable/lazy-v1", "openzeppelin/upgradeable/lazy_v1", "LeaderboardContract"),
        ("examples/upgradeable/v1", "openzeppelin/upgradeable/upgradeable_v1", ""),
        ("examples/upgradeable/v2", "openzeppelin/upgradeable/upgradeable_v2", None),
        ("examples/upgradeable/upgrader", "openzeppelin/upgradeable/upgrader", "Upgrader"),
        ("examples/fee-forwarder-permissioned", "openzeppelin/fee_forwarder_permissioned/fee_forwarder_permissioned", "FeeForwarder"),
        ("examples/fungible-allowlist", "openzeppelin/fungible_allowlist/fungible_allowlist", "ExampleContract"),
        ("examples/fungible-blocklist", "openzeppelin/fungible_blocklist/fungible_blocklist", "ExampleContract"),
        ("examples/confidential/auditor", "openzeppelin/confidential/auditor", "ConfidentialAuditorContract"),
        ("examples/sac-admin-wrapper", "openzeppelin/sac_admin_wrapper/sac_admin_wrapper", "ExampleContract"),
        ("examples/fee-forwarder-permissionless", "openzeppelin/fee_forwarder_permissionless/fee_forwarder_permissionless", "FeeForwarder"),
        ("examples/fungible-capped", "openzeppelin/fungible_capped/fungible_capped", "ExampleContract"),
        ("examples/fungible-pausable", "openzeppelin/fungible_pausable/fungible_pausable", "ExampleContract"),
        ("examples/merkle-voting", "openzeppelin/merkle_voting/merkle_voting", "MerkleVoting"),
        ("examples/fungible-merkle-airdrop", "openzeppelin/fungible_merkle_airdrop/fungible_merkle_airdrop", "AirdropContract"),
        ("examples/pausable", "openzeppelin/pausable/pausable", "ExampleContract"),
        ("examples/ownable", "openzeppelin/ownable/ownable", "ExampleContract"),
    ],
}
STELLAR_PORTS = {case: name for case, name, _ in CASES["stellar"]}


def run(*cmd, **kw):
    try:
        return subprocess.run(cmd, check=True, text=True, **kw)
    except subprocess.CalledProcessError as error:
        if error.stdout:
            print(error.stdout)
        raise


def ed25519_tests(tree, binary):
    # This example has no tests of its own. Redirect the accounts package's
    # free-function calls to a generated contract client, keeping its mock
    # frames, signatures, assertions and expected host errors.
    package = tree / "packages/accounts"
    original = (package / "src/verifiers/test/ed25519.rs").read_text()
    tests = package / "tests"
    tests.mkdir(exist_ok=True)
    target = tests / "soro_ed25519.rs"
    source = original.replace("crate::verifiers::ed25519::", "crate::adapter::")
    if source == original:
        raise SystemExit("upstream verifier imports changed")
    shutil.copyfile(binary, package / "soro_ed25519.wasm")
    target.write_text(source + (ROOT / "conformance/adapters/ed25519_adapter.rs").read_text())
    return package / "Cargo.toml", ["--test", "soro_ed25519"]


def fixture_source(tree, src):
    """Expose package members to private tests without editing a shared example."""
    def inline(match):
        library = tree / "soro/packages" / (match[1] + ".soro")
        return library.read_text().replace('= "./', '= "openzeppelin/')
    return re.sub(r'^    use "(openzeppelin/[a-z_]+)"$', inline, src.read_text(), flags=re.M)


def policy_tests(tree, crate, binary, policy, client):
    # Use the example's Rust client inside the original mock contract frames.
    # Each test needs one deployment shared across all of its frames.
    source = (tree / f"packages/accounts/src/policies/test/{policy}.rs").read_text()
    source = source.replace("use crate::{", "use stellar_accounts::{")
    # The WASM invocation is one level below the original mock frame.
    source = source.replace("e.mock_all_auths();", "e.mock_all_auths_allowing_non_root_auth();")
    registration = "let address = e.register(MockContract, ());"
    if source.count(registration) != source.count("#[test]"):
        raise SystemExit(f"{policy}: unexpected test fixture")
    if policy == "weighted_threshold":
        # The package also tests a non-exported helper. Add it only for
        # those tests, leaving the measured production ABI untouched.
        helper = crate / "helper.soro"
        contract = fixture_source(tree, binary.with_suffix(".soro"))
        if contract.count("    pub fn enforce(") != 1:
            raise SystemExit("weighted_threshold: cannot add the test helper")
        helper.write_text(contract.replace("    pub fn enforce(", """    pub fn calculate_weight(signers: [Signer], context_rule: ContextRule, smart_account: Address) -> u32 {
        return total_weight(signers, get_signer_weights(context_rule, smart_account))
    }
    pub fn enforce("""))
        compile_module(helper)
        source = source.replace("policies::weighted_threshold::*", "policies::weighted_threshold::WeightedThresholdAccountParams")
    elif policy == "spending_limit":
        source = source.replace("policies::spending_limit::*",
            "policies::spending_limit::{SpendingLimitAccountParams, SpendingLimitData, SpendingEntry, SpendingLimitStorageKey, MAX_HISTORY_ENTRIES}")
    else:
        source = source.replace("policies::simple_threshold::*", "policies::simple_threshold::{Signer, SimpleThresholdAccountParams}")
    sections = source.split("#[test]")
    for i, section in enumerate(sections[1:], 1):
        if "e.storage().persistent().set(&key, &data)" in section:
            # The upstream size test deliberately bypasses the public API.
            sections[i] = section.replace("MockContract, ()", f'include_bytes!(r"{binary}").as_slice(), ()')
            continue
        wasm = helper.with_suffix(".wasm") if "calculate_weight(&e," in section else binary
        sections[i] = section.replace(registration, registration + f'''
    let id = e.register(include_bytes!(r"{wasm}").as_slice(), ());
    let client = crate::contract::{client}Client::new(&e, &id);''')
    source = "#[test]".join(sections)
    source = source.replace("calculate_weight(&e, &signers, &context_rule, &smart_account)",
        'e.invoke_contract::<u32>(&id, &soroban_sdk::Symbol::new(&e, "calculate_weight"), (&signers, &context_rule, &smart_account).into_val(&e))')
    source = re.sub(r"\b(install|uninstall|enforce|get_threshold|set_threshold|get_signer_weights|set_signer_weight)\(&e, ", r"client.\1(", source)
    source = source.replace("client.get_threshold(context_rule.id,", "client.get_threshold(&context_rule.id,")
    source = re.sub(r"client.set_threshold\((\d+),", r"client.set_threshold(&\1,", source)
    source = re.sub(r"client.set_signer_weight\(([^,]+), (\d+),", r"client.set_signer_weight(\1, &\2,", source)
    source = source.replace("get_spending_limit_data(&e, context_rule.id,", "client.get_spending_limit_data(&context_rule.id,")
    source = source.replace("set_spending_limit(&e, ", "client.set_spending_limit(&")
    (crate / "src/test.rs").write_text(source)
    with (crate / "src/lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)] mod test;\n")


def account_auth_tests(tree, src):
    # The auth-entry tests seed rules directly via the native package in an
    # empty account's storage. Keep that independent SDK storage writer.
    package = tree / "packages/accounts"
    tests = package / "tests"
    tests.mkdir(exist_ok=True)
    helper = tests / "account.soro"
    helper.write_text(re.sub(r"    init\(signers:.*?\n    }", "    init() { checks.init() }",
                             fixture_source(tree, src), count=1, flags=re.S))
    compile_module(helper)
    source = (package / "src/smart_account/test/auth_entries.rs").read_text()
    source = source.replace("use crate::{", "use stellar_accounts::{")
    source = source.replace("e.register(SmartAccountContract, ())",
                            'e.register(include_bytes!("account.wasm").as_slice(), ())')
    (tests / "soro_auth_entries.rs").write_text(source)
    signed = run("cargo", "test", "--locked", "--manifest-path", package / "Cargo.toml",
               "--test", "soro_auth_entries", "--", "--include-ignored", stdout=subprocess.PIPE).stdout
    entries = passed_tests(signed)
    storage = passed_tests(account_storage_tests(package, helper, run), filtered=True)
    if not entries or not storage or set(entries).intersection(storage):
        raise ValueError("missing or duplicate account package tests")
    return entries + storage


def webauthn_tests(tree, crate, src):
    # Internal flag and challenge validators have standalone package tests.
    # Export them only from a disposable build.
    helper = crate / "validators.soro"
    helper.write_text(fixture_source(tree, src).replace("    view fn validate_", "    pub view fn validate_"))
    compile_module(helper)
    source = (tree / "packages/accounts/src/verifiers/test/webauthn.rs").read_text()
    source = source.replace("use crate::verifiers::{", """
use soroban_sdk::xdr::ToXdr;
mod validators { soroban_sdk::contractimport!(file = "validators.wasm"); }
use stellar_accounts::verifiers::{""")
    source = source.replace("let address = e.register(MockContract, ());", """
    let address = e.register(MockContract, ());
    let client = validators::Client::new(&e, &e.register(validators::WASM, ()));""")
    source = source.replace("validate_expected_type(&e, &client_data_json)",
        "client.validate_expected_type(&Bytes::from_slice(&e, client_data_json.type_field.as_bytes()))")
    source = source.replace("validate_challenge(&e, &client_data_json, &signature_payload)",
        "client.validate_challenge(&Bytes::from_slice(&e, client_data_json.challenge.as_bytes()), &signature_payload)")
    source = source.replace("validate_backup_eligibility_and_state(&e,", "validate_backup(&e,")
    source = re.sub(r"(validate_\w+)\(&e, flags\)", r"client.\1(&(flags as u32))", source)
    source = source.replace("verify(&e, &signature_payload, &key_data, &sig_data)",
        "client.verify(&signature_payload, &key_data.into(), &sig_data.to_xdr(&e))")
    source = re.sub(r"\b((?:batch_)?canonicalize_key)\(&e, ", r"client.\1(", source)
    (crate / "src/package_webauthn.rs").write_text(source)
    with (crate / "src/lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)] mod package_webauthn;\n")


def votes_tests(tree, crate):
    # Deploy the module directly to test the package's internal unit-moving
    # API without exposing it in the production voting tokens.
    module = tree / "soro/packages/openzeppelin/votes.soro"
    compile_module(module, crate / "votes.wasm")
    source = (tree / "packages/governance/src/votes/test.rs").read_text()
    source = re.sub(r"use crate::votes::\{[^}]+\};",
        'mod votes { soroban_sdk::contractimport!(file = "votes.wasm"); }', source)
    source = source.replace("e.mock_all_auths();", "e.mock_all_auths_allowing_non_root_auth();")
    source = source.replace("let (e, contract_address) = setup_env();", """
    let (e, contract_address) = setup_env();
    let votes = votes::Client::new(&e, &e.register(votes::WASM, ()));""")
    source = source.replace("get_total_supply(&e)", "votes.get_total_supply()")
    source = source.replace("get_checkpoint(&e, &CheckpointType::Account(alice.clone()), 0)",
                            "votes.get_checkpoint(&Some(alice.clone()), &0)")
    source = re.sub(r"\b(get_votes|get_delegate|get_voting_units|num_checkpoints|delegate)\(&e, ", r"votes.\1(", source)
    source = re.sub(r"get_votes_at_checkpoint\(&e, (&\w+), (\d+)\)", r"votes.get_votes_at_checkpoint(\1, &\2)", source)
    source = source.replace("get_total_supply_at_checkpoint(&e, ", "votes.get_total_supply_at_checkpoint(&")
    source = re.sub(r"transfer_voting_units\(&e, ([^,]+), ([^,]+), ([^)]+)\)",
        r"votes.transfer_voting_units(&\1.cloned(), &\2.cloned(), &\3)", source)
    source = source.replace("&None.cloned()", "&None")
    (crate / "src/package_votes.rs").write_text(source)
    with (crate / "src/lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)] mod package_votes;\n")


def original_references(tree, key, pins, failures):
    """Build in dependency order before installing SDK 30 or adapting tests."""
    for case, _, _ in CASES[key]:
        if case not in pins or case == oz_upgrade.CASE:
            # The registry selector independently builds both original releases.
            continue
        with attempt(failures, f"{case}: original release"):
            wasm = sdk30.build_wasm(tree / case / "Cargo.toml", tree / "original")
            sdk30.verify(wasm, pins[case])
            dest = OUT / "matched" / case
            dest.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(wasm, dest / "upstream.wasm")
            install_verifier(tree, case, wasm)


def install_verifier(tree, case, wasm):
    # privacy-pools imports the verifier from the workspace target.
    if case == "groth16_verifier/contracts/bls12_381_verifier":
        shared = tree / "groth16_verifier/target/wasm32v1-none/release"
        shared.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, shared / wasm.name)


def sdk_workspace(case):
    workspace = case.split("/", 1)[0]
    if workspace == "examples":
        return "oz"
    if workspace in {"groth16_verifier", "privacy-pools"}:
        return workspace
    return None


def sdk_graph(tree, case):
    workspace = sdk_workspace(case)
    if workspace:
        return sdk30.test_host(tree if workspace == "oz" else tree / workspace, workspace)
    crate = tree / case
    lock = next(path / "Cargo.lock" for path in (crate, *crate.parents)
                if path.is_relative_to(tree) and (path / "Cargo.lock").is_file())
    sdk30.require_test_host(lock)
    return nullcontext()


def sdk_reference(tree, case, name, symbol, *, cached, packages, pins):
    crate = tree / case
    manifest = crate / "Cargo.toml"
    package = tomllib.loads(manifest.read_text())["package"]["name"].replace("-", "_")
    artifact = package + ".wasm"
    registry = oz_upgrade.select_registry(case, name, symbol, artifact, PINS["oz"][1])
    if registry is not None:
        sdk30.verify(registry, oz_upgrade.WASM[oz_upgrade.CANONICAL])
    # Keep identically named artifacts in their own crates. Downstream
    # contractimport! clients expect to find the Rust dependency at this path.
    reference = crate / "target/wasm32v1-none/release" / artifact
    reference.parent.mkdir(parents=True, exist_ok=True)
    retained = OUT / "matched" / case / "reference.wasm"
    if cached:
        shutil.copyfile(retained, reference)
    else:
        # Separate workspaces can produce identically named WASMs or rlibs.
        target = None
        if package in packages or case == "examples/upgradeable/v1":
            target = tree / "isolated" / case
        packages.add(package)
        with sdk_graph(tree, case):
            sdk30.build_wasm(manifest, reference.parent, target)
    if case in pins:
        sdk30.verify(reference, pins[case])
    run("wasm-tools", "validate", reference)
    if not cached:
        retained.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(reference, retained)
    install_verifier(tree, case, reference)
    return reference


def production_pair(tree, case, name, symbol, reference, sizes):
    src = tree / f"soro/examples/{name}.soro"
    binary = compile_module(src)
    bindings = {symbol: binary} if symbol else {}
    # Both governance workspaces keep their integration tests in the token crate.
    if case == "examples/fungible-governor/token":
        bindings["GovernorContract"] = src.with_name("governor.wasm")
    if case == "examples/fungible-governor-timelock/token":
        bindings["GovernorTimelockContract"] = src.with_name("governor_timelock.wasm")
        bindings["TimelockController"] = src.parent.parent / "timelock_controller/timelock_controller.wasm"
    if case == "workspace/contract_b":
        bindings["ContractA"] = src.with_name("contract_a.wasm")
    if case == "deep_contract_auth":
        bindings.update(ContractB=binary, ContractC=binary)
    for wasm in {binary, *bindings.values()}:
        run("wasm-tools", "validate", wasm)
    actual = exports(binary)
    expected = exports(reference)
    if not expected or actual != expected:
        raise SystemExit(f"{case}: review mismatched exports: {actual ^ expected}")
    pair = (binary, reference)
    row = Artifact(case, [p.stat().st_size for p in pair], [sha256(p.read_bytes()).hexdigest() for p in pair])
    row.check(case)
    if case == oz_upgrade.CASE:
        oz_upgrade.check(row.sha256 == [SHA256["oz_verifier_soro"], SHA256["oz_verifier_sdk30"]],
                         "registry pair changed; review the pinned parity decisions")
    print("SIZE", case, *row.full, *row.sha256, flush=True)
    sizes.append(dict(version=1, sequence=len(sizes), **asdict(row)))
    return src, bindings


def replay_tests(tree, case, symbol, src, bindings, reference):
    # Test imports temporarily replace SDK dependencies, even when the test
    # adapter or Cargo fails. Later cases must see the original Rust artifacts.
    imports = {}
    try:
        return run_client(tree, case, symbol, src, bindings, reference, imports)
    finally:
        for dependency, original in imports.items():
            if original is None:
                dependency.unlink(missing_ok=True)
            else:
                dependency.write_bytes(original)


def run_client(tree, case, symbol, src, bindings, reference, imports):
    crate = tree / case
    manifest = crate / "Cargo.toml"
    binary = src.with_suffix(".wasm")
    if case == "token":
        # Mirror the SDK's #[cfg(test)] accessor only for the upstream test client.
        helper = crate / "token_test.soro"
        helper.write_text(src.read_text().rstrip().removesuffix("}") + """
    pub view fn get_allowance(from: Address, spender: Address) -> AllowanceValue? {
        return read approvals[AllowanceDataKey(from: from, spender: spender)]
    }
}
""")
        bindings[symbol] = compile_module(helper)
    if symbol == "":
        return []
    for path in (crate / "src").rglob("*.rs"):
        for prefix, relative in re.findall(r'(file\s*=|include_bytes!\()\s*"([^"]+\.wasm)"', path.read_text()):
            dependency = ((path.parent if prefix.startswith("include") else crate) / relative).resolve()
            if not dependency.is_relative_to(tree):
                raise SystemExit(f"unexpected external WASM path: {relative}")
            if case == "examples/multisig-smart-account/factory":
                source = {"multisig_account_example": "openzeppelin/multisig_smart_account/multisig_account"}[dependency.stem]
            elif case == "examples/confidential/factory":
                source = {"confidential_allowlist_policy_example": "openzeppelin/confidential/allowlist_policy",
                          "confidential_compliant_token_example": "openzeppelin/confidential/compliant_token"}[dependency.stem]
            elif case.startswith("examples/upgradeable/"):
                source = "openzeppelin/upgradeable/" + {
                    "upgradeable_lazy_v2_example": "lazy_v2",
                    "upgradeable_v1_example": "upgradeable_v1",
                    "upgradeable_v2_example": "upgradeable_v2",
                }[dependency.stem]
            else:
                child = {"import_ark_bn254": "import_ark_bn254",
                         "privacy-pools/contract": "groth16_verifier/contracts/bls12_381_verifier",
                         "atomic_multiswap": "atomic_swap", "increment_with_pause": "pause",
                         "cross_contract/contract_b": "cross_contract/contract_a", "deployer/deployer": "deployer/contract",
                         "upgradeable_contract/old_contract": "upgradeable_contract/new_contract"}[case]
                source = STELLAR_PORTS[child]
            if dependency not in imports:
                imports[dependency] = dependency.read_bytes() if dependency.exists() else None
            dependency.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(tree / f"soro/examples/{source}.wasm", dependency)
    if case == "atomic_multiswap":
        child = tree / f"soro/examples/{STELLAR_PORTS['atomic_swap']}.wasm"
        if len(imports) != 1 or next(iter(imports)).read_bytes() != child.read_bytes():
            raise SystemExit("atomic_multiswap: missing or mismatched atomic_swap import")
    test_args = ["--tests"]
    if case == "examples/multisig-smart-account/webauthn-verifier":
        webauthn_tests(tree, crate, src)
    if case == "examples/rwa/token":
        rwa_tests(tree, crate, fixture_source(tree, src))
    if case == "examples/timelock-controller":
        timelock_tests(tree, crate)
    if case == "examples/fungible-votes":
        votes_tests(tree, crate)
    if case == "examples/multisig-smart-account/ed25519-verifier":
        manifest, test_args = ed25519_tests(tree, binary)
    elif case == "examples/multisig-smart-account/threshold-policy":
        policy_tests(tree, crate, binary, "simple_threshold", "ThresholdPolicyContract")
    elif case == "examples/multisig-smart-account/weighted-threshold-policy":
        policy_tests(tree, crate, binary, "weighted_threshold", "WeightedThresholdPolicyContract")
    elif case == "examples/multisig-smart-account/spending-limit-policy":
        policy_tests(tree, crate, binary, "spending_limit", "SpendingLimitPolicyContract")
    elif symbol is None and not any(p.read_bytes() == binary.read_bytes() for p in imports):
        raise SystemExit(f"{case}: no Soro WASM imported")
    replacements = set()
    if case == "other_custom_types":
        # Upstream ships src/test.rs without declaring it in lib.rs.
        with (crate / "src/lib.rs").open("a") as lib:
            lib.write("\n#[cfg(test)] mod test;\n")
    for path in sorted(p for folder in ("src", "tests") for p in (crate / folder).rglob("*.rs")):
        text = path.read_text()
        if case == "ttl" and path.name == "test.rs":
            # A native test contract has no ContractCode entry. Restoring a
            # real WASM also restores that entry, on both SDK and Soro.
            original = "assert_eq!(resources.write_entries, 2);"
            if text.count(original) != 1:
                raise SystemExit("upstream TTL restoration assertion changed")
            text = text.replace(original, "assert_eq!(resources.write_entries, 3);")
        # Keep native mocks in place, and use the Soro dependency for the
        # workspace example, which registers its sibling by Rust type.
        for contract, wasm in bindings.items():
            pattern = rf"(\.(?:register\(|register_at\([^,]+,)\s*)(?:crate::)?{contract}\s*(?:\{{\s*\}})?(?=\s*,)"
            text, n = re.subn(pattern, lambda m: m[1] + f'include_bytes!(r"{wasm}").as_slice()', text)
            if n:
                replacements.add(contract)
        path.write_text(text)
    if replacements != bindings.keys():
        raise SystemExit(f"{case}: missing registrations {bindings.keys()-replacements}")
    if case == "ttl":
        test = crate / "src/test.rs"
        soro = test.read_text()
        if str(binary) not in soro:
            raise ValueError("ttl: missing WASM registration")
        test.write_text(soro.replace(str(binary), str(reference)))
        try:
            sdk = run("cargo", "test", "--locked", "--manifest-path", manifest, "--lib",
                      stdout=subprocess.PIPE)
            print(sdk.stdout, flush=True)
        finally:
            test.write_text(soro)
    result = subprocess.run(["cargo", "test", "--locked", "--manifest-path", manifest,
                 *test_args, "--", "--include-ignored"], text=True, stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    # Both verifier crates run an empty library plus integration test binaries.
    targets = {"groth16_verifier/contracts/bls12_381_verifier": 5,
               "groth16_verifier/contracts/bn254_verifier": 3}
    tests = passed_tests(result.stdout, targets=targets.get(case, 1))
    if not tests:
        raise SystemExit(f"{case}: no tests ran")
    if case == "ttl" and sorted(passed_tests(sdk.stdout)) != sorted(tests):
        raise ValueError("ttl: SDK and Soro test inventories differ")
    if case == "examples/confidential/compliant-token":
        output = confidential_tests(tree, fixture_source(tree, src), run)
        package_tests = passed_tests(output, filtered=True)
        if not package_tests:
            raise SystemExit("no confidential package tests ran")
        tests.extend("package::" + test for test in package_tests)
    if case == "examples/multisig-smart-account/account":
        tests.extend("auth_entries::" + test for test in account_auth_tests(tree, src))
    print(f"PASS {case} {len(tests)}: {', '.join(tests)}", flush=True)
    return sorted(tests)


def reference_cache(key):
    cases = CASES[key]
    migrated = {case for case, _, _ in cases if sdk_workspace(case)}
    original = sdk30.pins(ROOT / f"conformance/{key}-upstream.txt")
    matched = sdk30.pins(ROOT / f"conformance/{key}-sdk30.txt")
    extra = {VOTES} if key == "oz" else set()
    if migrated != original.keys() or migrated | extra != matched.keys():
        raise SystemExit(f"{key}: wrong SDK 30 migration inventory")
    matched = {case: matched[case] for case in original}
    root = OUT / "matched"
    stamp_path = root / f".stamp-{key}"
    locks = sorted({sdk_workspace(case) for case in migrated})
    inputs = [Path(sdk30.__file__), *(sdk30.LOCKS / f"{name}.lock" for name in locks)]
    if key == "oz":
        inputs.extend([Path(oz_replay.__file__), Path(oz_upgrade.__file__)])
    stamp = tool_stamp(__file__, PINS[key][1], cases, original, matched, inputs=inputs)
    references = [root / case / "reference.wasm" for case, _, _ in cases]
    outputs = references + [root / case / "upstream.wasm" for case in original]
    return stamp_path, stamp, outputs, original, matched


def references_cached(path, stamp, outputs, original, matched):
    if not cache_matches(path, stamp, outputs):
        return False
    for file, pins in (("upstream.wasm", original), ("reference.wasm", matched)):
        for case, digest in pins.items():
            sdk30.verify(path.parent / case / file, digest)
    return True


@contextmanager
def build_environment(key):
    saved = {k: os.environ.get(k) for k in (
        "CARGO_TARGET_DIR", "CARGO_BUILD_BUILD_DIR", "CARGO_PROFILE_DEV_DEBUG",
        "CARGO_PROFILE_TEST_DEBUG", "CARGO_INCREMENTAL",
    )}
    os.environ.update(build_dirs(OUT / f"replay-build-{key}"))
    os.environ.setdefault("CARGO_PROFILE_DEV_DEBUG", "0")
    os.environ.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    os.environ.setdefault("CARGO_INCREMENTAL", "0")
    try:
        yield
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def ready(name):
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as file:
            print(f"{name}=true", file=file)


def prepare_references(tree, key, rebuild, stack, failures):
    """Finish SDK dependency builds before any client adapter edits the tree."""
    cache = reference_cache(key)
    stamp_path, stamp, outputs, original, matched = cache
    cached = not rebuild and references_cached(*cache)
    if not cached:
        stamp_path.unlink(missing_ok=True)
        original_references(tree, key, original, failures)
    packages = set()
    prepared = {}
    for case, name, symbol in CASES[key]:
        with attempt(failures, f"{case}: SDK reference"):
            workspace = tree
            if case == oz_upgrade.CASE:
                # The token adapter changes the package tests. Give the
                # registry its own pristine archive and lock-only upgrade.
                oz_upgrade.prepare(rebuild)
                ready("selector")
                workspace = stack.enter_context(scratch("replay-registry", OUT))
                extract_archive("oz", workspace)
                shutil.copytree(tree / "soro", workspace / "soro", copy_function=shutil.copyfile)
                oz_replay.prepare_registry(workspace)
            reference = sdk_reference(workspace, case, name, symbol, cached=cached,
                                      packages=packages, pins=matched)
            prepared[case] = workspace, reference
            if case == oz_upgrade.CASE:
                ready("registry")
    if not failures:
        stamp_path.parent.mkdir(parents=True, exist_ok=True)
        stamp_path.write_text(artifact_stamp(stamp, outputs))
        ready("references")
    return prepared


def replay_suite(tree, key, rebuild_reference=False):
    results = {}
    sizes = []
    failures = []
    with build_environment(key), ExitStack() as stack:
        prepared = prepare_references(tree, key, rebuild_reference, stack, failures)
        for case, name, symbol in CASES[key]:
            if case not in prepared:
                continue  # The reference failure already blocks publication.
            workspace, reference = prepared[case]
            with attempt(failures, f"{case}: replay"):
                src, bindings = production_pair(workspace, case, name, symbol, reference, sizes)
                if case == oz_upgrade.CASE:
                    tests = oz_replay.replay_registry(workspace, src, reference, run)
                else:
                    with sdk_graph(workspace, case):
                        tests = replay_tests(workspace, case, symbol, src, bindings, reference)
                results[case] = (name, tests)
    if failures:
        raise ExceptionGroup(f"incomplete {key} replay", failures)
    return results, sizes


def inventory(tree, key, results):
    """Require an explicit replay or dependency for every upstream cdylib."""
    base = tree / "examples" if key == "oz" else tree
    lines = []
    for manifest in sorted(base.rglob("Cargo.toml")):
        lib = tomllib.loads(manifest.read_text()).get("lib", {})
        if "cdylib" not in lib.get("crate-type", []):
            continue
        case = manifest.parent.relative_to(tree).as_posix()
        if case not in results:
            raise SystemExit(f"{case}: missing replay case")
        name, tests = results.pop(case)
        lines.append(f"{case}\t{name}.soro\t{len(tests) or 'dependency'}")
        lines.extend(f"  {test}" for test in tests)
    if results:
        raise SystemExit(f"unlisted contracts: {list(results)}")
    return "\n".join(lines) + "\n"


def publish(evidence, run_id, key, report, sizes):
    pending = evidence.with_suffix(".tmp")
    with pending.open("x") as file:
        print(json.dumps(dict(version=1, **replay_header(run_id, key, report))), file=file)
        for row in sizes:
            print(json.dumps(row), file=file)
    pending.replace(evidence)


def main(args):
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--run", default=uuid4().hex, help="fresh ID shared by both replay suites")
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--rebuild-reference", action="store_true")
    parser.add_argument("suites", nargs="*")
    options = parser.parse_intermixed_args(args)
    rebuild_reference = options.rebuild_reference
    outputs = {}
    for key in options.suites or REPOS:
        if key not in REPOS:
            raise SystemExit(f"Unknown replay suite: {key}")
        if key in outputs:
            raise SystemExit(f"Duplicate replay suite: {key}")
        outputs[key] = replay_path(ROOT, options.run, key)
    # Reserve every suite before building. A retry must use a new run ID;
    # it cannot replace evidence already being read by status or uploaded.
    for evidence in outputs.values():
        evidence.parent.mkdir(parents=True)
    print(f"Replay run: {options.run}", flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    # Resolve the CLI before replay_suite redirects Cargo to the SDK workspace.
    soro_cli()
    failures = []
    for key, evidence in outputs.items():
        with attempt(failures, key), scratch(f"replay-{key}", OUT) as tree:
            extract_archive(key, tree)
            # Never read stale local WASMs or overwrite a developer's build.
            for folder in ("examples", "packages"):
                shutil.copytree(ROOT / folder, tree / "soro" / folder,
                                copy_function=shutil.copyfile,
                                ignore=shutil.ignore_patterns("*.wasm", "target"))
            # Package-level helper contracts are built inside the SDK workspace.
            if key == "oz":
                (tree / "packages/openzeppelin").symlink_to(tree / "soro/packages/openzeppelin")
            results, sizes = replay_suite(tree, key, rebuild_reference=rebuild_reference)
            report = inventory(tree, key, results)
            path = ROOT / f"conformance/{key}-tests.txt"
            if options.update:
                path.write_text(report)
            elif report != path.read_text():
                raise SystemExit(f"{key}: upstream coverage changed; review before --update")
            publish(evidence, options.run, key, report, sizes)
    if failures:
        raise ExceptionGroup("failed replay suites", failures)


if __name__ == "__main__":
    os.chdir(ROOT)
    main(sys.argv[1:])
