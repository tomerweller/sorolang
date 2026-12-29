//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
#[cfg(test)]
use hex::decode as hex;
#[cfg(test)]
use sha2::{Digest, Sha256};
#[cfg(test)]
use soro::harness::{
    Call, CallMode, Code, Entries, Entry, Inputs, Nested, Program, RawLedger, Storage, Stored,
    Test, XDR_LIMITS, address, callback_resources, compile_contract, contract, default_contract_id,
    default_deployer, default_preimage, err, format_scval, format_scvals, frame_identity,
    instance_key, invocation_costs as costs, nested, object, read_suite, snapshot, symbol, values,
    vector, xdr,
};
#[cfg(test)]
use soro_compiler::{
    format_error, ir,
    syntax::{self, Expr, test_helpers::helper},
    wasm_bytes::{self, protocol as wasm_protocol},
};
#[cfg(test)]
use soroban_env_host::{Env, EnvBase, Host, Symbol, TryFromVal, Val, xdr::*};
#[cfg(test)]
use std::{
    cell::RefCell,
    collections::BTreeMap,
    path::{Path, PathBuf},
    rc::Rc,
    sync::OnceLock,
};

#[cfg(test)]
type Result<T> = std::result::Result<T, String>;

// When invoked via `cargo test -p soro-conformance`, Cargo sets CWD to this
// crate's manifest directory. When an external harness (such as
// `examples/pagebook/compare.py` or `conformance/oz_checkpoints.py`) runs the
// prebuilt test binary inside a scratch workspace, CWD is that workspace.
#[cfg(test)]
fn work_root() -> &'static Path {
    static ROOT: OnceLock<PathBuf> = OnceLock::new();
    ROOT.get_or_init(|| {
        let cwd = std::env::current_dir().unwrap();
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        if cwd == manifest || cwd.canonicalize().ok() == manifest.canonicalize().ok() {
            manifest.parent().unwrap().parent().unwrap().to_path_buf()
        } else {
            cwd
        }
    })
}

#[cfg(test)]
fn repo_path(path: impl AsRef<Path>) -> PathBuf {
    let path = path.as_ref();
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        work_root().join(path)
    }
}

#[cfg(test)]
mod allocation;
#[cfg(test)]
mod callback;
#[cfg(test)]
pub(crate) mod children;
#[cfg(test)]
mod deposits;
#[cfg(test)]
pub(crate) mod evidence;
#[cfg(test)]
use evidence::{Comparison, Costs, Disposition, Journal, Record, Row};
#[cfg(test)]
mod liquidity;
#[cfg(test)]
mod pins;
#[cfg(test)]
mod roles;
#[cfg(test)]
use roles::{Implementations, Side};
#[cfg(test)]
mod stock;
#[cfg(test)]
mod ultrahonk;
#[cfg(test)]
mod upgrades;

#[cfg(test)]
const NUMBERED_SWAP: &str = "examples/swap/swap.soro";
#[cfg(test)]
const SDK_SWAP: &str = "examples/soroban-examples/atomic_swap/sdk_swap.soro";

#[cfg(test)]
fn measure(
    wasm: &[u8],
    root: &Path,
    case: &str,
    schema: &ir::Contract,
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut test = Test::new(wasm, schema, root)?;
    test.paired_meter = true;
    test.entries = Some(Default::default());
    test.paired_deployment = roles::deployment(case);
    if case == "import_ark_bn254" {
        // The SDK fixture exceeds the default per-invocation budget.
        // Meter both sides without a ceiling, as in its upstream test.
        test.h.set_invocation_resource_limits(None).map_err(err)?;
    }
    for check in checks {
        // Optimized SDK logging is compiled out.
        if case == "logging"
            && let syntax::ExprKind::Assert(cond) = &check.kind
            && let syntax::ExprKind::Binary {
                op: syntax::BinaryOp::Eq,
                left,
                ..
            } = &cond.kind
            && matches!(
                &left.kind,
                syntax::ExprKind::NamespacedCall {
                    ns: syntax::Namespace::Env,
                    name,
                    ..
                } if name == helper::logs
            )
        {
            continue;
        }
        test.step(check)?;
    }
    test.verify_mocks()?;
    // AMM traces measure the original root, never a fixture or replacement.
    if case.starts_with("aquarius_") || case.starts_with("soroswap_") {
        let expected = Hash(Sha256::digest(wasm).into());
        for call in &test.calls {
            if call.implementation.as_ref() != Some(&expected) {
                return Err(format!("{} ran a different AMM implementation", call.name));
            }
        }
    }
    Ok(test.calls)
}

#[test]
fn only_direct_calls_inherit_the_asserted_value() {
    let root = Path::new(".");
    let suite = syntax::SuiteSource::inline(
        r#"
        contract List { pub fn values() -> [u32] { return [7] } }
        test "list" {
            assert values().length == 1
            assert values()[0] == 7
            assert values() == [7]
        }"#
        .into(),
    )
    .parse(root)
    .unwrap();
    let p = compile_contract(suite.contract).unwrap();
    let calls = measure(&p.wasm, root, "list", &p.schema, &suite.tests[0].checks).unwrap();
    let [_, length, index, direct] = calls.as_slice() else {
        panic!("expected deployment and three calls")
    };
    assert_eq!(length.expectation.1, "success");
    assert_eq!(index.expectation.1, "success");
    assert_eq!(direct.expectation.1, xdr(&direct.outcome));
}

#[test]
fn paired_failures_require_identical_physical_ttls() {
    let root = Path::new(".");
    let suite = syntax::SuiteSource::inline(
        r#"contract C { pub fn reject() { check false else trap } }
        test "archived" {
            ttl_limits(5, 5, 100)
            ledger(1, 1u64)
            init()
            ledger(10, 10u64)
            assert fails(reject()) != unit
        }"#
        .into(),
    )
    .parse(root)
    .unwrap();
    let p = compile_contract(suite.contract).unwrap();
    let Err(error) = measure(&p.wasm, root, "c", &p.schema, &suite.tests[0].checks) else {
        panic!("unexpected rollback credit for changed TTLs");
    };
    assert!(
        error.contains("reject: failed invocation changed storage"),
        "{error}"
    );
}

#[test]
fn fixture_calls_keep_the_executing_schema_outside_the_meter() {
    let root = Path::new(".");
    let suite = syntax::SuiteSource::inline(
        r#"
        contract List {
            struct Row { length: u32 }
            pub fn row() -> Row { return Row(length: 99) }
            pub fn ids() -> [u64] { return [] }
        }
        test "record" {
            init()
            deploy(address(2), "self")
            assert invoke_at(address(2), 'row').length == 99
        }
        test "vector" {
            deploy(address(2), "self")
            assert !(1 in invoke_at(address(2), 'ids'))
        }"#
        .into(),
    )
    .parse(root)
    .unwrap();
    let p = compile_contract(suite.contract).unwrap();
    let run = |i: usize| measure(&p.wasm, root, "list", &p.schema, &suite.tests[i].checks);
    let calls = run(0).unwrap();
    assert_eq!(calls.len(), 1);
    assert!(calls[0].deployment);
    let error = run(1).err().unwrap();
    assert!(error.contains("cannot compare u64 and u32"), "{error}");
}

#[test]
fn suite_parsing_checks_the_root_before_metering() {
    let root = Path::new(".");
    let contract = "contract Example { pub fn ping() {}";
    let tests = "} test \"ping\" { assert ping() == unit }";
    let inline = syntax::SuiteSource::inline(format!("{contract}\n{tests}"));
    assert!(inline.parse(root).is_ok());
    let input = syntax::SuiteSource::new(contract.into(), Some(tests));
    let error = input.parse(root).err().unwrap();
    assert!(
        error.contains("incomplete contract before companion"),
        "{error}"
    );
}

#[test]
fn code_expiry_is_observed_across_rollback_renewal_and_negative_controls() {
    let dir = std::env::temp_dir().join(format!("soro-code-ttl-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = "contract Expiry {
        errors { Denied = 1 }
        pub fn renew(ok: bool) {
            extend instance to 10000 threshold 5000
            check ok else Denied
        }
    }";
    std::fs::write(dir.join("child.soro"), src).unwrap();
    let parsed = syntax::parse(src, &dir).unwrap();
    let p = compile_contract(parsed).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, &dir).unwrap();
    let id = t.current.clone();
    t.invoke(&id, None, &[], CallMode::Normal).unwrap();
    // Upload happens before the constructor snapshot; root code entry is normalized to None.
    assert!(t.calls[0].before.is_empty());
    assert!(t.calls[0].before_code.contains_key(&None));
    assert_eq!(t.calls[0].before_code, t.calls[0].code);
    t.invoke(
        &id,
        Some("renew"),
        &[ScVal::Bool(false)],
        CallMode::ExpectFail,
    )
    .unwrap();
    t.invoke(&id, Some("renew"), &[ScVal::Bool(true)], CallMode::Normal)
        .unwrap();
    assert_eq!(t.calls[1].before_code, t.calls[1].code);
    assert_eq!(t.calls[2].before_code, t.calls[1].code);
    assert!(t.calls[2].code[&None] > t.calls[2].before_code[&None]);
    assert_eq!(t.calls[2].code[&None], Some(t.calls[2].ledger + 10000));

    // Failed constructor rolls back storage and preserves pre-constructor code TTL.
    let fail_init_src = "contract FailInit {
        errors { Bad = 1 }
        init() {
            extend instance to 10000 threshold 5000
            check false else Bad
        }
    }";
    let fail_parsed = syntax::parse(fail_init_src, &dir).unwrap();
    let p_fail = compile_contract(fail_parsed).unwrap();
    let mut t_fail = Test::new(&p_fail.wasm, &p_fail.schema, &dir).unwrap();
    let fail_id = t_fail.current.clone();
    t_fail
        .invoke(&fail_id, None, &[], CallMode::ExpectFail)
        .unwrap();
    assert!(t_fail.calls[0].before_code.contains_key(&None));
    assert_eq!(t_fail.calls[0].before_code, t_fail.calls[0].code);
    assert_eq!(t_fail.calls[0].before, t_fail.calls[0].storage);
    assert!(t_fail.calls[0].upgrade.is_none());

    // Shared-fixture logical code role: when a child fixture has identical bytes to
    // the Soro root, snapshot reports both the normalized root role (None) and the
    // dependency role (Some(root_hash)) with matching TTLs.
    let mut t_shared = Test::new(&p.wasm, &p.schema, &dir).unwrap();
    t_shared.paired_meter = true;
    let child_id = contract([5; 32]);
    let child = t_shared.dependency("child.soro").unwrap();
    t_shared
        .deploy_dependency(&child_id, &child, &[], CallMode::Normal)
        .unwrap();
    assert!(t_shared.calls.is_empty());
    let shared_id = t_shared.current.clone();
    t_shared
        .invoke(&shared_id, None, &[], CallMode::Normal)
        .unwrap();
    let root_hash = Hash(Sha256::digest(&p.wasm).into());
    assert!(t_shared.calls[0].code.contains_key(&None));
    assert_eq!(
        t_shared.calls[0].code.get(&None),
        t_shared.calls[0].code.get(&Some(root_hash.clone()))
    );

    // Negative control 1: pure ContractCode TTL difference (identical storage/outcomes) fails.
    let alt_src = "contract Expiry {
        errors { Denied = 1 }
        pub fn renew(ok: bool) {
            extend instance to 9000 threshold 5000
            check ok else Denied
        }
    }";
    let alt_parsed = syntax::parse(alt_src, &dir).unwrap();
    let p_alt = compile_contract(alt_parsed).unwrap();
    let mut t_alt = Test::new(&p_alt.wasm, &p_alt.schema, &dir).unwrap();
    let alt_id = t_alt.current.clone();
    t_alt.invoke(&alt_id, None, &[], CallMode::Normal).unwrap();
    t_alt
        .invoke(
            &alt_id,
            Some("renew"),
            &[ScVal::Bool(false)],
            CallMode::ExpectFail,
        )
        .unwrap();
    t_alt
        .invoke(
            &alt_id,
            Some("renew"),
            &[ScVal::Bool(true)],
            CallMode::Normal,
        )
        .unwrap();
    assert_eq!(t.calls[2].code[&None], Some(t.calls[2].ledger + 10000));
    assert_eq!(
        t_alt.calls[2].code[&None],
        Some(t_alt.calls[2].ledger + 9000)
    );
    let (rows, bad, missing) = compare_trace("expiry", "ttl-diff", &t.calls, &t_alt.calls);
    assert_eq!(rows.len(), 3, "completed calls must reach the journal");
    assert_eq!(rows[0].disposition, Disposition::Exact);
    assert_eq!(rows[1].disposition, Disposition::Exact);
    assert_eq!(rows[2].disposition, Disposition::Mismatch);
    assert!(bad.iter().any(|message| message.contains("post-code")));
    assert!(missing.is_empty());

    // Negative control 2: TTL-only mutation in post-code (with identical storage) fails.
    let mut ttl_only_a = Test::new(&p.wasm, &p.schema, &dir).unwrap();
    let mut ttl_only_b = Test::new(&p_alt.wasm, &p_alt.schema, &dir).unwrap();
    ttl_only_a
        .invoke(&ttl_only_a.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    ttl_only_b
        .invoke(&ttl_only_b.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    assert_eq!(ttl_only_a.calls[0].storage, ttl_only_b.calls[0].storage);
    ttl_only_a.calls[0].code.insert(None, Some(999999));
    let (rows, bad, missing) = compare_trace(
        "expiry",
        "code-ttl-only",
        &ttl_only_a.calls,
        &ttl_only_b.calls,
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].disposition, Disposition::Mismatch);
    assert!(bad.iter().any(|message| message.contains("post-code")));
    assert!(missing.is_empty());

    // Negative control 3: missing ContractCode entry (in pre-code or post-code) fails.
    let mut missing_code = Test::new(&p.wasm, &p.schema, &dir).unwrap();
    missing_code
        .invoke(&missing_code.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    missing_code.calls[0].code.remove(&None);
    let (rows, bad, _) = compare_trace(
        "expiry",
        "missing-post-code",
        &missing_code.calls,
        &ttl_only_b.calls,
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].disposition, Disposition::Mismatch);
    assert!(!bad.is_empty());
    let mut missing_pre_code = Test::new(&p.wasm, &p.schema, &dir).unwrap();
    missing_pre_code
        .invoke(
            &missing_pre_code.current.clone(),
            None,
            &[],
            CallMode::Normal,
        )
        .unwrap();
    missing_pre_code.calls[0].before_code.remove(&None);
    let (rows, bad, _) = compare_trace(
        "expiry",
        "missing-pre-code",
        &missing_pre_code.calls,
        &ttl_only_b.calls,
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].disposition, Disposition::Mismatch);
    assert!(!bad.is_empty());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn failed_comparisons_keep_earlier_and_later_journal_rows() {
    let root = Path::new(".");
    let contract = syntax::parse(
        "contract Sample { pub fn ping(n: u32) -> u32 { return n } }",
        root,
    )
    .unwrap();
    let p = compile_contract(contract).unwrap();
    let run = || {
        let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
        t.invoke(&t.current.clone(), None, &[], CallMode::Normal)
            .unwrap();
        for n in [7, 8] {
            t.invoke(
                &t.current.clone(),
                Some("ping"),
                &[ScVal::U32(n)],
                CallMode::Normal,
            )
            .unwrap();
        }
        t.calls
    };
    let mut a = run();
    let mut b = run();
    for call in &mut a {
        call.implementation = Some(Hash([1; 32]));
    }
    for call in &mut b {
        call.implementation = Some(Hash([2; 32]));
    }
    b[1].outcome = ScVal::U32(99);
    let (rows, bad, missing) = compare_trace("sample", "mixed", &a, &b);
    assert_eq!(missing, Vec::<String>::new());
    assert!(!bad.is_empty());
    assert_eq!(
        rows.iter().map(|row| row.disposition).collect::<Vec<_>>(),
        [
            Disposition::Exact,
            Disposition::Mismatch,
            Disposition::Exact
        ]
    );
    let dir = std::env::temp_dir().join(format!("soro-journal-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("journal.jsonl");
    let mut journal = Journal::recording(&path);
    journal.scenario(rows);
    journal.flush();
    let lines = std::fs::read_to_string(&path).unwrap();
    let records = lines
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(records.len(), 3);
    assert_eq!(
        records
            .iter()
            .map(|row| row["sequence"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1, 2]
    );
    assert_eq!(
        records
            .iter()
            .map(|row| row["ordinal"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1, 2]
    );
    assert_eq!(
        records
            .iter()
            .map(|row| row["disposition"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["EXACT", "MISMATCH", "EXACT"]
    );
    let _ = std::fs::remove_dir_all(&dir);
}

// Model an older SDK reference without building any Soro code for an old
// protocol. ping() returns the Soroban Val for U32(1).
#[cfg(test)]
fn pre22_reference() -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, CustomSection, ExportKind, ExportSection, Function, FunctionSection,
        Instruction, Module, TypeSection, ValType,
    };
    let mut m = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I64]);
    m.section(&types);
    m.section(FunctionSection::new().function(0));
    m.section(ExportSection::new().export("ping", ExportKind::Func, 0));
    let mut ping = Function::new([]);
    ping.instruction(&Instruction::I64Const((1 << 32) | 4))
        .instruction(&Instruction::End);
    m.section(CodeSection::new().function(&ping));
    m.section(&CustomSection {
        name: "contractenvmetav0".into(),
        data: [0u32, 20, 0].map(u32::to_be_bytes).concat().into(),
    });
    m.finish()
}

#[test]
fn real_deployment_meters_modern_and_pre22_without_charging_upload() {
    let root = Path::new(".");
    let src = "contract Sample { instance n: u32 init() { write n = 7 } }";
    let parsed = syntax::parse(src, root).unwrap();
    let p = compile_contract(parsed).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
    let id = t.current.clone();
    t.invoke(&id, None, &[], CallMode::Normal).unwrap();
    let call = &t.calls[0];
    let res = call.resources.as_ref().unwrap();
    assert!(call.cpu > 0 && call.memory > 0);
    assert_eq!(res.write_entries, 1);
    assert_eq!(res.persistent_entry_rent_bumps, 1);
    assert_eq!(res.temporary_entry_rent_bumps, 0);
    assert_eq!(
        format!(
            "{:?}",
            t.h.get_detailed_last_invocation_resources()
                .unwrap()
                .invocation
        ),
        "CreateContractEntryPoint"
    );
    assert_eq!(
        call.implementation,
        Some(Hash(Sha256::digest(&p.wasm).into()))
    );
    // Duplicate deployment at the default target must fail and preserve state.
    let dup = t.invoke(&id, None, &[], CallMode::ExpectFail).unwrap();
    assert_eq!(
        dup,
        ScVal::Error(ScError::Storage(ScErrorCode::ExistingValue))
    );
    assert_eq!(t.calls[1].before, t.calls[1].storage);

    // Pre-22 implicit deployment runs through real CreateContractV2 metering.
    let legacy_src =
        "contract Legacy { pub fn ping() -> u32 { return 1 } } test \"t\" { assert ping() == 1 }";
    let legacy = syntax::SuiteSource::inline(legacy_src.into())
        .parse(root)
        .unwrap();
    let checks = &legacy.tests[0].checks;
    let schema = compile_contract(legacy.contract).unwrap().schema;
    let sdk = pre22_reference();
    assert_eq!(sdk_protocol("governor_admin", &sdk), Ok(20));
    assert!(sdk_protocol("governor_admin", &p.wasm).is_err());
    let calls20 = measure(&sdk, root, "legacy", &schema, checks).unwrap();
    assert_eq!(calls20.len(), 2);
    assert!(calls20.iter().all(|call| call.inputs.protocol == 30));
    let deploy20 = &calls20[0];
    let res20 = deploy20.resources.as_ref().unwrap();
    assert_eq!(deploy20.name, "__constructor");
    assert!(deploy20.cpu > 0 && deploy20.memory > 0);
    assert_eq!(res20.write_entries, 1);
    assert_eq!(res20.persistent_entry_rent_bumps, 1);
    assert_eq!(res20.temporary_entry_rent_bumps, 0);
    assert_eq!(res20.write_bytes, 104);
    assert_eq!(
        deploy20.implementation,
        Some(Hash(Sha256::digest(&sdk).into()))
    );
    assert_eq!(calls20[1].name, "ping");
    assert_eq!(calls20[1].outcome, ScVal::U32(1));

    // Pre-22 deployment rejects constructor arguments, rolls back, and still meters.
    let mut t20_bad = Test::new(&sdk, &schema, root).unwrap();
    let id20_bad = t20_bad.current.clone();
    let rej = t20_bad
        .invoke(&id20_bad, None, &[ScVal::U32(1)], CallMode::ExpectFail)
        .unwrap();
    assert_eq!(
        rej,
        ScVal::Error(ScError::Context(ScErrorCode::InvalidAction))
    );
    assert!(!t20_bad.has_instance(&id20_bad).unwrap());
    assert!(!t20_bad.calls[0].success);
    assert!(t20_bad.calls[0].resources.is_some());
    assert!(t20_bad.calls[0].cpu > 0);

    // Custom explicit IDs have no CreateContractV2 preimage: post-22 still meters
    // constructor execution, while pre-22 stays fail-closed (no upload substitution).
    let custom = contract([7; 32]);
    let mut t_custom30 = Test::new(&p.wasm, &p.schema, root).unwrap();
    t_custom30.current = custom.clone();
    t_custom30
        .invoke(&custom, None, &[], CallMode::Normal)
        .unwrap();
    assert_eq!(
        t_custom30.calls[0]
            .resources
            .as_ref()
            .unwrap()
            .write_entries,
        1
    );

    let mut t_custom20 = Test::new(&sdk, &schema, root).unwrap();
    t_custom20.current = custom.clone();
    t_custom20
        .invoke(&custom, None, &[], CallMode::Normal)
        .unwrap();
    assert!(t_custom20.calls[0].resources.is_none());
}

#[test]
fn deployment_auth_preserves_enforcing_mode_and_constructor_signers() {
    let root = Path::new(".");
    let src = "contract Guarded {
        instance owner: Address
        init(admin: Address) {
            auth admin
            write owner = admin
        }
        pub fn touch(caller: Address) {
            auth caller
        }
    }";
    let parsed = syntax::parse(src, root).unwrap();
    let p = compile_contract(parsed).unwrap();
    let admin = address(&contract([1; 32]));

    // Without mock_auth, CreateContractV2 must still reject constructor require_auth.
    let mut enforcing = Test::new(&p.wasm, &p.schema, root).unwrap();
    let id = enforcing.current.clone();
    let denied = enforcing
        .invoke(
            &id,
            None,
            std::slice::from_ref(&admin),
            CallMode::ExpectFail,
        )
        .unwrap();
    assert_eq!(
        denied,
        ScVal::Error(ScError::Context(ScErrorCode::InvalidAction))
    );
    assert!(!enforcing.has_instance(&id).unwrap());
    assert_eq!(enforcing.calls[0].inputs.auth_mode, "recording_root");

    // With mock_auth, constructor auth succeeds and keeps the admin signer entry.
    let mut recorded = Test::new(&p.wasm, &p.schema, root).unwrap();
    recorded.mock_auth().unwrap();
    let id = recorded.current.clone();
    recorded
        .invoke(&id, None, std::slice::from_ref(&admin), CallMode::Normal)
        .unwrap();
    assert!(recorded.calls[0].auth.iter().any(|(addr, inv)| {
        *addr == ScAddress::Contract(contract([1; 32]))
            && matches!(
                &inv.function,
                SorobanAuthorizedFunction::ContractFn(f)
                    if f.function_name.to_utf8_string_lossy() == "__constructor"
            )
    }));

    // The rejected symbol has no frame. It must neither inherit the previous
    // signer nor suppress fresh authorization on the following call.
    for signer in [2, 3] {
        let caller = contract([signer; 32]);
        recorded
            .invoke(&id, Some("touch"), &[address(&caller)], CallMode::Normal)
            .unwrap();
        let [(who, invocation)] = recorded.auth.as_slice() else {
            panic!("expected exactly one signer");
        };
        let call = recorded.calls.last().unwrap();
        let authorization = call.describe("auth");
        assert!(
            authorization.contains(&caller.to_string()),
            "{authorization}"
        );
        assert!(authorization.contains(&id.to_string()), "{authorization}");
        assert!(call.describe("storage").contains(&id.to_string()));
        assert_eq!(*who, ScAddress::Contract(caller));
        assert!(matches!(
            &invocation.function,
            SorobanAuthorizedFunction::ContractFn(f) if f.function_name.to_utf8_string_lossy() == "touch"
        ));
        if signer == 2 {
            recorded
                .invoke(&id, Some("__constructor"), &[], CallMode::ExpectFail)
                .unwrap();
            assert!(recorded.auth.is_empty());
        }
    }
    let duplicate = recorded
        .invoke(
            &id,
            None,
            std::slice::from_ref(&admin),
            CallMode::ExpectFail,
        )
        .unwrap();
    assert_eq!(
        duplicate,
        ScVal::Error(ScError::Storage(ScErrorCode::ExistingValue))
    );
    let failed = recorded.calls.last().unwrap();
    for call in &recorded.calls {
        assert_eq!(call.inputs.auth_mode, "recording");
        assert!(call.inputs.auth_entries.is_empty());
    }
    assert!(failed.deployment && !failed.success && failed.cpu > 0);
    assert_eq!(failed.before, failed.storage);
    assert_eq!(failed.before_code, failed.code);
    assert!(failed.auth.is_empty());

    // Enforcing mode must remain active for subsequent method calls after deployment.
    let no_auth_ctor = "contract OpenInit {
        pub fn touch(caller: Address) { auth caller }
    }";
    let open = syntax::parse(no_auth_ctor, root).unwrap();
    let p_open = compile_contract(open).unwrap();
    let mut t = Test::new(&p_open.wasm, &p_open.schema, root).unwrap();
    let id = t.current.clone();
    t.invoke(&id, None, &[], CallMode::Normal).unwrap();
    let method_denied = t
        .invoke(&id, Some("touch"), &[admin], CallMode::ExpectFail)
        .unwrap();
    assert_eq!(t.calls[0].inputs.auth_mode, "recording_root");
    assert_eq!(t.calls[1].inputs.auth_mode, "enforcing");
    assert_eq!(
        method_denied,
        ScVal::Error(ScError::Auth(ScErrorCode::InvalidAction))
    );
}

#[test]
fn strict_deployment_gates_reject_regressions_duplicates_and_unmetered_custom_ids() {
    let root = Path::new(".");
    let light_src = "contract Pair {
        pub fn ping() -> u32 { return 1 }
    }
    test \"t\" { assert ping() == 1 }";
    let heavy_src = "contract Pair {
        pub fn ping() -> u32 { return 1 }
        pub fn extra(a: u32, b: u32, c: u32, d: u32) -> u32 {
            return a + b + c + d + a * 3 + b * 5 + c * 7 + d * 11
        }
    }
    test \"t\" { assert ping() == 1 }";
    let suite = syntax::SuiteSource::inline(light_src.into())
        .parse(root)
        .unwrap();
    let checks = &suite.tests[0].checks;
    let heavy_c = syntax::parse(heavy_src, root).unwrap();
    let light = compile_contract(suite.contract).unwrap();
    let heavy = compile_contract(heavy_c).unwrap();
    assert_eq!(wasm_protocol(&light.wasm).unwrap(), 30);
    assert_eq!(wasm_protocol(&heavy.wasm).unwrap(), 30);
    assert!(wasm_protocol(&[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]).is_err());

    let a_light = measure(&light.wasm, root, "pair", &light.schema, checks).unwrap();
    let b_heavy = measure(&heavy.wasm, root, "pair", &light.schema, checks).unwrap();
    // Lighter Soro vs heavier reference passes strict deployment and method gates.
    let (rows, regressions, missing) = compare_trace("pair", "t", &a_light, &b_heavy);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(regressions.is_empty(), "{regressions:?}");
    assert!(rows.iter().any(|row| row.deployment));
    // A CPU saving must not obscure a memory regression.
    let mut more_memory = measure(&light.wasm, root, "pair", &light.schema, checks).unwrap();
    more_memory[1].resources.as_mut().unwrap().mem_bytes =
        b_heavy[1].resources.as_ref().unwrap().mem_bytes + 1;
    let (rows, bad, missing) = compare_trace("pair", "t", &more_memory, &b_heavy);
    assert!(missing.is_empty());
    assert_eq!(bad.len(), 1, "{bad:?}");
    assert!(bad[0].contains("#1 ping"));
    assert_eq!(rows.last().unwrap().disposition, Disposition::Mismatch);
    // Reversed (heavier Soro vs lighter reference) must flag a strict deployment regression.
    let (_, bad, missing) = compare_trace("pair", "t", &b_heavy, &a_light);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(
        bad.iter().any(|row| row.contains(" #0 __constructor ")),
        "{bad:?}"
    );
    // A segment following an approved call must retain its original ordinals
    // in both the journal and any failure diagnostics.
    let (rows, bad, _) = compare_trace_at("pair", "t", &b_heavy, &a_light, 4);
    assert_eq!(rows[0].ordinal, 4);
    assert!(bad.iter().any(|row| row.contains(" #4 __constructor ")));
    // Identical WASMs must be rejected even on __constructor.
    let (_, _, same) = compare_trace("pair", "t", &a_light, &a_light);
    assert!(
        same.iter()
            .any(|msg| msg.contains("__constructor expected distinct WASMs")),
        "{same:?}"
    );
    // Custom-ID pre-22 deployments remain fail-closed as unmetered constructors.
    let custom_src = "contract Pair {
        pub fn ping() -> u32 { return 1 }
    }
    test \"t\" {
        env::target(env::address(9))
        assert ping() == 1
    }";
    let custom = syntax::SuiteSource::inline(custom_src.into())
        .parse(root)
        .unwrap();
    let custom_checks = &custom.tests[0].checks;
    let a_custom = measure(&light.wasm, root, "pair", &light.schema, custom_checks).unwrap();
    let b_custom = measure(
        &pre22_reference(),
        root,
        "pair",
        &light.schema,
        custom_checks,
    )
    .unwrap();
    let (_, _, unmetered) = compare_trace("pair", "t", &a_custom, &b_custom);
    assert!(
        unmetered
            .iter()
            .any(|msg| msg.contains("unmetered constructor")),
        "{unmetered:?}"
    );

    // Constructor auth divergence is still caught after deployer-hash normalization.
    let auth_src = "contract AuthCtor {
        instance owner: Address
        init(admin: Address) {
            auth admin
            write owner = admin
        }
    }
    test \"t\" {
        mock auth
        assert env::init(env::address(1)) == unit
    }";
    let no_auth_src = "contract AuthCtor {
        instance owner: Address
        init(admin: Address) {
            write owner = admin
        }
    }";
    let auth = syntax::SuiteSource::inline(auth_src.into())
        .parse(root)
        .unwrap();
    let auth_checks = &auth.tests[0].checks;
    let no_auth_c = syntax::parse(no_auth_src, root).unwrap();
    let p_auth = compile_contract(auth.contract).unwrap();
    let p_no_auth = compile_contract(no_auth_c).unwrap();
    let calls_auth = measure(&p_auth.wasm, root, "auth", &p_auth.schema, auth_checks).unwrap();
    let calls_no_auth =
        measure(&p_no_auth.wasm, root, "auth", &p_auth.schema, auth_checks).unwrap();
    assert_ne!(calls_auth[0].auth, calls_no_auth[0].auth);
    let (rows, bad, _) = compare_trace("auth", "t", &calls_auth, &calls_no_auth);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].disposition, Disposition::Mismatch);
    assert!(!bad.is_empty());
}

#[test]
fn paired_observations_reject_shadow_exhaustion_but_keep_real_budget_errors() {
    let root = Path::new(".");
    let src = "contract Budget {
        view fn inc(n: u32, i: u32) -> u32 { return n + 1 }
        pub fn run(n: u32) -> u32 { return repeat(n, 0, inc) }
    }";
    let contract = syntax::parse(src, root).unwrap();
    let p = compile_contract(contract).unwrap();
    let deployed = || {
        let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
        t.paired_meter = true;
        t.invoke(&t.current.clone(), None, &[], CallMode::Normal)
            .unwrap();
        t
    };
    for (cpu, mem, flag) in [
        (1, 40 * 1024 * 1024, "shadow_cpu=true"),
        (100_000_000, 1, "shadow_memory=true"),
    ] {
        for mode in [CallMode::Normal, CallMode::Try, CallMode::ExpectFail] {
            let mut t = deployed();
            t.h.set_shadow_budget_limits(cpu, mem).unwrap();
            let failure = t
                .invoke(&t.current.clone(), Some("run"), &[ScVal::U32(1)], mode)
                .unwrap_err();
            assert!(failure.contains(flag), "{failure}");
            assert!(failure.contains("cpu=false memory=false"), "{failure}");
            assert_eq!(t.calls.len(), 1);
        }
    }
    let mut t = deployed();
    let id = t.current.clone();
    for mode in [CallMode::Try, CallMode::ExpectFail] {
        let error = t
            .invoke(&id, Some("run"), &[ScVal::U32(10_000_000)], mode)
            .unwrap();
        assert_eq!(
            error,
            ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit))
        );
        let call = t.calls.last().unwrap();
        assert!(call.cpu > 99_000_000 && !call.success);
        assert_eq!(call.before, call.storage);
        assert_eq!(call.before_code, call.code);
        assert_eq!(
            t.invoke(&id, Some("run"), &[ScVal::U32(1)], CallMode::Normal)
                .unwrap(),
            ScVal::U32(1)
        );
    }
}

#[test]
fn direct_constructor_symbol_calls_are_rejected_and_distinct_from_deployments() {
    let root = Path::new(".");
    let light_src = "contract Reserved {
        instance x: u32
        init(n: u32) { write x = n }
        pub fn get() -> u32 { return read x ?? 0 }
    }
    test \"t\" {
        assert env::init(7) == unit
        assert env::try_call('__constructor', 8) != unit
        _ = env::fails(env::invoke_at(self, '__constructor', 9))
        assert get() == 7
    }";
    let heavy_src = "contract Reserved {
        instance x: u32
        init(n: u32) { write x = n }
        pub fn get() -> u32 { return read x ?? 0 }
        pub fn extra(a: u32, b: u32, c: u32, d: u32) -> u32 {
            return a + b + c + d + a * 3 + b * 5 + c * 7 + d * 11
        }
    }";
    let suite = syntax::SuiteSource::inline(light_src.into())
        .parse(root)
        .unwrap();
    let checks = &suite.tests[0].checks;
    let heavy_c = syntax::parse(heavy_src, root).unwrap();
    let light = compile_contract(suite.contract).unwrap();
    let heavy = compile_contract(heavy_c).unwrap();

    let a = measure(&light.wasm, root, "reserved", &light.schema, checks).unwrap();
    let b = measure(&heavy.wasm, root, "reserved", &light.schema, checks).unwrap();
    assert_eq!(a.len(), 4);
    assert!(a[0].deployment && a[0].success && a[0].name == "__constructor");
    assert!(!a[0].auth.is_empty());
    for idx in [1, 2] {
        assert!(!a[idx].deployment);
        assert!(!a[idx].success);
        assert_eq!(a[idx].name, "__constructor");
        assert_eq!(
            a[idx].outcome,
            ScVal::Error(ScError::Context(ScErrorCode::InvalidAction))
        );
        assert!(a[idx].auth.is_empty() && a[idx].events.is_empty());
        assert!(a[idx].cpu > 0 && a[idx].cpu < a[0].cpu);
        assert_eq!(a[idx].before, a[idx].storage);
        assert_eq!(a[idx].before_code, a[idx].code);
        assert!(a[idx].upgrade.is_none());
    }
    assert!(!a[3].deployment && a[3].success && a[3].outcome == ScVal::U32(7));

    // In paired comparison, only the real deployment counts as a constructor row;
    // direct '__constructor' calls are metered as regular paired calls.
    let (rows, regressions, missing) = compare_trace("reserved", "t", &a, &b);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(regressions.is_empty(), "{regressions:?}");
    assert_eq!(rows.len(), 4);
    assert!(rows[0].deployment);
    assert!(rows[1..].iter().all(|row| !row.deployment));

    // Negative control: deployment flag divergence fails compare_trace even with the same name.
    let mut mismatched = a;
    mismatched[1].deployment = true;
    let (rows, bad, _) = compare_trace("reserved", "deployment-flag", &mismatched, &b);
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[1].disposition, Disposition::Mismatch);
    assert!(
        bad.iter()
            .any(|message| message.contains("deployment mismatch"))
    );
}

#[cfg(test)]
const NATIVE: &[&str] = &["oz", "stellar"];

#[test]
#[ignore = "requires optimized WASMs from conformance/replay.py and conformance/votes.py"]
fn paired_invocations() {
    compare(NATIVE);
}

#[test]
#[ignore = "requires pinned AMM WASMs from conformance/amm.py"]
fn amm_invocations() {
    compare(&["amm"]);
}

#[test]
#[ignore = "requires conformance/protocols.py"]
fn protocol_invocations() {
    compare(&["protocol"]);
}

#[cfg(test)]
mod abi;
#[cfg(test)]
mod factory;

// This is the interface of the pinned reference, never a compiler or ledger
// setting. In particular the host dispatches constructors using this metadata.
#[cfg(test)]
fn upstream_protocol(case: &str) -> u32 {
    match case {
        "examples/upgradeable/v1" => 26,
        "pagebook" => 27,
        "soroswap_library" => 22,
        roles::VOTES => 28,
        _ if case.starts_with("aquarius_") || case.starts_with("blend/") => 22,
        _ if case.starts_with("governor_") || case.starts_with("soroswap_") => 20,
        _ if [
            "examples/",
            "groth16_verifier/",
            "privacy-pools/",
            "reflector_",
        ]
        .iter()
        .any(|prefix| case.starts_with(prefix)) =>
        {
            28
        }
        _ => 30,
    }
}

#[cfg(test)]
fn sdk_protocol(case: &str, wasm: &[u8]) -> Result<u32> {
    let expected = upstream_protocol(case);
    let actual = wasm_protocol(wasm)?;
    if actual != expected {
        return Err(format!(
            "{case}: expected SDK protocol {expected}, got {actual}"
        ));
    }
    Ok(actual)
}

#[cfg(test)]
fn upstream_wasm(case: &str, profile: &str, sdk: &[u8]) -> Vec<u8> {
    assert_eq!(wasm_protocol(sdk), Ok(30), "{case}/{profile}");
    if upstream_protocol(case) == 30 {
        return sdk.to_vec();
    }
    let file = match profile {
        "reference" => "upstream.wasm".into(),
        "first" | "second" => format!("upstream-{profile}.wasm"),
        _ => panic!("unknown profile {profile}"),
    };
    let path = if let Some(name) = case.strip_prefix("blend/") {
        repo_path(format!("target/reference/blend_release_{name}.wasm"))
    } else {
        repo_path("target/reference/matched").join(case).join(file)
    };
    let wasm = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    sdk_protocol(case, &wasm).unwrap();
    wasm
}

#[cfg(test)]
fn check_rebuild(case: &str, name: &str, original: &[Call], rebuilt: &[Call]) {
    assert_eq!(
        original.len(),
        rebuilt.len(),
        "{case} {name}: SDK trace length"
    );
    for (i, (a, b)) in original.iter().zip(rebuilt).enumerate() {
        let mut inputs = a.inputs.clone();
        if name == "upgrade" && a.name == "upgrade" {
            // check_chain verified the physical arguments before pairing.
            inputs.args.clone_from(&b.inputs.args);
        }
        assert_eq!(inputs, b.inputs, "{case} {name} #{i}: SDK inputs");
        assert_effects(case, name, i, a, b);
    }
}

#[cfg(test)]
fn effect_errors(case: &str, name: &str, i: usize, x: &Call, y: &Call) -> Vec<String> {
    let mut errors = call_state_errors(case, name, i, x, y);
    if x.outcome != y.outcome {
        errors.push(format!(
            "{case} {name} #{i} {} {}: {} vs {}",
            x.name,
            format_scvals(&x.args),
            format_scval(&x.outcome),
            format_scval(&y.outcome)
        ));
    }
    errors
}

#[cfg(test)]
fn assert_effects(case: &str, name: &str, i: usize, x: &Call, y: &Call) {
    let errors = effect_errors(case, name, i, x, y);
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

#[cfg(test)]
fn assert_call_state(case: &str, name: &str, i: usize, x: &Call, y: &Call) {
    let errors = call_state_errors(case, name, i, x, y);
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

#[cfg(test)]
fn call_state_errors(case: &str, name: &str, i: usize, x: &Call, y: &Call) -> Vec<String> {
    let mut errors = vec![];
    macro_rules! check {
        ($condition:expr, $($arg:tt)*) => {
            if !($condition) {
                errors.push(format!($($arg)*));
            }
        };
    }
    check!(
        [x.inputs.protocol, y.inputs.protocol] == [30, 30],
        "{case} {name} #{i} protocol mismatch: {} vs {}",
        x.inputs.protocol,
        y.inputs.protocol
    );
    check!(
        x.deployment == y.deployment,
        "{case} {name} #{i} deployment mismatch"
    );
    check!(
        x.inputs.timestamp == y.inputs.timestamp,
        "{case} {name} #{i} timestamp mismatch"
    );
    check!(
        x.inputs.ttl_limits == y.inputs.ttl_limits,
        "{case} {name} #{i} ttl limits mismatch"
    );
    check!(
        x.inputs.mocks == y.inputs.mocks,
        "{case} {name} #{i} mocks mismatch"
    );
    check!(
        x.id == y.id,
        "{case} {name} #{i} target {} vs {}",
        x.id,
        y.id
    );
    check!(
        x.inputs.auth_mode == y.inputs.auth_mode,
        "{case} {name} #{i} auth mode mismatch"
    );
    check!(
        x.inputs.auth_entries == y.inputs.auth_entries,
        "{case} {name} #{i} auth entries mismatch"
    );
    check!(
        x.success == y.success,
        "{case} {name} #{i} success mismatch"
    );
    // Keep comparisons exact, including packed storage. Only render the
    // observations on failure, without assert_eq!'s raw XDR debug dump.
    macro_rules! compare {
        ($field:ident) => {
            check!(
                x.$field == y.$field,
                "{case} {name} #{i} {} {}: {} vs {}",
                x.name,
                stringify!($field),
                x.describe(stringify!($field)),
                y.describe(stringify!($field))
            );
        };
    }
    compare!(before);
    check!(
        x.before_code == y.before_code,
        "{case} {name} #{i} pre-code mismatch"
    );
    check!(x.code == y.code, "{case} {name} #{i} post-code mismatch");
    check!(x.ledger == y.ledger, "{case} {name} #{i} ledger mismatch");
    compare!(events);
    check!(
        x.upgrade == y.upgrade,
        "{case} {name} #{i} upgrade mismatch"
    );
    compare!(auth);
    compare!(storage);
    check!(
        (&x.name, &x.args) == (&y.name, &y.args),
        "{case} {name} #{i}: {} {} vs {} {}",
        x.name,
        format_scvals(&x.args),
        y.name,
        format_scvals(&y.args)
    );
    errors
}

#[cfg(test)]
fn verify_decision(original: Comparison, mut rebuilt: Comparison) -> Comparison {
    assert_eq!(original.0.len(), rebuilt.0.len());
    rebuilt.2.extend(original.2);
    let mut approved = 0;
    for (old, new) in original.0.iter().zip(&rebuilt.0) {
        assert_eq!(old.sdk, new.sdk, "{} {}", old.case, old.method);
        assert_eq!(old.soro, new.soro);
        let reviewed = old.disposition == Disposition::ApprovedDifference;
        assert_eq!(reviewed, new.disposition == Disposition::ApprovedDifference);
        approved += usize::from(reviewed);
    }
    assert_eq!(approved, 1);
    rebuilt
}

#[cfg(test)]
fn compare_trace(case: &str, name: &str, a: &[Call], b: &[Call]) -> Comparison {
    compare_trace_at(case, name, a, b, 0)
}

#[cfg(test)]
fn compare_trace_at(case: &str, name: &str, a: &[Call], b: &[Call], start: usize) -> Comparison {
    assert_eq!(a.len(), b.len());
    let mut rows = vec![];
    let mut regressions = vec![];
    let mut missing = vec![];
    for (i, (x, y)) in (start..).zip(a.iter().zip(b)) {
        let mut effects = effect_errors(case, name, i, x, y);
        if x.deployment && (x.resources.is_none() || y.resources.is_none()) {
            missing.push(format!("{case} {name} #{i} unmetered constructor"));
            regressions.append(&mut effects);
            continue;
        }
        if x.implementation == y.implementation {
            missing.push(format!(
                "{case} {name} #{i} {} expected distinct WASMs",
                x.name
            ));
            regressions.append(&mut effects);
            continue;
        }
        let measured = Costs {
            soro: evidence::measured(x.resources.as_ref().expect("missing Soro meter")),
            sdk: evidence::measured(y.resources.as_ref().expect("missing SDK meter")),
        };
        assert_eq!([x.cpu, y.cpu], [measured.soro[0], measured.sdk[0]]);
        let mut row = Row::new(case, name, i, x, y, measured);
        if x.callback.is_some() || y.callback.is_some() {
            let (Some(left), Some(right)) = (&x.callback, &y.callback) else {
                panic!("asymmetric callback trace");
            };
            assert!(!x.deployment);
            row.method = "__check_auth".into();
            row.probe = Some(row.costs);
            row.costs = Costs {
                soro: evidence::measured(left),
                sdk: evidence::measured(right),
            };
        }
        if row.costs.higher() {
            row.disposition = Disposition::Mismatch;
            regressions.push(format!("{case} {name} #{i} {} {:?}", row.method, row.costs));
        }
        if let Some(probe) = &row.probe
            && probe.higher()
        {
            row.disposition = Disposition::Mismatch;
            regressions.push(format!("{case} {name} #{i} protected {probe:?}"));
        }
        if !effects.is_empty() {
            row.disposition = Disposition::Mismatch;
            regressions.append(&mut effects);
        }
        rows.push(row);
    }
    (rows, regressions, missing)
}

#[cfg(test)]
fn compare(inventories: &[&str]) {
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let mut journal = Journal::open();
    let profiles: &[&str] = if inventories == ["amm"] && filter == "soroswap_" {
        &["reference", "first", "second"]
    } else {
        &["reference"]
    };
    let mut failures = vec![];
    for profile in profiles {
        independently(profile, &mut failures, |gaps| {
            compare_inventory(inventories, &filter, profile, &mut journal, gaps);
        });
    }
    journal.flush();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// Every comparison creates fresh hosts. Keep any diagnostics already written
// on a panic, fail the suite, and let independent profiles and scenarios run.
#[cfg(test)]
fn independently(label: &str, failures: &mut Vec<String>, check: impl FnOnce(&mut Vec<String>)) {
    let mut gaps = vec![];
    if let Err(payload) =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| check(&mut gaps)))
    {
        gaps.push(panic_message(payload));
    }
    failures.extend(gaps.into_iter().map(|gap| format!("[{label}] {gap}")));
}

// An invalid companion or a missing WASM affects just one root. Keep all
// earlier diagnostics and prepare the remaining roots in inventory order.
#[cfg(test)]
fn each_case(
    inventory: &str,
    filter: &str,
    gaps: &mut Vec<String>,
    mut prepare: impl FnMut(&str, &Path, &mut Vec<String>),
) {
    let path = repo_path(format!("conformance/{inventory}-tests.txt"));
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => {
            gaps.push(format!("{}: {error}", path.display()));
            return;
        }
    };
    let mut seen = std::collections::BTreeSet::new();
    for line in text.lines().filter(|l| !l.starts_with(' ')) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let &[case, file, kind] = fields.as_slice() else {
            gaps.push(format!("{inventory}: invalid inventory row {line:?}"));
            continue;
        };
        if !seen.insert(case) {
            gaps.push(format!("{inventory}: duplicate {case}"));
        } else if kind != "dependency" && case.contains(filter) {
            independently(case, gaps, |gaps| {
                prepare(case, &repo_path("examples").join(file), gaps);
            });
        }
    }
}

#[test]
fn preparation_failures_keep_earlier_errors_and_later_cases() {
    let mut failures = vec![];
    let mut ready = vec![];
    each_case(
        "amm",
        "soroswap_",
        &mut failures,
        |case, _, gaps| match case {
            "soroswap_library" => gaps.push("missing observation".into()),
            "soroswap_token" => {
                gaps.push("invalid ABI".into());
                panic!("invalid companion");
            }
            _ => ready.push(case.to_owned()),
        },
    );
    assert_eq!(
        failures,
        [
            "[soroswap_library] missing observation",
            "[soroswap_token] invalid ABI",
            "[soroswap_token] invalid companion",
        ]
    );
    assert_eq!(
        ready,
        ["soroswap_pair", "soroswap_factory", "soroswap_router"]
    );
}

#[cfg(test)]
fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("comparison panicked")
        .to_owned()
}

#[cfg(test)]
fn ordered<T: Send>(
    count: usize,
    workers: usize,
    run: impl Fn(usize) -> T + Sync + std::panic::RefUnwindSafe,
    mut emit: impl FnMut(usize, Result<T>),
) {
    // One rendezvous per worker bounds outstanding scenarios even when an
    // early one is slow. Drain successful siblings before failing the run.
    std::thread::scope(|scope| {
        let mut queues = vec![];
        for first in 0..workers {
            let (send, recv) = std::sync::mpsc::sync_channel(0);
            queues.push(recv);
            let run = &run;
            scope.spawn(move || {
                for i in (first..count).step_by(workers) {
                    if send.send(std::panic::catch_unwind(|| run(i))).is_err() {
                        break;
                    }
                }
            });
        }
        for i in 0..count {
            emit(
                i,
                queues[i % workers].recv().unwrap().map_err(panic_message),
            );
        }
    });
}

#[test]
fn failed_scenarios_preserve_ordered_siblings_and_prevent_completion() {
    let mut written = vec![];
    let mut failures = vec![];
    for profile in ["reference", "first", "second"] {
        independently(profile, &mut failures, |gaps| {
            if profile == "first" {
                gaps.push("cost regression".into());
                panic!("unexpected result");
            }
            ordered(
                7,
                2,
                |i| {
                    assert!(profile != "reference" || (i != 1 && i != 4), "failed #{i}");
                    i
                },
                |_, result| match result {
                    Ok(i) => written.push((profile, i)),
                    Err(message) => gaps.push(message),
                },
            );
            if gaps.is_empty() {
                written.push((profile, 7)); // completion record
            }
        });
    }
    assert_eq!(
        failures,
        [
            "[reference] failed #1",
            "[reference] failed #4",
            "[first] cost regression",
            "[first] unexpected result"
        ]
    );
    assert_eq!(
        written,
        [0, 2, 3, 5, 6]
            .map(|i| ("reference", i))
            .into_iter()
            .chain((0..=7).map(|i| ("second", i)))
            .collect::<Vec<_>>()
    );
}

#[cfg(test)]
fn compare_inventory(
    inventories: &[&str],
    filter: &str,
    profile: &str,
    journal: &mut Journal,
    gaps: &mut Vec<String>,
) {
    let native = inventories == NATIVE;
    let extra = std::env::var("SORO_METER_LOCAL").ok();
    if let Some(label) = &extra {
        assert!(
            native && !filter.is_empty() && label.starts_with("local::"),
            "local comparisons require an exact Stellar or OpenZeppelin case"
        );
    }
    let mut included_extra = false;
    let mut prepared = vec![];
    let mut modules = vec![];
    let mut work = vec![];
    for inventory in inventories {
        each_case(inventory, filter, gaps, |case, path, gaps| {
            let (program, module, tests) =
                roles::Prepared::load(inventory, case, path, profile, gaps);
            let case_idx = prepared.len();
            modules.push(module);
            prepared.push(program);
            let prefix = format!("{case}::");
            let start = work.len();
            for test in tests {
                let label = test.label();
                if test.fixture.is_some() || !test.params.is_empty() {
                    continue;
                }
                if label.starts_with("local::") {
                    if case != filter || extra.as_deref() != Some(label) {
                        continue;
                    }
                    assert!(!included_extra, "ambiguous local comparison");
                    included_extra = true;
                } else if native && !label.starts_with(&prefix) {
                    continue;
                }
                work.push((case_idx, test));
            }
            if work.len() == start {
                gaps.push("no paired tests".into());
            }
        });
    }
    if extra.is_some() && !included_extra {
        gaps.push("no matching local comparison".into());
    }
    journal.write(Record::Inventory {
        host: soroban_env_host::VERSION.pkg,
        profile,
        filter,
        local: extra.as_deref(),
        modules: &modules,
    });
    let workers = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(
            std::env::var("RUST_TEST_THREADS")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(16)
                .clamp(1, 16),
        )
        .min(work.len().max(1));
    let run = |idx: usize| {
        let (case_idx, test) = &work[idx];
        prepared[*case_idx].run(test)
    };
    let mut failures = 0;
    let mut total = 0;
    let mut constructors = 0;
    let mut approved = 0;
    ordered(work.len(), workers, run, |i, result| {
        let (rows, bad, missing) = match result {
            Ok(comparison) => comparison,
            Err(message) => {
                gaps.push(format!("{}: {message}", work[i].1.label()));
                return;
            }
        };
        gaps.extend(missing);
        total += rows.len();
        for row in &rows {
            constructors += usize::from(row.deployment);
            approved += usize::from(row.disposition == Disposition::ApprovedDifference);
        }
        failures += bad.len();
        gaps.extend(bad);
        journal.scenario(rows);
    });
    println!(
        "{filter} [{profile}]: {constructors} deployments, {} methods, {approved} approved differences, {failures} regressions",
        total - constructors
    );
    let coverage = match filter {
        // One additional method has a separately checked budget decision.
        "aquarius_" => Some((10, 38, 282)),
        "soroswap_" => Some((5, 18, 158)),
        _ => None,
    };
    if inventories == ["amm"]
        && let Some((count, deployments, methods)) = coverage
    {
        let cases = modules
            .iter()
            .map(|m| &m.case)
            .collect::<std::collections::BTreeSet<_>>();
        if (prepared.len(), cases.len()) != (count, count) {
            gaps.push(format!(
                "{filter} probe coverage: expected {count} distinct cases, found {cases:?}"
            ));
        }
        if constructors < deployments || total - constructors < methods + approved {
            gaps.push(format!("{filter} call coverage: expected {deployments} deployments and {methods} exact methods"));
        }
    }
    if total <= constructors + approved {
        gaps.push("no matching method calls".into());
    }
    // Keep failed journals incomplete, but still measure subsequent profiles.
    if !gaps.is_empty() {
        return;
    }
    journal.write(Record::Summary {
        calls: total,
        constructors,
        approved,
        regressions: failures,
    });
}
