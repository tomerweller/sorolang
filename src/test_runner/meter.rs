//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
use super::*;
#[cfg(test)]
mod allocation;
#[cfg(test)]
mod callback;
#[cfg(test)]
pub(super) mod children;
#[cfg(test)]
mod deposits;
#[cfg(test)]
pub(super) mod evidence;
#[cfg(test)]
use evidence::{Comparison, Costs, Disposition, Journal, Record, Row};
#[cfg(test)]
mod liquidity;
#[cfg(test)]
mod pins;
#[cfg(test)]
mod roles;
#[cfg(test)]
mod stock;
#[cfg(test)]
mod ultrahonk;
#[cfg(test)]
mod upgrades;
#[cfg(test)]
#[path = "../../conformance/wasm_bytes.rs"]
mod wasm_bytes;
#[cfg(test)]
pub(super) use callback::callback_resources;

#[cfg(test)]
const NUMBERED_SWAP: &str = "examples/swap/swap.soro";
#[cfg(test)]
const SDK_SWAP: &str = "examples/soroban-examples/atomic_swap/sdk_swap.soro";

pub(super) type Storage = BTreeMap<LedgerKey, (ScVal, Option<u32>)>;
#[cfg(test)]
use evidence::Stored;
#[cfg(not(test))]
type Stored = Storage;
pub(super) type Code = BTreeMap<Option<Hash>, Option<u32>>;

// Optional evidence at the same two snapshot boundaries as the paired meter.
// Keep owned values, not extra references to host objects across a call.
#[cfg(test)]
type RawLedger = Vec<(LedgerKey, Option<(LedgerEntry, Option<u32>)>)>;

#[cfg(test)]
#[derive(Default)]
pub(super) struct RawInvocation {
    pub before: RawLedger,
    pub after: RawLedger,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    pub exceeded: Option<[bool; 4]>,
    pub diagnostics: Vec<(ContractEvent, bool)>,
}

pub(super) struct Snapshot {
    pub implementation: Option<Hash>,
    pub storage: Stored,
    pub code: Code,
}

pub(super) struct Call {
    #[cfg(test)]
    pub expectation: (usize, String),
    #[cfg(test)]
    pub inputs: evidence::Inputs,
    #[cfg(test)]
    pub exceeded: [bool; 4],
    #[cfg(test)]
    pub nested: Vec<children::Nested>,
    #[cfg(test)]
    pub callback: Option<soroban_env_host::InvocationResources>,
    #[cfg(test)]
    pub resources: Option<soroban_env_host::InvocationResources>,
    pub id: ContractId,
    pub deployment: bool,
    pub before: Stored,
    pub before_code: Code,
    pub code: Code,
    pub success: bool,
    pub ledger: u32,
    pub memory: i64,
    pub upgrade: Option<Hash>,
    pub implementation: Option<Hash>,
    pub name: String,
    pub args: Vec<ScVal>,
    pub events: Vec<ScVal>,
    pub storage: Stored,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    pub outcome: ScVal,
    pub cpu: i64,
}

impl Call {
    // Project the same normalized snapshots for both sides of a replay assertion.
    // A fresh host read could restore an expired entry or lose a child contract.
    pub(super) fn observed(&self, field: &str) -> Result<ScVal> {
        let expiry = |end: Option<u32>| end.map_or(ScVal::Void, ScVal::U32);
        let hash = |h: &Option<Hash>| match h {
            Some(h) => Ok(ScVal::Bytes(h.0.to_vec().try_into().map_err(err)?)),
            None => Ok(ScVal::Void),
        };
        let code = |entries: &Code| {
            let mut rows = Vec::new();
            for (key, end) in entries {
                rows.push(vector(vec![hash(key)?, expiry(*end)])?);
            }
            vector(rows)
        };
        let storage = |entries: &Storage| {
            let mut rows = Vec::new();
            for (key, (value, end)) in entries {
                let LedgerKey::ContractData(k) = key else {
                    return Err("expected a contract data key".into());
                };
                let durability = match k.durability {
                    ContractDataDurability::Persistent => "Persistent",
                    ContractDataDurability::Temporary => "Temporary",
                };
                rows.push(vector(vec![
                    ScVal::Address(k.contract.clone()),
                    symbol(durability)?,
                    k.key.clone(),
                    value.clone(),
                    expiry(*end),
                ])?);
            }
            vector(rows)
        };
        match field {
            "deployment" => Ok(ScVal::Bool(self.deployment)),
            "success" => Ok(ScVal::Bool(self.success)),
            "before" => storage(&self.before),
            "before_code" => code(&self.before_code),
            "code" => code(&self.code),
            "storage" => storage(&self.storage),
            "upgrade" => hash(&self.upgrade),
            _ => Err(format!("unknown observation {field}")),
        }
    }
}

// Inspect the snapshot, not get_ledger_entry: a ledger read could restore
// expired state. Include child contracts and keep upgraded code hashes intact.
pub(super) fn snapshot(
    h: &Host,
    id: &ContractId,
    root: Option<&Hash>,
    #[cfg(test)] raw: Option<&mut RawLedger>,
) -> Result<Snapshot> {
    let mut data = BTreeMap::new();
    let mut code = Code::new();
    let mut implementation = None;
    let sequence: u32 = h.get_ledger_sequence().map_err(err)?.into();
    let entries = h.get_stored_entries().map_err(err)?;
    #[cfg(test)]
    if let Some(raw) = raw {
        *raw = entries
            .iter()
            .map(|(key, entry)| {
                (
                    (**key).clone(),
                    entry.as_ref().map(|(e, ttl)| ((**e).clone(), *ttl)),
                )
            })
            .collect();
    }
    for (key, entry) in entries {
        let Some((entry, ttl)) = entry else { continue };
        if let LedgerEntryData::ContractCode(c) = &entry.data {
            code.insert((Some(&c.hash) != root).then(|| c.hash.clone()), ttl);
            continue;
        }
        let LedgerEntryData::ContractData(d) = &entry.data else {
            continue;
        };
        if d.durability == ContractDataDurability::Temporary
            && ttl.is_some_and(|end| end < sequence)
        {
            continue;
        }
        let mut value = d.val.clone();
        if d.contract == ScAddress::Contract(id.clone())
            && let ScVal::ContractInstance(instance) = &mut value
            && let ContractExecutable::Wasm(hash) = &instance.executable
        {
            implementation = Some(hash.clone());
            instance.executable = ContractExecutable::Wasm([0; 32].into());
        }
        data.insert((*key).clone(), (value, ttl));
    }
    // A fixed child fixture can use the same bytes as the Soro root. The
    // host deduplicates uploads; compare both logical roles and their TTLs
    // even when they share one physical entry on just one side.
    if let Some(root) = root
        && let Some(&ttl) = code.get(&None) && data.values().any(|(val, _)| {
        matches!(
            val,
            ScVal::ContractInstance(instance)
                if matches!(&instance.executable, ContractExecutable::Wasm(hash) if hash == root)
        )
    }) {
        code.insert(Some(root.clone()), ttl);
    }
    #[cfg(test)]
    let data = Stored::Raw(data);
    Ok(Snapshot {
        implementation,
        storage: data,
        code,
    })
}

#[cfg(test)]
fn measure(
    wasm: &[u8],
    root: &Path,
    protocol: u32,
    case: &str,
    schema: &crate::ir::Contract,
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut test = Test::new(wasm, schema, root, protocol)?;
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
        if check.op == "assert"
            && check.args[0].op == "=="
            && case == "logging"
            && check.args[0].args[0].op == "@env::logs"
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
fn suite_parsing_checks_the_root_before_metering() {
    let root = Path::new(".");
    let contract = "contract Example { pub fn ping() {}";
    let tests = "} test \"ping\" { assert ping() == unit }";
    let inline = syntax::SuiteSource::inline(format!("{contract}\n{tests}"));
    assert!(inline.parse(root).is_ok());
    let input = syntax::SuiteSource::new(contract.into(), Some(tests)).unwrap();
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
    let p = compile_contract(parsed, 30).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, &dir, 30).unwrap();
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
    let p_fail = compile_contract(fail_parsed, 30).unwrap();
    let mut t_fail = Test::new(&p_fail.wasm, &p_fail.schema, &dir, 30).unwrap();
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
    let mut t_shared = Test::new(&p.wasm, &p.schema, &dir, 30).unwrap();
    let child_id = contract([5; 32]);
    let child = t_shared.dependency("child.soro").unwrap();
    t_shared
        .deploy_dependency(&child_id, &child, &[], CallMode::Normal)
        .unwrap();
    let shared_id = t_shared.current.clone();
    t_shared
        .invoke(&shared_id, None, &[], CallMode::Normal)
        .unwrap();
    let root_hash = Hash(Sha256::digest(&p.wasm).into());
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
    let p_alt = compile_contract(alt_parsed, 30).unwrap();
    let mut t_alt = Test::new(&p_alt.wasm, &p_alt.schema, &dir, 30).unwrap();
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
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace("expiry", "ttl-diff", &t.calls, &t_alt.calls, true);
        })
        .is_err()
    );

    // Negative control 2: TTL-only mutation in post-code (with identical storage) fails.
    let mut ttl_only_a = Test::new(&p.wasm, &p.schema, &dir, 30).unwrap();
    let mut ttl_only_b = Test::new(&p_alt.wasm, &p_alt.schema, &dir, 30).unwrap();
    ttl_only_a
        .invoke(&ttl_only_a.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    ttl_only_b
        .invoke(&ttl_only_b.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    assert_eq!(ttl_only_a.calls[0].storage, ttl_only_b.calls[0].storage);
    ttl_only_a.calls[0].code.insert(None, Some(999999));
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace(
                "expiry",
                "code-ttl-only",
                &ttl_only_a.calls,
                &ttl_only_b.calls,
                true,
            );
        })
        .is_err()
    );

    // Negative control 3: missing ContractCode entry (in pre-code or post-code) fails.
    let mut missing_code = Test::new(&p.wasm, &p.schema, &dir, 30).unwrap();
    missing_code
        .invoke(&missing_code.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    missing_code.calls[0].code.remove(&None);
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace(
                "expiry",
                "missing-post-code",
                &missing_code.calls,
                &ttl_only_b.calls,
                true,
            );
        })
        .is_err()
    );
    let mut missing_pre_code = Test::new(&p.wasm, &p.schema, &dir, 30).unwrap();
    missing_pre_code
        .invoke(
            &missing_pre_code.current.clone(),
            None,
            &[],
            CallMode::Normal,
        )
        .unwrap();
    missing_pre_code.calls[0].before_code.remove(&None);
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace(
                "expiry",
                "missing-pre-code",
                &missing_pre_code.calls,
                &ttl_only_b.calls,
                true,
            );
        })
        .is_err()
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn real_deployment_meters_modern_and_pre22_without_charging_upload() {
    let root = Path::new(".");
    let src = "contract Sample { instance n: u32 init() { write n = 7 } }";
    let parsed = syntax::parse(src, root).unwrap();
    let p = compile_contract(parsed, 30).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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
    let p20 = compile_contract(legacy.contract, 20).unwrap();
    let calls20 = measure(&p20.wasm, root, 20, "legacy", &p20.schema, checks).unwrap();
    assert_eq!(calls20.len(), 2);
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
        Some(Hash(Sha256::digest(&p20.wasm).into()))
    );
    assert_eq!(calls20[1].name, "ping");
    assert_eq!(calls20[1].outcome, ScVal::U32(1));

    // Pre-22 deployment rejects constructor arguments, rolls back, and still meters.
    let mut t20_bad = Test::new(&p20.wasm, &p20.schema, root, 20).unwrap();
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
    let mut t_custom30 = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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

    let mut t_custom20 = Test::new(&p20.wasm, &p20.schema, root, 20).unwrap();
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
    let p = compile_contract(parsed, 30).unwrap();
    let admin = address(&contract([1; 32]));

    // Without mock_auth, CreateContractV2 must still reject constructor require_auth.
    let mut enforcing = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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
    let mut recorded = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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
    let p_open = compile_contract(open, 30).unwrap();
    let mut t = Test::new(&p_open.wasm, &p_open.schema, root, 30).unwrap();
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
    let light = compile_contract(suite.contract, 20).unwrap();
    let heavy = compile_contract(heavy_c, 20).unwrap();
    assert_eq!(wasm_protocol(&light.wasm).unwrap(), 20);
    assert_eq!(wasm_protocol(&heavy.wasm).unwrap(), 20);
    assert!(wasm_protocol(&[0, 0x61, 0x73, 0x6d, 1, 0, 0, 0]).is_err());

    let a_light = measure(&light.wasm, root, 20, "pair", &light.schema, checks).unwrap();
    let b_heavy = measure(&heavy.wasm, root, 20, "pair", &light.schema, checks).unwrap();
    // Lighter Soro vs heavier reference passes strict deployment and method gates.
    let (rows, regressions, missing) = compare_trace("pair", "t", &a_light, &b_heavy, true);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(regressions.is_empty(), "{regressions:?}");
    assert!(rows.iter().any(|row| row.deployment));
    // Reversed (heavier Soro vs lighter reference) must flag a strict deployment regression.
    let (_, bad, missing) = compare_trace("pair", "t", &b_heavy, &a_light, true);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(
        bad.iter().any(|row| row.contains(" #0 __constructor ")),
        "{bad:?}"
    );
    // A segment following an approved call must retain its original ordinals
    // in both the journal and any failure diagnostics.
    let (rows, bad, _) = compare_trace_at("pair", "t", &b_heavy, &a_light, true, 4);
    assert_eq!(rows[0].ordinal, 4);
    assert!(bad.iter().any(|row| row.contains(" #4 __constructor ")));
    // Identical WASMs must be rejected even on __constructor in strict mode.
    let (_, _, same) = compare_trace("pair", "t", &a_light, &a_light, true);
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
    let a_custom = measure(&light.wasm, root, 20, "pair", &light.schema, custom_checks).unwrap();
    let b_custom = measure(&heavy.wasm, root, 20, "pair", &light.schema, custom_checks).unwrap();
    let (_, _, unmetered) = compare_trace("pair", "t", &a_custom, &b_custom, true);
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
    let p_auth = compile_contract(auth.contract, 30).unwrap();
    let p_no_auth = compile_contract(no_auth_c, 30).unwrap();
    let calls_auth = measure(&p_auth.wasm, root, 30, "auth", &p_auth.schema, auth_checks).unwrap();
    let calls_no_auth = measure(
        &p_no_auth.wasm,
        root,
        30,
        "auth",
        &p_auth.schema,
        auth_checks,
    )
    .unwrap();
    assert_ne!(calls_auth[0].auth, calls_no_auth[0].auth);
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace("auth", "t", &calls_auth, &calls_no_auth, true);
        })
        .is_err()
    );
}

#[test]
fn paired_observations_reject_shadow_exhaustion_but_keep_real_budget_errors() {
    let root = Path::new(".");
    let src = "contract Budget {
        view fn inc(n: u32, i: u32) -> u32 { return n + 1 }
        pub fn run(n: u32) -> u32 { return repeat(n, 0, inc) }
    }";
    let contract = syntax::parse(src, root).unwrap();
    let p = compile_contract(contract, 30).unwrap();
    let deployed = || {
        let mut t = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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
    let light = compile_contract(suite.contract, 30).unwrap();
    let heavy = compile_contract(heavy_c, 30).unwrap();

    let a = measure(&light.wasm, root, 30, "reserved", &light.schema, checks).unwrap();
    let b = measure(&heavy.wasm, root, 30, "reserved", &light.schema, checks).unwrap();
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
    let (rows, regressions, missing) = compare_trace("reserved", "t", &a, &b, true);
    assert!(missing.is_empty(), "{missing:?}");
    assert!(regressions.is_empty(), "{regressions:?}");
    assert_eq!(rows.len(), 4);
    assert!(rows[0].deployment);
    assert!(rows[1..].iter().all(|row| !row.deployment));

    // Negative control: deployment flag divergence fails compare_trace even with the same name.
    let mut mismatched = a;
    mismatched[1].deployment = true;
    assert!(
        std::panic::catch_unwind(|| {
            compare_trace("reserved", "deployment-flag", &mismatched, &b, true);
        })
        .is_err()
    );
}

#[test]
#[ignore = "requires optimized WASMs from conformance/replay.py"]
fn paired_invocations() {
    compare(&["oz", "stellar"], true);
}

#[test]
#[ignore = "requires pinned AMM WASMs from conformance/amm.py"]
fn amm_invocations() {
    compare(&["amm"], false);
}

#[test]
#[ignore = "requires conformance/protocols.py"]
fn protocol_invocations() {
    compare(&["protocol"], false);
}

// The local meter matches the pinned SDK's protocol, which the public CLI
// cannot target. Build the expected module separately, without the test suite.
#[test]
#[ignore = "requires the examples/pagebook/compare.py workspace"]
fn pagebook_replay_wasm() {
    let dir = Path::new("examples/pagebook");
    let src = std::fs::read_to_string(dir.join("pagebook.soro")).unwrap();
    let contract = syntax::parse(&src, dir).unwrap();
    let program = compile_contract(contract, 27).unwrap();
    std::fs::write("target/pagebook-27.wasm", program.wasm).unwrap();
}

#[cfg(test)]
mod abi;
#[cfg(test)]
mod factory;

#[cfg(test)]
fn wasm_protocol(wasm: &[u8]) -> Result<u32> {
    let mut protocol = None;
    for payload in wasmparser::Parser::new(0).parse_all(wasm) {
        if let wasmparser::Payload::CustomSection(section) = payload.map_err(err)?
            && section.name() == "contractenvmetav0"
        {
            let mut data = section.data();
            while !data.is_empty() {
                let ScEnvMetaEntry::ScEnvMetaKindInterfaceVersion(v) =
                    ScEnvMetaEntry::read_xdr(&mut Limited::new(&mut data, Limits::none()))
                        .map_err(err)?;
                if v.pre_release != 0 {
                    return Err(format!("unsupported prerelease interface {v:?}"));
                }
                if protocol.replace(v.protocol).is_some() {
                    return Err("duplicate contractenvmetav0 interface version".into());
                }
            }
        }
    }
    protocol.ok_or_else(|| "missing contractenvmetav0".into())
}

#[cfg(test)]
mod resources;
#[cfg(test)]
use resources::costs;

// SDK 20 loads only protocol-20 modules. Keep this test-only target out of
// the public compiler and check every imported host function as usual.
#[test]
#[ignore = "emits WASMs for upstream protocol SDK tests"]
fn protocol_replay_wasms() {
    let dir = Path::new("target/protocol-replay");
    std::fs::create_dir_all(dir).unwrap();
    for line in include_str!("../../conformance/protocol-tests.txt").lines() {
        let mut fields = line.split('\t');
        let case = fields.next().unwrap();
        let path = Path::new("examples").join(fields.next().unwrap());
        let src = std::fs::read_to_string(&path).unwrap();
        let contract = syntax::parse(&src, path.parent().unwrap()).unwrap();
        let protocol = if case.starts_with("governor_") {
            20
        } else {
            28
        };
        let program = compile_contract(contract, protocol)
            .unwrap_or_else(|(at, msg)| panic!("{case}: {}", crate::format_error(&src, at, msg)));
        std::fs::write(dir.join(format!("{case}.wasm")), program.wasm).unwrap();
    }
}

#[cfg(test)]
fn assert_effects(case: &str, name: &str, i: usize, x: &Call, y: &Call) {
    assert_call_state(case, name, i, x, y);
    assert_eq!(
        x.outcome, y.outcome,
        "{case} {name} #{i} {} {:?}",
        x.name, x.args
    );
}

#[cfg(test)]
fn assert_call_state(case: &str, name: &str, i: usize, x: &Call, y: &Call) {
    assert_eq!(x.deployment, y.deployment, "{case} {name} #{i}");
    assert_eq!(x.id, y.id, "{case} {name} #{i} target");
    assert_eq!(
        x.inputs.auth_mode, y.inputs.auth_mode,
        "{case} {name} #{i} auth mode"
    );
    assert_eq!(
        x.inputs.auth_entries, y.inputs.auth_entries,
        "{case} {name} #{i} auth entries"
    );
    assert_eq!(x.success, y.success);
    assert_eq!(x.before, y.before);
    assert_eq!(x.before_code, y.before_code, "{case} {name} #{i} pre-code");
    assert_eq!(x.code, y.code, "{case} {name} #{i} post-code");
    assert_eq!(x.ledger, y.ledger);
    assert_eq!(x.events, y.events, "{case} {name} #{i} {}", x.name);
    assert_eq!(x.upgrade, y.upgrade, "{case} {name} #{i} {}", x.name);
    assert_eq!(x.auth, y.auth, "{case} {name} #{i} {}", x.name);
    assert_eq!(x.storage, y.storage, "{case} {name} #{i} {}", x.name);
    assert_eq!((&x.name, &x.args), (&y.name, &y.args), "{case} {name} #{i}");
}

#[cfg(test)]
fn compare_trace(case: &str, name: &str, a: &[Call], b: &[Call], strict: bool) -> Comparison {
    compare_trace_at(case, name, a, b, strict, 0)
}

#[cfg(test)]
fn compare_trace_at(
    case: &str,
    name: &str,
    a: &[Call],
    b: &[Call],
    strict: bool,
    start: usize,
) -> Comparison {
    assert_eq!(a.len(), b.len());
    let mut rows = vec![];
    let mut regressions = vec![];
    let mut missing = vec![];
    for (i, (x, y)) in (start..).zip(a.iter().zip(b)) {
        assert_effects(case, name, i, x, y);
        // After an upgrade both sides can be running the same
        // fixture. That is not a Rust/Soro comparison.
        if x.deployment {
            if !strict {
                continue;
            }
            if x.resources.is_none() || y.resources.is_none() {
                missing.push(format!("{case} {name} #{i} unmetered constructor"));
                continue;
            }
            if x.implementation == y.implementation {
                missing.push(format!(
                    "{case} {name} #{i} {} expected distinct WASMs",
                    x.name
                ));
                continue;
            }
        } else if x.implementation == y.implementation {
            if strict {
                missing.push(format!(
                    "{case} {name} #{i} {} expected distinct WASMs",
                    x.name
                ));
            }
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
        if !strict {
            row.disposition = Disposition::CpuOnly;
        }
        if row.costs.higher(strict || row.probe.is_some()) {
            row.disposition = Disposition::Mismatch;
            regressions.push(format!("{case} {name} #{i} {} {:?}", row.method, row.costs));
        }
        if let Some(probe) = &row.probe
            && probe.higher(true)
        {
            row.disposition = Disposition::Mismatch;
            regressions.push(format!("{case} {name} #{i} protected {probe:?}"));
        }
        rows.push(row);
    }
    (rows, regressions, missing)
}

#[cfg(test)]
fn compare(inventories: &[&str], enforce_cost: bool) {
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let strict = std::env::var_os("SORO_STRICT_PARITY").is_some();
    let mut journal = Journal::open();
    let profiles: &[&str] = if strict && inventories == ["amm"] && filter == "soroswap_" {
        &["reference", "first", "second"]
    } else {
        &["reference"]
    };
    for profile in profiles {
        compare_inventory(
            inventories,
            enforce_cost,
            &filter,
            strict,
            profile,
            &mut journal,
        );
    }
    journal.flush();
}

#[cfg(test)]
fn ordered<T: Send>(
    count: usize,
    workers: usize,
    run: impl Fn(usize) -> T + Sync + std::panic::RefUnwindSafe,
    mut emit: impl FnMut(T),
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
        let mut failure = None;
        for i in 0..count {
            match queues[i % workers].recv().unwrap() {
                Ok(result) => emit(result),
                Err(payload) => failure = Some(payload),
            }
        }
        if let Some(payload) = failure {
            std::panic::resume_unwind(payload);
        }
    });
}

#[test]
fn failed_scenarios_preserve_ordered_siblings_and_prevent_completion() {
    let mut written = vec![];
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        ordered(
            7,
            2,
            |i| {
                assert!(i != 1 && i != 4);
                i
            },
            |i| written.push(i),
        );
        written.push(7); // completion record
    }));
    assert!(failed.is_err());
    assert_eq!(written, [0, 2, 3, 5, 6]);
}

#[cfg(test)]
fn compare_inventory(
    inventories: &[&str],
    enforce_cost: bool,
    filter: &str,
    strict: bool,
    profile: &str,
    journal: &mut Journal,
) {
    let extra = std::env::var("SORO_METER_LOCAL").ok();
    if let Some(label) = &extra {
        assert!(
            strict && enforce_cost && !filter.is_empty() && label.starts_with("local::"),
            "local comparisons require strict Stellar/OZ mode and an exact case"
        );
    }
    let mut included_extra = false;
    let mut prepared = vec![];
    let mut modules = vec![];
    let mut work = vec![];
    let mut gaps = vec![];
    for inventory in inventories {
        let text = std::fs::read_to_string(format!("conformance/{inventory}-tests.txt")).unwrap();
        for line in text.lines().filter(|l| !l.starts_with(' ')) {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [case, file, count] = fields.as_slice() else {
                continue;
            };
            if *count == "dependency" || !case.contains(filter) {
                continue;
            }
            let path = Path::new("examples").join(file);
            let root = path.parent().unwrap();
            let input = read_suite(&path).unwrap();
            let syntax::SuiteAst {
                contract, tests, ..
            } = input.parse(root).unwrap();
            let rust = std::fs::read(format!("target/reference/matched/{case}/{profile}.wasm"))
                .unwrap_or_else(|e| panic!("{case}: missing reference WASM: {e}"));
            let reference_protocol = wasm_protocol(&rust)
                .unwrap_or_else(|e| panic!("{case}: invalid reference protocol: {e}"));
            let soro = match compile_contract(contract, reference_protocol) {
                Ok(soro) => soro,
                Err(error) => {
                    let compile_err = input.diagnostic(error);
                    gaps.push(format!(
                        "{case}: cannot compile for reference protocol {reference_protocol}: {compile_err}"
                    ));
                    continue;
                }
            };
            let protocol = wasm_protocol(&soro.wasm)
                .unwrap_or_else(|e| panic!("{case}: invalid Soro protocol: {e}"));
            if protocol != reference_protocol {
                gaps.push(format!("{case}: protocol mismatch"));
                continue;
            }
            let case_idx = prepared.len();
            let hash = abi::sha256(&rust);
            children::oz_upgrade::check_pair(case, &hash, &soro.wasm);
            let mut module = evidence::Module {
                suite: (*inventory).into(),
                case: (*case).into(),
                revision: evidence::revision(inventory, case),
                protocol,
                sdk_protocol: reference_protocol,
                soro: abi::sha256(&soro.wasm),
                sdk: hash.clone(),
                full: None,
                core: None,
                linker: None,
                companion: None,
            };
            // These inventories also target older protocols. Measure the
            // actual invocation bytes, not a rebuild at the CLI default.
            if matches!(*inventory, "amm" | "protocol") {
                let a = wasm_bytes::measure(&soro.wasm).unwrap();
                let b = wasm_bytes::measure(&rust).unwrap();
                let pair = format!(
                    "{case}/{profile} full={}/{} core={}/{} sha256={}/{}",
                    a.full, b.full, a.core, b.core, a.sha256, b.sha256
                );
                module.full = Some([a.full, b.full]);
                module.core = Some([a.core, b.core]);
                if a.full > b.full || a.core > b.core {
                    gaps.push(format!("Soro exceeds SDK: {pair}"));
                }
            }
            if strict {
                match abi::check_inventory(case, &soro, &rust, &hash, root, protocol, profile) {
                    Ok(linker) => module.linker = linker,
                    Err(message) => gaps.push(format!("{case}: {message}")),
                }
            }
            let prefix = format!("{case}::");
            let package = if strict {
                roles::Package::load(case, root, protocol, &mut gaps)
            } else {
                None
            };
            let upgrade = if strict {
                upgrades::Upgrade::load(case, root, &mut gaps)
            } else {
                None
            };
            if let Some(p) = &package {
                module.companion = Some(evidence::Companion::new(roles::VOTES, &p.soro, &p.sdk));
            }
            if let Some(u) = &upgrade {
                module.companion = Some(u.companion());
            }
            modules.push(module);
            prepared.push((
                (*case).to_string(),
                root.to_path_buf(),
                protocol,
                soro,
                rust,
                package,
                upgrade,
            ));
            let start = work.len();
            for syntax::TestCase {
                name,
                fixture,
                checks,
                params,
            } in tests
            {
                let label = name.trim_matches('"');
                if fixture.is_some() || !params.is_empty() {
                    continue;
                }
                if label.starts_with("local::") {
                    if *case != filter || extra.as_deref() != Some(label) {
                        continue;
                    }
                    assert!(!included_extra, "ambiguous local comparison");
                    included_extra = true;
                } else if enforce_cost && !label.starts_with(&prefix) {
                    continue;
                }
                work.push((case_idx, name, checks));
            }
            if work.len() == start && (strict || !enforce_cost) {
                gaps.push(format!("{case}: no paired tests"));
            }
        }
    }
    assert!(
        extra.is_none() || included_extra,
        "no matching local comparison"
    );
    journal.write(Record::Inventory {
        host: soroban_env_host::VERSION.pkg,
        profile,
        strict,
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
        let (case_idx, name, checks) = &work[idx];
        let (case, root, protocol, soro, rust, package, upgrade) = &prepared[*case_idx];
        let package = package.as_ref().filter(|p| p.applies(name));
        let (case, soro, rust) = match package {
            Some(p) => (roles::VOTES, &p.soro, &p.sdk),
            None => (case.as_str(), soro, rust),
        };
        if liquidity::applies(case, name) {
            return liquidity::compare(soro, rust, root, checks, strict);
        }
        if deposits::applies(case, name) {
            return deposits::compare(soro, rust, root, *protocol, checks, strict);
        }
        let run = |wasm: &[u8]| {
            if strict && case == "modular_account" {
                callback::measure_account(wasm, root, *protocol, &soro.schema, checks)
            } else {
                measure(wasm, root, *protocol, case, &soro.schema, checks)
            }
        };
        let (a, b) = if case == "deep_contract_auth" {
            children::deep_auth(root, checks, &soro.wasm, rust)
                .unwrap_or_else(|e| panic!("{case} {name}: {e}"))
        } else if let Some(upgrade) = upgrade {
            upgrade
                .run(case, root, checks, soro, rust)
                .unwrap_or_else(|e| panic!("{case} {name}: {e}"))
        } else {
            let a = run(&soro.wasm).unwrap_or_else(|e| panic!("{case} {name}: {e}"));
            let b = run(rust).unwrap_or_else(|e| panic!("SDK {case} {name}: {e}"));
            (a, b)
        };
        if let Some(p) = package {
            p.check(&a, &b);
        }
        let mut comparison = compare_trace(case, name, &a, &b, strict);
        if strict && case == "soroswap_factory" {
            factory::check(root, *protocol, name, &a, &b, &mut comparison.0);
        }
        comparison
    };
    let mut regressions = vec![];
    let mut total = 0;
    let mut constructors = 0;
    let mut approved = 0;
    ordered(work.len(), workers, run, |(rows, bad, missing)| {
        gaps.extend(missing);
        total += rows.len();
        for row in &rows {
            constructors += usize::from(row.deployment);
            approved += usize::from(row.disposition == Disposition::ApprovedDifference);
        }
        journal.scenario(rows);
        regressions.extend(bad);
    });
    let failures = regressions.len();
    println!(
        "{filter} [{profile}]: {constructors} deployments, {} methods, {approved} approved differences, {failures} regressions",
        total - constructors
    );
    let coverage = match filter {
        "aquarius_" => Some((10, 34, 260)),
        "soroswap_" => Some((5, 18, 158)),
        _ => None,
    };
    if strict
        && inventories == ["amm"]
        && let Some((count, deployments, methods)) = coverage
    {
        let cases = prepared
            .iter()
            .map(|p| &p.0)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            (prepared.len(), cases.len()),
            (count, count),
            "{filter} probe coverage"
        );
        assert!(
            constructors >= deployments && total - constructors - approved >= methods,
            "{filter} call coverage"
        );
    }
    assert!(total > constructors + approved, "no matching method calls");
    if enforce_cost || strict {
        gaps.extend(regressions);
    }
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
    journal.write(Record::Summary {
        calls: total,
        constructors,
        approved,
        regressions: failures,
    });
}
