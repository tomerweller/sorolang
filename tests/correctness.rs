use ed25519_dalek::{Signer, SigningKey};
use soroban_sdk::testutils::cost_estimate::{
    InvocationResourceLimits, NetworkInvocationResourceLimits,
};
use soroban_sdk::{
    Address, Env, Error, IntoVal, Symbol, TryFromVal, Val,
    testutils::{Address as _, EnvTestConfig, Snapshot},
    xdr::{self, LedgerEntryData, ScVal},
};
use soroban_sdk::{
    BytesN, contract, contractimpl, testutils::Ledger as _, token::StellarAssetClient,
};

#[contract]
struct SignerAccount;

#[contractimpl]
impl SignerAccount {
    #[allow(non_snake_case)]
    pub fn __check_auth(e: Env, payload: BytesN<32>, signature: BytesN<64>, _contexts: Val) {
        let key = SigningKey::from_bytes(&[42; 32]).verifying_key();
        e.crypto().ed25519_verify(
            &BytesN::from_array(&e, key.as_bytes()),
            &payload.into(),
            &signature,
        );
    }
}

fn swap_fixture(wasm: &[u8]) -> (Env, Address, soroban_sdk::Vec<Val>) {
    let e = env();
    e.ledger().set_sequence_number(10);
    e.mock_all_auths();
    let a = e.register(SignerAccount, ());
    let b = e.register(SignerAccount, ());
    let admin = Address::generate(&e);
    let [x, y] = [&a, &b].map(|user| {
        let asset = e
            .register_stellar_asset_contract_v2(admin.clone())
            .address();
        StellarAssetClient::new(&e, &asset).mint(user, &10000);
        asset
    });
    let id = e.register(wasm, ());
    let args = (a, b, x, y, 1000i128, 4500i128, 5000i128, 950i128).into_val(&e);
    (e, id, args)
}

#[test]
#[ignore = "requires pinned atomic_swap.wasm"]
fn signed_swaps() {
    for source in [
        include_str!("../examples/soroban-examples/atomic_swap/sdk_swap.soro"),
        include_str!("../examples/swap/swap.soro"),
    ] {
        signed_swap_cases(source);
    }
}

fn signed_swap_cases(source: &str) {
    use xdr::{SorobanCredentials::Address as Credential, WriteXdr};
    let modules = [
        soro::compile(source).unwrap(),
        std::fs::read("target/reference/atomic_swap.wasm").unwrap(),
    ];
    let recorded = modules.each_ref().map(|m| {
        let (e, id, args) = swap_fixture(m);
        e.invoke_contract::<()>(&id, &Symbol::new(&e, "swap"), args);
        e.to_snapshot().auth.0.pop().unwrap()
    });
    assert_eq!(recorded[0], recorded[1], "swap authorization trees differ");
    assert_eq!(recorded[0].len(), 2);
    for case in [
        "valid",
        "absent",
        "principal",
        "argument",
        "nested",
        "expired",
        "signature",
    ] {
        let runs = [0, 1].map(|side| {
            let (e, id, args) = swap_fixture(&modules[side]);
            let mut entries = Vec::new();
            for (i, (address, root)) in recorded[1 - side].iter().enumerate() {
                let mut invocation = root.clone();
                assert!(!invocation.sub_invocations.is_empty());
                let xdr::SorobanAuthorizedFunction::ContractFn(f) = &mut invocation.function else {
                    panic!()
                };
                assert_eq!(f.args.len(), 4);
                if i == 0 && case == "argument" {
                    let mut values = f.args.to_vec();
                    values.swap(0, 1);
                    f.args = values.try_into().unwrap();
                }
                if i == 1 && case == "nested" {
                    invocation.sub_invocations = Default::default();
                }
                let nonce = 900 + i as i64;
                let signature_expiration_ledger = if case == "expired" { 9 } else { 100 };
                let preimage = xdr::HashIdPreimage::SorobanAuthorization(
                    xdr::HashIdPreimageSorobanAuthorization {
                        network_id: e.ledger().network_id().to_array().into(),
                        nonce,
                        signature_expiration_ledger,
                        invocation: invocation.clone(),
                    },
                )
                .to_xdr(xdr::Limits::none())
                .unwrap();
                let hash = e
                    .crypto()
                    .sha256(&soroban_sdk::Bytes::from_slice(&e, &preimage));
                let mut sig = SigningKey::from_bytes(&[42; 32])
                    .sign(&hash.to_array())
                    .to_bytes();
                if case == "signature" {
                    sig[0] ^= 1;
                }
                entries.push(xdr::SorobanAuthorizationEntry {
                    root_invocation: invocation,
                    credentials: Credential(xdr::SorobanAddressCredentials {
                        address: if case == "principal" {
                            recorded[0][1 - i].0.clone()
                        } else {
                            address.clone()
                        },
                        nonce,
                        signature_expiration_ledger,
                        signature: ScVal::Bytes(sig.to_vec().try_into().unwrap()),
                    }),
                });
            }
            if case == "absent" {
                entries.clear();
            }
            let mut results = Vec::new();
            for attempt in 0..=usize::from(case == "valid") {
                e.set_auths(&entries);
                let before = e.to_ledger_snapshot().ledger_entries;
                let outcome =
                    e.try_invoke_contract::<(), Error>(&id, &Symbol::new(&e, "swap"), args.clone());
                assert_eq!(
                    outcome.is_ok(),
                    case == "valid" && attempt == 0,
                    "{case} {attempt} {outcome:?}"
                );
                if outcome.is_err() {
                    assert_eq!(before, e.to_ledger_snapshot().ledger_entries);
                }
                results.push(outcome.err().map(|v| v.unwrap()));
            }
            results
        });
        assert_eq!(runs[0], runs[1], "{case}");
    }
}

fn env() -> Env {
    let mut e = Env::default();
    let limits = InvocationResourceLimits::mainnet();
    e.cost_estimate().enforce_resource_limits(limits.clone());
    let budget = e.host().budget_cloned();
    assert_eq!(
        budget.get_cpu_insns_remaining().unwrap(),
        limits.instructions as u64
    );
    assert_eq!(
        budget.get_mem_bytes_remaining().unwrap(),
        limits.mem_bytes as u64
    );
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    assert_eq!(e.to_ledger_snapshot().protocol_version, 30);
    e
}

fn paired(name: &str) -> [Vec<u8>; 2] {
    let src = std::fs::read_to_string(format!("target/generated/{name}/pair.soro")).unwrap();
    let soro = soro::compile(&src).unwrap();
    let rust = std::fs::read(format!("target/generated/wasm/{name}.wasm")).unwrap();
    assert!(
        soro.len() <= rust.len(),
        "{name}: {} > {}",
        soro.len(),
        rust.len()
    );
    [soro, rust]
}

fn parallel(n: usize, run: impl Fn(usize) + Sync) {
    let workers = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(16)
        .min(n.max(1));
    std::thread::scope(|s| {
        for worker in 0..workers {
            let run = &run;
            s.spawn(move || {
                for i in (worker..n).step_by(workers) {
                    run(i);
                }
            });
        }
    });
}

fn invoke<T: IntoVal<Env, Val> + TryFromVal<Env, Val> + Copy>(
    e: &Env,
    id: &Address,
    name: &str,
    a: T,
    b: T,
) -> Result<T, Error> {
    match e.try_invoke_contract::<T, Error>(id, &Symbol::new(e, name), (a, b).into_val(e)) {
        Ok(Ok(v)) => Ok(v),
        Err(Ok(err)) => Err(err),
        _ => panic!("invalid ABI: {name}"),
    }
}

#[test]
#[ignore = "requires correctness/generate.py"]
fn generated_programs() {
    parallel(100, |batch| {
        let modules = paired(&format!("batch{batch}"));
        let e = env();
        let ids = modules.map(|m| e.register(m.as_slice(), ()));
        for i in 0..100 {
            let seed = batch * 100 + i;
            for (a, b) in [(0, 1), (17, 91), (u32::MAX - 1, u32::MAX), (9, 2)] {
                let [s, r] = ids
                    .each_ref()
                    .map(|id| invoke(&e, id, &format!("p{i}"), a, b));
                assert_eq!(s, r, "seed {seed} ({a},{b})");
            }
        }
    });
}

fn sample(mut n: u64) -> i128 {
    n = n.wrapping_mul(0x9e3779b97f4a7c15);
    n = (n ^ (n >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    n = (n ^ (n >> 27)).wrapping_mul(0x94d049bb133111eb);
    ((n as i128) << 64) | (n ^ (n >> 31)) as i128
}

#[test]
fn critical() {
    let bytes = soro::compile(
        "contract Probe {
        pub fn plus(a: u32, b: u32) -> u32 { return a + b }
        pub fn times(a: u32, b: u32) -> u32 { return a * b }
        pub fn wide(a: i128, b: i128) -> i128 { return a + b }
        pub fn widen(a: i128, b: i128) -> i128 { return (a as i256 + b as i256) as i128 }
        pub fn product(a: i128, b: i128) -> i128 { return a * b }
        pub fn branch(a: u32, b: u32) -> u32 { return if a >= b { 1 } else { 1 / 0 } }
    }",
    )
    .unwrap();
    let e = env();
    let id = e.register(bytes.as_slice(), ());
    assert!(
        invoke(&e, &id, "plus", u32::MAX, 1).is_err(),
        "critical overflow"
    );
    assert!(
        invoke(&e, &id, "times", 1u32 << 16, 1u32 << 16).is_err(),
        "critical product overflow"
    );
    assert_eq!(
        invoke(&e, &id, "wide", i128::MIN, 1),
        Ok(i128::MIN + 1),
        "critical guest addition"
    );
    assert_eq!(
        invoke(&e, &id, "widen", i128::MIN, 1),
        Ok(i128::MIN + 1),
        "critical sign"
    );
    assert_eq!(invoke(&e, &id, "branch", 7u32, 7), Ok(1), "critical branch");
    let additive =
        soro::compile("contract Additive { pub fn add(a:i128,b:i128)->i128 { return a+b } }")
            .unwrap();
    let additive = e.register(additive.as_slice(), ());
    assert_eq!(
        invoke(&e, &additive, "add", -1i128, 1),
        Ok(0),
        "critical limb sign"
    );
}

#[test]
#[ignore = "million generated cases"]
fn primitives() {
    let modules = paired("primitives");
    let edges = [
        0,
        1,
        -1,
        i128::MIN,
        i128::MAX,
        i128::MIN + 1,
        i128::MAX - 1,
        (1 << 55) - 1,
        1 << 55,
        -(1 << 55),
        -(1 << 55) - 1,
        1 << 56,
        1 << 63,
        1 << 64,
        1 << 31,
        u32::MAX as i128,
    ];
    parallel(100, |batch| {
        let e = env();
        let ids = modules.each_ref().map(|m| e.register(m.as_slice(), ()));
        for j in 0..10_000 {
            let seed = batch * 10_000 + j;
            let k = seed / 8;
            let a = if k < 256 {
                edges[k / 16]
            } else {
                sample(k as u64)
            };
            let b = if k < 256 || k % 2 == 0 {
                edges[k % 16]
            } else {
                sample(k as u64 + 1)
            };
            macro_rules! check {
                ($ty:ty) => {{
                    let (a, b) = (a as $ty, b as $ty);
                    let (op, expected) = match seed % 4 {
                        0 => ("add", a.checked_add(b)),
                        1 => ("sub", a.checked_sub(b)),
                        2 => ("mul", a.checked_mul(b)),
                        _ => ("div", a.checked_div(b)),
                    };
                    let name = format!("{op}{}", stringify!($ty));
                    let [s, r] = ids.each_ref().map(|id| invoke(&e, id, &name, a, b));
                    assert_eq!(s, r, "seed {seed} {name}({a},{b})");
                    assert_eq!(s.ok(), expected, "seed {seed}");
                }};
            }
            if seed % 8 < 4 {
                check!(u32);
            } else {
                check!(i128);
            }
        }
    });
}

type LedgerState = Vec<(xdr::LedgerKey, xdr::LedgerEntry, Option<u32>)>;

#[derive(Debug, PartialEq)]
struct Trace {
    result: Result<ScVal, xdr::ScError>,
    ledger: LedgerState,
    auth: Vec<Vec<(xdr::ScAddress, xdr::SorobanAuthorizedInvocation)>>,
    events: Vec<(xdr::ContractEvent, bool)>,
}

#[path = "correctness/blend.rs"]
mod blend;

#[path = "support/benchmark.rs"]
mod benchmark;
#[path = "support/spec.rs"]
mod spec;
use spec::spec_entries;

use soro::resources;

#[derive(Debug, PartialEq)]
struct Input {
    ledger: u32,
    timestamp: u64,
    target: xdr::ScAddress,
    method: &'static str,
    args: ScVal,
}

struct Step {
    input: Input,
    physical_args: Option<ScVal>,
    implementation: xdr::Hash,
    protocol: u32,
    before: LedgerState,
    rollback: bool,
    trace: Trace,
    costs: [i64; 16],
}

fn measured_costs(e: &Env) -> [i64; 16] {
    let costs = resources::costs(&e.cost_estimate().resources());
    // Recording auth and metering can exhaust the observer independently
    // of the contract. Never accept a partial trace or a default counter.
    let budget = e.host().budget_cloned();
    assert!(!budget.shadow_cpu_limit_exceeded().unwrap());
    assert!(!budget.shadow_mem_limit_exceeded().unwrap());
    let limits = InvocationResourceLimits::mainnet();
    assert_eq!(
        budget.get_cpu_insns_consumed().unwrap() + budget.get_cpu_insns_remaining().unwrap(),
        limits.instructions as u64
    );
    // Memory consumption is a peak; remaining bytes reflect live allocations.
    assert!(costs[1] <= limits.mem_bytes && !budget.mem_limit_exceeded().unwrap());
    assert!(
        costs[0] > 0 && costs[1] > 0 && costs[12] > 0 && costs.iter().all(|&n| n >= 0),
        "{costs:?}"
    );
    costs
}

impl Step {
    fn register(
        e: &Env,
        log: &mut Vec<Self>,
        wasm: &[u8],
        args: impl soroban_sdk::ConstructorArgs,
    ) -> Address {
        let before = e.to_snapshot();
        let id = e.register(wasm, args);
        log.push(Self::deployed(e, wasm, &id, before));
        id
    }

    fn deployed(e: &Env, wasm: &[u8], id: &Address, before: Snapshot) -> Self {
        use sha2::{Digest, Sha256};
        let after = e.to_snapshot();
        let hash = implementation(&after, id).clone();
        assert_eq!(hash.0, <[u8; 32]>::from(Sha256::digest(wasm)));
        let mut trace = capture(
            e,
            after,
            &hash,
            before.auth.0.len(),
            Ok(ScVal::Address(id.into())),
        );
        let costs = measured_costs(e);
        // Only the executable in the root create authorization varies. Preserve
        // the deployer, preimage, constructor arguments and all sub-invocations.
        let mut creates = trace
            .auth
            .iter_mut()
            .flatten()
            .filter_map(|(_, invocation)| match &mut invocation.function {
                xdr::SorobanAuthorizedFunction::CreateContractV2HostFn(create) => Some(create),
                _ => None,
            });
        let create = creates.next().expect("missing deployment authorization");
        assert!(creates.next().is_none());
        assert_eq!(
            create.executable,
            xdr::ContractExecutable::Wasm(hash.clone())
        );
        create.executable = xdr::ContractExecutable::Wasm([0; 32].into());
        let args = ScVal::Vec(Some(create.constructor_args.clone().into()));
        Self {
            input: Input {
                ledger: before.ledger.sequence_number,
                timestamp: before.ledger.timestamp,
                target: id.into(),
                method: "__constructor",
                args,
            },
            before: normalized_ledger(before, &hash),
            physical_args: None,
            implementation: hash,
            protocol: soro::wasm_bytes::protocol(wasm).unwrap(),
            rollback: false,
            trace,
            costs,
        }
    }

    fn invoke(e: &Env, id: &Address, method: &'static str, args: soroban_sdk::Vec<Val>) -> Self {
        let before = e.to_snapshot();
        let hash = implementation(&before, id).clone();
        let wasm = before
            .ledger
            .ledger_entries
            .iter()
            .find_map(|(_, (entry, _))| {
                if let LedgerEntryData::ContractCode(code) = &entry.data
                    && code.hash == hash
                {
                    return Some(code.code.as_slice());
                }
                None
            })
            .expect("missing metered WASM");
        let protocol = soro::wasm_bytes::protocol(wasm).unwrap();
        let input = Input {
            ledger: before.ledger.sequence_number,
            timestamp: before.ledger.timestamp,
            target: id.into(),
            method,
            args: ScVal::try_from_val(e, &args.to_val()).unwrap(),
        };
        let result = invoke_xdr(e, id, method, args);
        // Blend's benchmark journal samples the two protocol-30 meters here,
        // independently of the paired rows emitted after the scenario.
        if protocol == 30 && std::env::var_os("SORO_BENCHMARK_EVIDENCE").is_some() {
            let resources = e.cost_estimate().resources();
            benchmark::record(
                "trace",
                serde_json::json!({
                    "implementation": hash.to_string(), "method": method,
                    "ok": result.is_ok(), "cpu": resources.instructions, "memory": resources.mem_bytes,
                }),
            );
        }
        let after = e.to_snapshot();
        let rollback =
            result.is_err() && before.ledger.ledger_entries == after.ledger.ledger_entries;
        let trace = capture(e, after, &hash, before.auth.0.len(), result);
        Self {
            input,
            physical_args: None,
            before: normalized_ledger(before, &hash),
            implementation: hash,
            protocol,
            rollback,
            trace,
            costs: measured_costs(e),
        }
    }
}

#[path = "correctness/amm.rs"]
mod amm;

#[path = "correctness/integration.rs"]
mod integration;

#[path = "correctness/translation.rs"]
mod translation;

#[test]
#[ignore = "requires conformance/protocols.py governor"]
fn governor_interfaces() {
    amm::check_interfaces("conformance/protocol-tests.txt", "governor_", 5);
}

#[test]
#[ignore = "requires conformance/protocols.py reflector"]
fn reflector_interfaces() {
    amm::check_interfaces("conformance/protocol-tests.txt", "reflector_", 2);
}

fn invoke_xdr(
    e: &Env,
    id: &Address,
    name: &str,
    args: soroban_sdk::Vec<Val>,
) -> Result<ScVal, xdr::ScError> {
    match e.try_invoke_contract::<Val, Error>(id, &Symbol::new(e, name), args) {
        Ok(Ok(v)) => Ok(ScVal::try_from_val(e, &v).unwrap()),
        Err(Ok(err)) => Err(err.try_into().unwrap()),
        _ => panic!("invalid outcome"),
    }
}

fn implementation<'a>(initial: &'a Snapshot, id: &Address) -> &'a xdr::Hash {
    let address: xdr::ScAddress = id.into();
    initial
        .ledger
        .ledger_entries
        .iter()
        .find_map(|(_, (v, _))| {
            if let LedgerEntryData::ContractData(d) = &v.data
                && d.contract == address
                && d.key == ScVal::LedgerKeyContractInstance
                && let ScVal::ContractInstance(i) = &d.val
                && let xdr::ContractExecutable::Wasm(hash) = &i.executable
            {
                Some(hash)
            } else {
                None
            }
        })
        .expect("missing metered WASM instance")
}

fn trace(e: &Env, id: &Address, name: &str, args: soroban_sdk::Vec<Val>) -> Trace {
    let initial = e.to_snapshot();
    let implementation = implementation(&initial, id);
    let result = invoke_xdr(e, id, name, args);
    capture(
        e,
        e.to_snapshot(),
        implementation,
        initial.auth.0.len(),
        result,
    )
}

fn normalized_ledger(snapshot: Snapshot, implementation: &xdr::Hash) -> LedgerState {
    let mut ledger: Vec<_> = snapshot
        .ledger
        .ledger_entries
        .into_iter()
        .map(|(k, (mut v, ttl))| {
            // The two implementations have different code hashes, including in the instance.
            let mut key = *k;
            if let xdr::LedgerKey::ContractCode(c) = &mut key
                && &c.hash == implementation
            {
                c.hash = [0; 32].into();
            }
            match &mut v.data {
                LedgerEntryData::ContractCode(c) if &c.hash == implementation => {
                    use sha2::{Digest, Sha256};
                    assert_eq!(Sha256::digest(c.code.as_slice())[..], implementation.0);
                    c.hash = [0; 32].into();
                    c.code = Default::default();
                    c.ext = xdr::ContractCodeEntryExt::V0;
                }
                LedgerEntryData::ContractData(d) => {
                    if let ScVal::ContractInstance(i) = &mut d.val
                        && i.executable == xdr::ContractExecutable::Wasm(implementation.clone())
                    {
                        i.executable = xdr::ContractExecutable::Wasm([0; 32].into());
                    }
                }
                _ => {}
            }
            (key, *v, ttl)
        })
        .collect();
    ledger.sort_by(|a, b| a.0.cmp(&b.0));
    ledger
}

fn capture(
    e: &Env,
    mut snapshot: Snapshot,
    implementation: &xdr::Hash,
    before: usize,
    result: Result<ScVal, xdr::ScError>,
) -> Trace {
    let auth = snapshot.auth.0.split_off(before);
    let events = e.host().get_events().unwrap().0.into_iter().filter_map(|h| {
        let xdr::ContractEventBody::V0(body) = &h.event.body;
        if h.event.type_ == xdr::ContractEventType::Diagnostic &&
            !matches!(body.topics.first(),Some(ScVal::Symbol(s)) if s.to_string()=="fn_call" || s.to_string()=="fn_return") {
            return None;
        }
        Some((h.event,h.failed_call))
    }).collect();
    Trace {
        result,
        ledger: normalized_ledger(snapshot, implementation),
        auth,
        events,
    }
}

#[test]
#[ignore = "requires pinned reference contracts"]
fn trace_examples() {
    for case in ["errors", "events", "ttl", "swap", "sdk_swap"] {
        let swap = matches!(case, "swap" | "sdk_swap");
        let reference = if swap { "atomic_swap" } else { case };
        let source = match case {
            "swap" => "examples/swap/swap.soro".to_owned(),
            "sdk_swap" => "examples/soroban-examples/atomic_swap/sdk_swap.soro".to_owned(),
            _ => format!("examples/soroban-examples/{case}/{case}.soro"),
        };
        let modules = [
            soro::compile(&std::fs::read_to_string(source).unwrap()).unwrap(),
            std::fs::read(format!("target/reference/{reference}.wasm")).unwrap(),
        ];
        let [s, r] = modules.map(|m| {
            if swap {
                let (e, id, args) = swap_fixture(&m);
                e.host().enable_debug().unwrap();
                return vec![trace(&e, &id, "swap", args)];
            }
            let e = env();
            e.host().enable_debug().unwrap();
            e.ledger().set_min_persistent_entry_ttl(500);
            let id = e.register(m.as_slice(), ());
            let ops = if case == "ttl" {
                vec![
                    "setup",
                    "extend_persistent",
                    "extend_instance",
                    "extend_temporary",
                ]
            } else {
                vec!["increment"; 6]
            };
            ops.into_iter()
                .map(|op| trace(&e, &id, op, soroban_sdk::vec![&e]))
                .collect()
        });
        for (i, (a, b)) in s.iter().zip(&r).enumerate() {
            assert_eq!(a.result, b.result, "{case} outcome {i}");
            assert_eq!(a.auth, b.auth, "{case} authorization {i}");
            assert_eq!(a.events, b.events, "{case} events {i}");
            assert_eq!(a.ledger, b.ledger, "{case} ledger {i}");
            if case == "errors" && i == 5 {
                assert_eq!(a.result, Err(xdr::ScError::Contract(1)));
                assert_eq!(a.ledger, s[i - 1].ledger);
            } else {
                assert!(a.result.is_ok());
            }
        }
    }
}

#[test]
#[ignore = "requires pinned token.wasm"]
fn token_model() {
    use soroban_sdk::{MuxedAddress, testutils::MuxedAddress as _};
    let modules = [
        soro::compile(include_str!(
            "../examples/soroban-examples/reference_token/reference_token.soro"
        ))
        .unwrap(),
        std::fs::read("target/reference/token.wasm").unwrap(),
    ];
    parallel(1000, |seed| {
        let pair = modules.each_ref().map(|m| {
            let e = env();
            e.host().enable_debug().unwrap();
            e.mock_all_auths();
            let admin = Address::generate(&e);
            let text = soroban_sdk::String::from_str(&e, "Test");
            let id = e.register(m.as_slice(), (admin, 7u32, text.clone(), text));
            let users = [Address::generate(&e), Address::generate(&e)];
            (e, id, users)
        });
        let mut balances = [0i128; 2];
        let mut supply = 0;
        for step in 0..12 {
            let bits = sample((seed * 12 + step) as u64) as usize;
            let from = bits % 2;
            let to = (bits >> 1) % 2;
            let amount = ((bits >> 2) % 1000) as i128;
            let op = if step == 0 {
                "mint"
            } else {
                ["mint", "transfer", "burn", "transfer"][(bits >> 12) % 4]
            };
            let valid = op == "mint" || balances[from] >= amount;
            let [s, r] = pair.each_ref().map(|(e, id, u)| {
                let before = e.to_ledger_snapshot().ledger_entries;
                let args = if op == "transfer" {
                    let target = match seed % 3 {
                        0 => MuxedAddress::new(&u[to], 0),
                        1 => MuxedAddress::new(&u[to], u64::MAX),
                        _ => MuxedAddress::from(&u[to]),
                    };
                    (&u[from], target, amount).into_val(e)
                } else {
                    (&u[from], amount).into_val(e)
                };
                let observation = trace(e, id, op, args);
                if !valid {
                    assert_eq!(before, e.to_ledger_snapshot().ledger_entries);
                }
                observation
            });
            assert_eq!(s.result.is_ok(), valid, "seed {seed} step {step}");
            assert_eq!(s, r, "seed {seed} step {step} {op}");
            if valid {
                match op {
                    "mint" => {
                        balances[from] += amount;
                        supply += amount;
                    }
                    "burn" => {
                        balances[from] -= amount;
                        supply -= amount;
                    }
                    _ => {
                        balances[from] -= amount;
                        balances[to] += amount;
                    }
                }
            }
            assert_eq!(balances[0] + balances[1], supply);
            for (i, expected) in balances.iter().enumerate() {
                let [s, r] = pair
                    .each_ref()
                    .map(|(e, id, u)| trace(e, id, "balance", (&u[i],).into_val(e)));
                assert_eq!(s, r, "seed {seed} step {step} balance {i}");
                assert_eq!(
                    s.result,
                    Ok(ScVal::I128(xdr::Int128Parts {
                        hi: 0,
                        lo: *expected as u64
                    }))
                );
            }
        }
    });
}

#[test]
#[ignore = "requires pinned auth.wasm"]
fn stateful() {
    let modules = [
        soro::compile(include_str!("../examples/soroban-examples/auth/auth.soro")).unwrap(),
        soro::compile(include_str!("../examples/tallies/tallies.soro")).unwrap(),
        std::fs::read("target/reference/auth.wasm").unwrap(),
    ];
    parallel(100_000, |seed| {
        let hosts = modules.each_ref().map(|m| {
            let e = env();
            e.host().enable_debug().unwrap();
            e.mock_all_auths();
            let id = e.register(m.as_slice(), ());
            let users = [Address::generate(&e), Address::generate(&e)];
            (e, id, users)
        });
        let mut model = [0u32; 2];
        let mut previous = None;
        for (step, (index, n)) in [
            (0, seed as u32 + 1),
            (1, sample(seed as u64) as u32),
            (0, u32::MAX),
            (seed % 2, 7),
        ]
        .into_iter()
        .enumerate()
        {
            let [s, tallies, r] = hosts
                .each_ref()
                .map(|(e, id, users)| trace(e, id, "increment", (&users[index], n).into_val(e)));
            assert_eq!(s, r, "auth seed {seed} step {step}");
            assert_eq!(tallies, r, "Tallies seed {seed} step {step}");
            assert!(!s.events.is_empty() && !s.auth.is_empty());
            if let Some(next) = model[index].checked_add(n) {
                assert_eq!(s.result, Ok(ScVal::U32(next)));
                model[index] = next;
            } else {
                assert!(s.result.is_err());
                assert_eq!(previous.as_ref(), Some(&s.ledger));
            }
            previous = Some(s.ledger);
        }
    });
}
