use ed25519_dalek::{Signer, SigningKey};
use soroban_sdk::{
    Address, Env, Error, IntoVal, Symbol, TryFromVal, Val,
    testutils::{Address as _, EnvTestConfig},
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
    use xdr::{SorobanCredentials::Address as Credential, WriteXdr};
    let modules = [
        soro::compile(include_str!("../examples/swap.soro")).unwrap(),
        std::fs::read("target/reference/atomic_swap.wasm").unwrap(),
    ];
    let recorded = modules.each_ref().map(|m| {
        let (e, id, args) = swap_fixture(m);
        e.invoke_contract::<()>(&id, &Symbol::new(&e, "swap"), args);
        e.to_snapshot().auth.0.pop().unwrap()
    });
    assert_eq!(recorded[0], recorded[1]);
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
    std::thread::scope(|s| {
        for worker in 0..16 {
            let run = &run;
            s.spawn(move || {
                for i in (worker..n).step_by(16) {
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
        pub fn wide(a: i128, b: i128) -> i128 { return a + b }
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
    assert_eq!(
        invoke(&e, &id, "wide", i128::MIN, 1),
        Ok(i128::MIN + 1),
        "critical sign"
    );
    assert_eq!(invoke(&e, &id, "branch", 7u32, 7), Ok(1), "critical branch");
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
    parallel(1000, |batch| {
        let e = env();
        let ids = modules.each_ref().map(|m| e.register(m.as_slice(), ()));
        for j in 0..1000 {
            let seed = batch * 1000 + j;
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

#[derive(Debug, PartialEq)]
struct Trace {
    result: Result<ScVal, xdr::ScError>,
    ledger: Vec<(xdr::LedgerKey, xdr::LedgerEntry, Option<u32>)>,
    auth: Vec<Vec<(xdr::ScAddress, xdr::SorobanAuthorizedInvocation)>>,
    events: Vec<(xdr::ContractEvent, bool)>,
}

mod blend {
    use super::*;
    use soroban_sdk::{String as Text, contracttype};
    use std::collections::BTreeMap;

    // Compare every callable signature, including argument names used by
    // Stellar CLI. Ignore documentation and Rust-only internal structs.
    fn api(
        wasm: &[u8],
    ) -> (
        BTreeMap<String, xdr::ScSpecFunctionV0>,
        BTreeMap<String, xdr::ScSpecUdtStructV0>,
    ) {
        use xdr::{Limited, Limits, ReadXdr, ScSpecEntry};
        let mut functions = BTreeMap::new();
        let mut structs = BTreeMap::new();
        for section in wasmparser::Parser::new(0).parse_all(wasm) {
            let wasmparser::Payload::CustomSection(s) = section.unwrap() else {
                continue;
            };
            if s.name() != "contractspecv0" {
                continue;
            }
            let mut bytes = s.data();
            while !bytes.is_empty() {
                match ScSpecEntry::read_xdr(&mut Limited::new(&mut bytes, Limits::none())).unwrap()
                {
                    ScSpecEntry::FunctionV0(mut f) => {
                        f.doc = Default::default();
                        assert!(functions.insert(f.name.to_string(), f).is_none());
                    }
                    ScSpecEntry::UdtStructV0(mut s) => {
                        s.doc = Default::default();
                        s.fields = s
                            .fields
                            .iter()
                            .cloned()
                            .map(|mut field| {
                                field.doc = Default::default();
                                field
                            })
                            .collect::<Vec<_>>()
                            .try_into()
                            .unwrap();
                        structs.insert(s.name.to_string(), s);
                    }
                    _ => {}
                }
            }
        }
        assert!(!functions.is_empty());
        (functions, structs)
    }
    fn check_pair(rust: &[u8], soro: &[u8]) {
        assert!(soro.len() <= rust.len(), "{} > {}", soro.len(), rust.len());
        let (rf, rs) = api(rust);
        let (sf, ss) = api(soro);
        assert_eq!(rf.keys().collect::<Vec<_>>(), sf.keys().collect::<Vec<_>>());
        for (name, f) in sf {
            assert_eq!(rf[&name], f, "{name}");
        }
        for (name, s) in ss {
            assert_eq!(rs[&name], s, "{name}");
        }
    }

    #[contracttype]
    #[derive(Clone)]
    struct PoolInitMeta {
        pool_hash: BytesN<32>,
        backstop: Address,
        blnd_id: Address,
    }

    fn factory(wasm: &[u8], pool: &[u8]) -> Vec<Trace> {
        let e = env();
        e.host().enable_debug().unwrap();
        let meta = PoolInitMeta {
            pool_hash: e.deployer().upload_contract_wasm(pool),
            backstop: Address::generate(&e),
            blnd_id: Address::generate(&e),
        };
        let id = e.register(wasm, (meta,));
        let admin = Address::generate(&e);
        let oracle = Address::generate(&e);
        let mut log = vec![];
        let deploy = |rate: u32, positions: u32, min: i128, salt: u8| {
            trace(
                &e,
                &id,
                "deploy",
                (
                    &admin,
                    Text::from_str(&e, "Lending"),
                    BytesN::from_array(&e, &[salt; 32]),
                    &oracle,
                    rate,
                    positions,
                    min,
                )
                    .into_val(&e),
            )
        };
        let unknown = trace(&e, &id, "is_pool", (&oracle,).into_val(&e));
        assert_eq!(unknown.result, Ok(ScVal::Bool(false)));
        log.push(unknown);
        e.set_auths(&[]);
        let denied = deploy(0, 2, 0, 0);
        assert!(denied.result.is_err());
        log.push(denied);
        e.mock_all_auths();
        for (r, n, m) in [(10_000_000, 2, 0), (0, 1, 0), (0, 61, 0), (0, 2, -1)] {
            let t = deploy(r, n, m, 0);
            assert_eq!(t.result, Err(xdr::ScError::Contract(1300)));
            log.push(t);
        }
        for (r, n, m, s) in [(0, 2, 0, 0), (9_999_999, 60, i128::MAX, 1)] {
            let t = deploy(r, n, m, s);
            let child = Address::try_from_val(&e, t.result.as_ref().unwrap()).unwrap();
            log.push(t);
            let found = trace(&e, &id, "is_pool", (&child,).into_val(&e));
            assert_eq!(found.result, Ok(ScVal::Bool(true)));
            log.push(found);
            let duplicate = deploy(r, n, m, s);
            assert!(duplicate.result.is_err());
            log.push(duplicate);
        }
        log
    }
    #[test]
    #[ignore = "requires python3 conformance/blend.py"]
    fn factory_parity() {
        let pool = std::fs::read("target/reference/blend_pool.wasm").unwrap();
        let rust = std::fs::read("target/reference/blend_factory.wasm").unwrap();
        let soro = soro::compile(include_str!("../examples/blend/factory.soro")).unwrap();
        check_pair(&rust, &soro);
        let a = factory(&rust, &pool);
        let b = factory(&soro, &pool);
        compare(a, b);
    }
    fn compare(a: Vec<Trace>, b: Vec<Trace>) {
        assert_eq!(a.len(), b.len());
        for (i, (a, b)) in a.iter().zip(&b).enumerate() {
            assert_eq!(a.result, b.result, "outcome {i}");
            assert_eq!(a.auth, b.auth, "auth {i}");
            assert_eq!(a.events, b.events, "events {i}");
            assert_eq!(a.ledger, b.ledger, "ledger {i}");
        }
    }
    #[contracttype]
    #[derive(Clone)]
    struct ReserveConfig {
        index: u32,
        decimals: u32,
        c_factor: u32,
        l_factor: u32,
        util: u32,
        max_util: u32,
        r_base: u32,
        r_one: u32,
        r_two: u32,
        r_three: u32,
        reactivity: u32,
        supply_cap: i128,
        enabled: bool,
    }

    #[contracttype]
    #[derive(Clone)]
    struct Request {
        request_type: u32,
        address: Address,
        amount: i128,
    }
    #[contracttype]
    #[derive(Clone)]
    struct FlashLoan {
        contract: Address,
        asset: Address,
        amount: i128,
    }
    #[contracttype]
    #[derive(Clone)]
    struct ReserveEmissionMetadata {
        res_index: u32,
        res_type: u32,
        share: u64,
    }
    #[contracttype]
    #[derive(Clone)]
    pub struct PoolBackstopData {
        tokens: i128,
        shares: i128,
        q4w_pct: i128,
        blnd: i128,
        usdc: i128,
        token_spot_price: i128,
    }
    #[contracttype]
    #[derive(Clone)]
    pub struct PriceData {
        price: i128,
        timestamp: u64,
    }
    #[contract]
    struct Market;
    #[contractimpl]
    impl Market {
        pub fn is_pool(_pool: Address) -> bool {
            true
        }
        pub fn get_total_supply() -> i128 {
            10_000_000
        }
        pub fn get_balance(_token: Address) -> i128 {
            10_000_000
        }
        pub fn transfer(from: Address, _to: Address, amount: i128) {
            from.require_auth();
            assert!(amount > 0);
        }
        pub fn get_last_distro(e: Env, _contract: Address) -> u64 {
            if e.ledger().timestamp() < 200_000 {
                soroban_sdk::panic_with_error!(&e, Error::from_contract_error(1))
            }
            e.ledger().timestamp()
        }
        pub fn drop(list: soroban_sdk::Vec<(Address, i128)>) {
            assert_eq!(list.last().unwrap().1, 1_000_000_000_000);
        }
        pub fn dep_tokn_amt_in_get_lp_tokns_out(
            e: Env,
            token: Address,
            amount: i128,
            minimum: i128,
            user: Address,
        ) -> i128 {
            let expiry = (e.ledger().sequence() / 100000 + 1) * 100000;
            soroban_sdk::token::TokenClient::new(&e, &token).approve(
                &user,
                &e.current_contract_address(),
                &amount,
                &expiry,
            );
            assert!(amount >= minimum);
            amount
        }
        pub fn backstop_token(e: Env) -> Address {
            e.current_contract_address()
        }
        pub fn donate(from: Address, pool_address: Address, amount: i128) {
            from.require_auth();
            pool_address.require_auth();
            assert!(amount > 0);
        }
        pub fn draw(pool_address: Address, amount: i128, _to: Address) {
            pool_address.require_auth();
            assert!(amount > 0);
        }
        pub fn pool_data(_pool: Address) -> PoolBackstopData {
            PoolBackstopData {
                tokens: 1,
                shares: 1,
                q4w_pct: 0,
                blnd: 1_000_000_000_000,
                usdc: 1_000_000_000_000,
                token_spot_price: 5,
            }
        }
        pub fn decimals() -> u32 {
            7
        }
        pub fn gulp_emissions(_pool: Address) -> i128 {
            604_800_000_000
        }
        pub fn exec_op(e: Env, caller: Address, token: Address, amount: i128, fee: i128) {
            assert_eq!(fee, 0);
            soroban_sdk::token::TokenClient::new(&e, &token).transfer(
                &e.current_contract_address(),
                &caller,
                &amount,
            );
        }
        pub fn lastprice(e: Env, _asset: soroban_sdk::Vec<Val>) -> Option<PriceData> {
            Some(PriceData {
                price: 10_000_000,
                timestamp: e.ledger().timestamp(),
            })
        }
    }
    fn pool(wasm: &[u8]) -> Vec<Trace> {
        let e = env();
        e.mock_all_auths_allowing_non_root_auth();
        e.host().enable_debug().unwrap();
        let [admin, next] = std::array::from_fn(|_| Address::generate(&e));
        let blnd = e
            .register_stellar_asset_contract_v2(admin.clone())
            .address();
        let oracle = e.register(Market, ());
        let bstop = e.register(Market, ());
        let asset = e
            .register_stellar_asset_contract_v2(admin.clone())
            .address();
        StellarAssetClient::new(&e, &asset).mint(&admin, &2_000_000_000);
        let id = e.register(
            wasm,
            (
                &admin,
                Text::from_str(&e, "Pool"),
                &oracle,
                1u32,
                5u32,
                0i128,
                &bstop,
                &blnd,
            ),
        );
        let mut log = vec![];
        let mut call = |name: &str, args, err: Option<u32>| {
            let t = trace(&e, &id, name, args);
            assert_eq!(
                t.result.as_ref().err(),
                err.map(xdr::ScError::Contract).as_ref(),
                "{name}"
            );
            log.push(t);
        };
        let empty = || soroban_sdk::vec![&e];
        call("get_config", empty(), None);
        call("get_admin", empty(), None);
        call("accept_admin", empty(), Some(1200));
        call("propose_admin", (&next,).into_val(&e), None);
        call("accept_admin", empty(), None);
        call("get_admin", empty(), None);
        call("update_pool", (0u32, 1u32, 0i128).into_val(&e), Some(1201));
        call("update_pool", (100u32, 60u32, 1i128).into_val(&e), None);
        call("get_config", empty(), None);
        call("get_positions", (&admin,).into_val(&e), None);
        call("get_reserve_list", empty(), None);
        let mut m = ReserveConfig {
            index: 9,
            decimals: 19,
            c_factor: 8_000_000,
            l_factor: 9_000_000,
            util: 7_000_000,
            max_util: 9_000_000,
            r_base: 1000,
            r_one: 10_000,
            r_two: 100_000,
            r_three: 1_000_000,
            reactivity: 100,
            supply_cap: 1_000_000_000,
            enabled: true,
        };
        call("queue_set_reserve", (&asset, &m).into_val(&e), Some(1202));
        m.decimals = 7;
        call("queue_set_reserve", (&asset, &m).into_val(&e), None);
        call("queue_set_reserve", (&asset, &m).into_val(&e), Some(1200));
        call("cancel_set_reserve", (&asset,).into_val(&e), None);
        for _ in 0..2 {
            call("queue_set_reserve", (&asset, &m).into_val(&e), None);
            call("set_reserve", (&asset,).into_val(&e), None);
            call("get_reserve", (&asset,).into_val(&e), None);
            call("get_reserve_list", empty(), None);
        }
        let requests = |steps: &[(u32, i128)]| {
            let mut list = soroban_sdk::Vec::new(&e);
            for &(request_type, amount) in steps {
                list.push_back(Request {
                    request_type,
                    address: asset.clone(),
                    amount,
                });
            }
            (&admin, &admin, &admin, list).into_val(&e)
        };
        call("submit", requests(&[(0, 1)]), Some(1206));
        call("update_status", empty(), Some(1204));
        call("set_status", (0u32,).into_val(&e), None);
        call("update_status", empty(), None);
        call("submit", requests(&[(0, -1)]), Some(8));
        call("submit", requests(&[(0, 0)]), Some(1216));
        call("submit", requests(&[(0, 1_000_000_001)]), Some(1220));
        call(
            "submit",
            requests(&[(0, 500_000_000), (2, 300_000_000)]),
            None,
        );
        call("submit", requests(&[(4, 790_000_000)]), Some(1207));
        call("submit", requests(&[(4, 250_000_000)]), Some(1205));
        call("submit", requests(&[(4, 100_000_000)]), None);
        call("get_positions", (&admin,).into_val(&e), None);
        call("submit", requests(&[(3, 300_000_000)]), Some(1205));
        e.ledger().set_timestamp(86400);
        call("get_reserve", (&asset,).into_val(&e), None);
        call("submit", requests(&[(5, 110_000_000)]), None);
        call(
            "submit",
            requests(&[(1, 1_000_000_000), (3, 1_000_000_000)]),
            None,
        );
        call("get_positions", (&admin,).into_val(&e), None);
        soroban_sdk::token::TokenClient::new(&e, &asset).approve(&admin, &id, &10_000_000, &100);
        call(
            "submit_with_allowance",
            requests(&[(0, 10_000_000), (1, 1_000_000)]),
            None,
        );
        call("gulp", (&asset,).into_val(&e), None);
        call("bad_debt", (&admin,).into_val(&e), Some(1200));
        call("del_auction", (0u32, &admin).into_val(&e), Some(1200));
        call("submit", requests(&[(9, 0)]), Some(1200));
        let loan = FlashLoan {
            contract: oracle.clone(),
            asset: asset.clone(),
            amount: 500_000,
        };
        let repay = soroban_sdk::vec![
            &e,
            Request {
                request_type: 5,
                address: asset.clone(),
                amount: 500_001
            }
        ];
        call("flash_loan", (&admin, loan, repay).into_val(&e), None);
        let config = |share: u64| {
            (soroban_sdk::vec![
                &e,
                ReserveEmissionMetadata {
                    res_index: 0,
                    res_type: 1,
                    share
                }
            ],)
                .into_val(&e)
        };
        let claim = |i: u32| (&admin, soroban_sdk::vec![&e, i], &admin).into_val(&e);
        call("get_reserve_emissions", (1u32,).into_val(&e), None);
        call("get_user_emissions", (&admin, 1u32).into_val(&e), None);
        call("claim", claim(2), Some(1200));
        call("claim", claim(1), None);
        call("set_emissions_config", config(0), Some(1200));
        call("set_emissions_config", config(u64::MAX), None);
        call("gulp_emissions", empty(), None);
        call("get_reserve_emissions", (1u32,).into_val(&e), None);
        e.ledger().set_timestamp(86_500);
        call("submit", requests(&[(0, 10_000_000)]), None);
        call("get_user_emissions", (&admin, 1u32).into_val(&e), None);
        call("gulp_emissions", empty(), None);
        StellarAssetClient::new(&e, &blnd).mint(&bstop, &2_000_000_000_000);
        soroban_sdk::token::TokenClient::new(&e, &blnd).approve(
            &bstop,
            &id,
            &2_000_000_000_000,
            &100,
        );
        e.ledger().set_timestamp(800_000);
        call("claim", claim(1), None);
        call("claim", claim(1), None);
        call("get_user_emissions", (&admin, 1u32).into_val(&e), None);
        let lot = soroban_sdk::vec![&e, asset.clone()];
        let bid = soroban_sdk::vec![&e, bstop.clone()];
        let interest = || (2u32, &bstop, &bid, &lot, 100u32).into_val(&e);
        call(
            "new_auction",
            (0u32, &admin, &lot, &lot, 50u32).into_val(&e),
            Some(1211),
        );
        call(
            "new_auction",
            (1u32, &bstop, &lot, &bid, 100u32).into_val(&e),
            Some(1221),
        );
        StellarAssetClient::new(&e, &asset).mint(&id, &3_000_000_000);
        call("gulp", (&asset,).into_val(&e), None);
        call("new_auction", interest(), None);
        call("new_auction", interest(), Some(1212));
        let key = || (2u32, &bstop).into_val(&e);
        call("get_auction", key(), None);
        call("del_auction", key(), Some(1200));
        let block = e.ledger().sequence() + 1;
        let fill = |amount: i128| {
            (
                &admin,
                &admin,
                &admin,
                soroban_sdk::vec![
                    &e,
                    Request {
                        request_type: 8,
                        address: bstop.clone(),
                        amount
                    }
                ],
            )
                .into_val(&e)
        };
        e.ledger().set_sequence_number(block + 100);
        call("submit", fill(101), Some(1200));
        call("submit", fill(50), None);
        call("get_auction", key(), None);
        e.ledger().set_sequence_number(block + 300);
        call("submit", fill(100), None);
        call("get_reserve", (&asset,).into_val(&e), None);
        // Lower the collateral factor after the timelock. A late fill takes
        // the collateral for zero bid, leaving the debt with the backstop.
        call(
            "submit",
            requests(&[(2, 100_000_000), (4, 60_000_000)]),
            None,
        );
        m.c_factor = 1_000_000;
        call("queue_set_reserve", (&asset, &m).into_val(&e), None);
        call("set_reserve", (&asset,).into_val(&e), Some(1203));
        e.ledger().set_timestamp(1_404_800);
        call("set_reserve", (&asset,).into_val(&e), None);
        call(
            "new_auction",
            (0u32, &admin, &lot, &lot, 100u32).into_val(&e),
            None,
        );
        call("submit", requests(&[]), Some(1212));
        let take = |kind: u32, user: &Address| {
            (
                &next,
                &next,
                &next,
                soroban_sdk::vec![
                    &e,
                    Request {
                        request_type: kind,
                        address: user.clone(),
                        amount: 100
                    }
                ],
            )
                .into_val(&e)
        };
        e.ledger().set_sequence_number(block + 701);
        call("submit", take(6, &admin), None);
        call("get_positions", (&bstop,).into_val(&e), None);
        call(
            "new_auction",
            (1u32, &bstop, &lot, &bid, 100u32).into_val(&e),
            None,
        );
        e.ledger().set_sequence_number(block + 1102);
        call("submit", take(7, &bstop), None);
        log
    }

    fn rewards(wasm: &[u8]) -> Vec<Trace> {
        let e = env();
        e.mock_all_auths();
        e.host().enable_debug().unwrap();
        let [user, pool, usdc] = std::array::from_fn(|_| Address::generate(&e));
        let token = e.register(Market, ());
        let blnd = e.register_stellar_asset_contract_v2(user.clone()).address();
        let id = e.register(
            wasm,
            (
                &token,
                &token,
                &blnd,
                &usdc,
                &token,
                soroban_sdk::Vec::<(Address, i128)>::new(&e),
            ),
        );
        let mut log = vec![];
        let mut call = |name: &str, args, err: Option<u32>| {
            let t = trace(&e, &id, name, args);
            assert_eq!(
                t.result.as_ref().err(),
                err.map(xdr::ScError::Contract).as_ref(),
                "{name}"
            );
            log.push(t);
        };
        let empty = || soroban_sdk::vec![&e];
        let add = || (&pool, None::<Address>).into_val(&e);
        let claim = || (&user, soroban_sdk::vec![&e, pool.clone()], 1i128).into_val(&e);
        e.ledger().set_timestamp(90_000);
        call("add_reward", add(), Some(1002));
        call("claim", claim(), Some(1000));
        call(
            "deposit",
            (&user, &pool, 2_000_000_000_000i128).into_val(&e),
            None,
        );
        call("pool_data", (&pool,).into_val(&e), None);
        call("add_reward", add(), None);
        call("add_reward", add(), Some(1000));
        call("remove_reward", (&pool,).into_val(&e), Some(1000));
        call("reward_zone", empty(), None);
        call("distribute", empty(), None);
        call("distribute", empty(), Some(1000));
        e.ledger().set_timestamp(190_000);
        call("distribute", empty(), None);
        call("drop", empty(), None);
        call("gulp_emissions", (&pool,).into_val(&e), None);
        call("gulp_emissions", (&pool,).into_val(&e), Some(1000));
        e.ledger().set_timestamp(200_000);
        call("distribute", empty(), None);
        call(
            "queue_withdrawal",
            (&user, &pool, 500_000_000_000i128).into_val(&e),
            None,
        );
        e.ledger().set_timestamp(300_000);
        call("distribute", empty(), None);
        call("gulp_emissions", (&pool,).into_val(&e), None);
        call("claim", claim(), None);
        call("claim", claim(), None);
        call("user_balance", (&pool, &user).into_val(&e), None);
        log
    }
    fn backstop(wasm: &[u8]) -> Vec<Trace> {
        let e = env();
        e.mock_all_auths();
        e.host().enable_debug().unwrap();
        let [admin, oracle, blnd, usdc, user, emitter] =
            std::array::from_fn(|_| Address::generate(&e));
        let token = e
            .register_stellar_asset_contract_v2(admin.clone())
            .address();
        StellarAssetClient::new(&e, &token).mint(&user, &10000);
        let pool_wasm = std::fs::read("target/reference/blend_pool.wasm").unwrap();
        let factory_wasm = std::fs::read("target/reference/blend_factory.wasm").unwrap();
        let id = Address::generate(&e);
        let factory = e.register(
            factory_wasm.as_slice(),
            (PoolInitMeta {
                pool_hash: e.deployer().upload_contract_wasm(pool_wasm.as_slice()),
                backstop: id.clone(),
                blnd_id: blnd.clone(),
            },),
        );
        let list = soroban_sdk::vec![&e, (user.clone(), 55i128)];
        e.register_at(&id, wasm, (&token, &emitter, &blnd, &usdc, &factory, list));
        let child: Address = e.invoke_contract(
            &factory,
            &Symbol::new(&e, "deploy"),
            (
                &admin,
                Text::from_str(&e, "Pool"),
                BytesN::from_array(&e, &[9; 32]),
                &oracle,
                0u32,
                2u32,
                0i128,
            )
                .into_val(&e),
        );
        let mut log = vec![];
        let mut call = |name: &str, args, err: Option<u32>| {
            let t = trace(&e, &id, name, args);
            assert_eq!(
                t.result.as_ref().err(),
                err.map(xdr::ScError::Contract).as_ref(),
                "{name}"
            );
            log.push(t);
        };
        call("backstop_token", soroban_sdk::vec![&e], None);
        call("reward_zone", soroban_sdk::vec![&e], None);
        call("user_balance", (&child, &user).into_val(&e), None);
        call("deposit", (&user, &admin, 100i128).into_val(&e), Some(1004));
        let args = |n: i128| (&user, &child, n).into_val(&e);
        call("deposit", args(-1), Some(8));
        call("deposit", args(1000), None);
        call("deposit", args(500), None);
        call("queue_withdrawal", args(1501), Some(10));
        call("queue_withdrawal", args(900), None);
        call("queue_withdrawal", args(100), None);
        call("dequeue_withdrawal", args(150), None);
        call("user_balance", (&child, &user).into_val(&e), None);
        call("withdraw", args(1), Some(1001));
        e.ledger().set_timestamp(1_468_800);
        call("withdraw", args(350), None);
        call("withdraw", args(500), None);
        call("user_balance", (&child, &user).into_val(&e), None);
        soroban_sdk::token::TokenClient::new(&e, &token).approve(&user, &id, &100, &100);
        call("donate", args(100), None);
        call("draw", (&child, 751i128, &user).into_val(&e), Some(1003));
        call("draw", (&child, 100i128, &user).into_val(&e), None);
        log
    }
    #[test]
    #[ignore = "requires python3 conformance/blend.py"]
    fn pool_setup() {
        let rust = std::fs::read("target/reference/blend_pool.wasm").unwrap();
        let soro = soro::compile(include_str!("../examples/blend/pool.soro")).unwrap();
        check_pair(&rust, &soro);
        compare(pool(&rust), pool(&soro));
    }
    #[test]
    #[ignore = "requires python3 conformance/blend.py"]
    fn backstop_lifecycle() {
        let rust = std::fs::read("target/reference/blend_backstop.wasm").unwrap();
        let soro = soro::compile(include_str!("../examples/blend/backstop.soro")).unwrap();
        check_pair(&rust, &soro);
        compare(backstop(&rust), backstop(&soro));
        compare(rewards(&rust), rewards(&soro));
    }
}

fn trace(e: &Env, id: &Address, name: &str, args: soroban_sdk::Vec<Val>) -> Trace {
    let initial = e.to_snapshot();
    let before = initial.auth.0.len();
    let address: xdr::ScAddress = id.into();
    let implementation = initial
        .ledger
        .ledger_entries
        .iter()
        .find_map(|(_, (v, _))| {
            if let LedgerEntryData::ContractData(d) = &v.data
                && d.contract == address
                && let ScVal::ContractInstance(i) = &d.val
                && let xdr::ContractExecutable::Wasm(hash) = &i.executable
            {
                Some(hash)
            } else {
                None
            }
        })
        .unwrap();
    let result = match e.try_invoke_contract::<Val, Error>(id, &Symbol::new(e, name), args) {
        Ok(Ok(v)) => Ok(ScVal::try_from_val(e, &v).unwrap()),
        Err(Ok(err)) => Err(err.try_into().unwrap()),
        _ => panic!("invalid outcome"),
    };
    let snapshot = e.to_snapshot();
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
        ledger,
        auth: snapshot.auth.0.into_iter().skip(before).collect(),
        events,
    }
}

#[test]
#[ignore = "requires pinned reference contracts"]
fn trace_examples() {
    for case in ["errors", "events", "ttl", "swap"] {
        let reference = if case == "swap" { "atomic_swap" } else { case };
        let modules = [
            soro::compile(&std::fs::read_to_string(format!("examples/{case}.soro")).unwrap())
                .unwrap(),
            std::fs::read(format!("target/reference/{reference}.wasm")).unwrap(),
        ];
        let [s, r] = modules.map(|m| {
            if case == "swap" {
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
        soro::compile(include_str!("../examples/reference_token.soro")).unwrap(),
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
        soro::compile(include_str!("../examples/tallies.soro")).unwrap(),
        std::fs::read("target/reference/auth.wasm").unwrap(),
    ];
    parallel(100_000, |seed| {
        let pair = modules.each_ref().map(|m| {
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
            let [s, r] = pair
                .each_ref()
                .map(|(e, id, users)| trace(e, id, "increment", (&users[index], n).into_val(e)));
            assert_eq!(s, r, "seed {seed} step {step}");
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
