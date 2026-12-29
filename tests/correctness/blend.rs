use super::*;
use soroban_sdk::{String as Text, contracttype};
use std::collections::BTreeMap;

fn compile_blend(name: &str) -> Vec<u8> {
    let dir = std::path::Path::new("examples/blend");
    let source = std::fs::read_to_string(dir.join(format!("{name}.soro"))).unwrap();
    soro::Source::new(&source, dir).compile().unwrap()
}

// Matching UDT names in signatures are not sufficient: clients must also
// be able to resolve their definitions, including nested payload types.
fn check_callable_types(
    functions: &BTreeMap<String, xdr::ScSpecFunctionV0>,
    declarations: &BTreeMap<String, xdr::ScSpecEntry>,
) -> Result<(), String> {
    use xdr::{ScSpecEntry as Entry, ScSpecTypeDef as Ty, ScSpecUdtUnionCaseV0 as Case};
    let mut pending = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for f in functions.values() {
        pending.extend(f.inputs.iter().map(|p| &p.type_));
        pending.extend(f.outputs.iter());
    }
    while let Some(ty) = pending.pop() {
        match ty {
            Ty::Option(t) => pending.push(&t.value_type),
            Ty::Vec(t) => pending.push(&t.element_type),
            Ty::Tuple(t) => pending.extend(t.value_types.iter()),
            Ty::Map(t) => {
                pending.push(&t.key_type);
                pending.push(&t.value_type);
            }
            // The callable comparison checks successful outputs. Contract
            // errors have a separate wire representation and strict gate.
            Ty::Result(t) => pending.push(&t.ok_type),
            Ty::Udt(t) if seen.insert(&t.name) => {
                let name = t.name.to_string();
                match declarations.get(&name) {
                    Some(Entry::UdtStructV0(s)) => {
                        pending.extend(s.fields.iter().map(|f| &f.type_))
                    }
                    Some(Entry::UdtUnionV0(u)) => {
                        for case in &u.cases {
                            if let Case::TupleV0(c) = case {
                                pending.extend(c.type_.iter());
                            }
                        }
                    }
                    Some(Entry::UdtEnumV0(_)) => {}
                    _ => return Err(format!("missing callable type `{name}`")),
                }
            }
            _ => {}
        }
    }
    Ok(())
}

#[test]
fn callable_types_require_transitive_definitions() {
    let wasm = soro::compile(
        "contract C {
            struct Item { amount: i128 }
            union Page { Empty, Entries([Item]) }
            pub fn echo(page: Page) -> Page { return page }
        }",
    )
    .unwrap();
    let (functions, mut declarations) = api(&wasm);
    declarations.remove("Item").unwrap();
    assert_eq!(
        check_callable_types(&functions, &declarations),
        Err("missing callable type `Item`".into())
    );
}

// Compare every callable signature, including argument names used by
// Stellar CLI. Ignore documentation and Rust-only internal structs.
pub(super) fn api(
    wasm: &[u8],
) -> (
    BTreeMap<String, xdr::ScSpecFunctionV0>,
    BTreeMap<String, xdr::ScSpecEntry>,
) {
    use xdr::{Limited, Limits, ReadXdr, ScSpecEntry};
    let mut functions = BTreeMap::new();
    let mut declarations = BTreeMap::new();
    for section in wasmparser::Parser::new(0).parse_all(wasm) {
        let wasmparser::Payload::CustomSection(s) = section.unwrap() else {
            continue;
        };
        if s.name() != "contractspecv0" {
            continue;
        }
        let mut bytes = s.data();
        while !bytes.is_empty() {
            let mut entry =
                ScSpecEntry::read_xdr(&mut Limited::new(&mut bytes, Limits::none())).unwrap();
            let name = match &mut entry {
                ScSpecEntry::FunctionV0(f) => {
                    f.doc = Default::default();
                    for input in f.inputs.iter_mut() {
                        input.doc = Default::default();
                    }
                    assert!(functions.insert(f.name.to_string(), f.clone()).is_none());
                    continue;
                }
                ScSpecEntry::UdtStructV0(s) => {
                    s.doc = Default::default();
                    for field in s.fields.iter_mut() {
                        field.doc = Default::default();
                    }
                    s.name.to_string()
                }
                ScSpecEntry::UdtEnumV0(s) => {
                    s.doc = Default::default();
                    for case in s.cases.iter_mut() {
                        case.doc = Default::default();
                    }
                    s.name.to_string()
                }
                ScSpecEntry::UdtUnionV0(s) => {
                    use xdr::ScSpecUdtUnionCaseV0::*;
                    s.doc = Default::default();
                    for case in s.cases.iter_mut() {
                        match case {
                            VoidV0(c) => c.doc = Default::default(),
                            TupleV0(c) => c.doc = Default::default(),
                        }
                    }
                    s.name.to_string()
                }
                ScSpecEntry::EventV0(s) => {
                    s.doc = Default::default();
                    for param in s.params.iter_mut() {
                        param.doc = Default::default();
                    }
                    format!("event {}", s.name)
                }
                // Soro groups contract errors separately from SDK Result types.
                ScSpecEntry::UdtErrorEnumV0(_) => continue,
            };
            assert!(declarations.insert(name, entry).is_none());
        }
    }
    assert!(!functions.is_empty());
    check_callable_types(&functions, &declarations).unwrap();
    (functions, declarations)
}
fn reference(name: &str, release: bool) -> Vec<u8> {
    use sha2::{Digest, Sha256};
    let (prefix, pins) = if release {
        (
            "blend_release",
            include_str!("../../conformance/blend-release.txt"),
        )
    } else {
        ("blend", include_str!("../../conformance/blend-markers.txt"))
    };
    let wasm = std::fs::read(format!("target/reference/{prefix}_{name}.wasm")).unwrap();
    let case = format!("blend/{name}\t");
    let mut rows = pins.lines().filter(|line| line.starts_with(&case));
    let digest = rows.next().unwrap().rsplit('\t').next().unwrap();
    assert!(rows.next().is_none());
    assert_eq!(
        format!("{:x}", Sha256::digest(&wasm)),
        digest,
        "{prefix}_{name}"
    );
    wasm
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
        assert_eq!(rs.get(&name), Some(&s), "{name}");
    }
}

struct Builds {
    release: Option<Vec<u8>>,
    rust: Option<Vec<u8>>,
    soro: Option<Vec<u8>>,
    failures: Vec<String>,
}

impl Builds {
    fn new(name: &str) -> Self {
        // A missing or unpinned artifact leaves its history empty. Replay
        // still records both other hosts and rejects the missing calls.
        use std::panic::catch_unwind;
        let release = catch_unwind(|| reference(name, true)).ok();
        let rust = catch_unwind(|| reference(name, false)).ok();
        let soro = catch_unwind(|| compile_blend(name)).ok();
        if let (Some(soro), Some(rust)) = (&soro, &rust) {
            benchmark::artifact(name, soro, rust);
        }
        Self {
            release,
            rust,
            soro,
            failures: vec![],
        }
    }

    fn finish(self) {
        if let (Some(release), Some(soro)) = (&self.release, &self.soro) {
            check_pair(release, soro);
        }
        if let (Some(soro), Some(rust)) = (&self.soro, &self.rust) {
            assert!(soro.len() <= rust.len());
        }
        if let (Some(release), Some(rust)) = (&self.release, &self.rust) {
            assert_eq!(api(release).0, api(rust).0, "SDK migration");
        }
        assert!(self.failures.is_empty(), "{}", self.failures.join("\n"));
    }

    fn replay(&mut self, case: &str, run: impl Fn(&[u8], &mut Vec<Step>)) {
        let [soro, rust, _] = integration::replay(
            &format!("blend/{case}"),
            "reference",
            &mut self.failures,
            |role, log| {
                let wasm = match role {
                    "soro" => &self.soro,
                    "reference" => &self.rust,
                    "upstream" => &self.release,
                    _ => unreachable!(),
                };
                if let Some(wasm) = wasm {
                    run(wasm, log);
                }
            },
        );
        if std::env::var_os("SORO_BENCHMARK_EVIDENCE").is_some() {
            record_benchmark(case, &rust, &soro);
        }
    }
}

#[contracttype]
#[derive(Clone)]
struct PoolInitMeta {
    pool_hash: BytesN<32>,
    backstop: Address,
    blnd_id: Address,
}

fn factory(wasm: &[u8], pool: &[u8], log: &mut Vec<Step>) {
    let e = env();
    e.host().enable_debug().unwrap();
    let meta = PoolInitMeta {
        pool_hash: e.deployer().upload_contract_wasm(pool),
        backstop: Address::generate(&e),
        blnd_id: Address::generate(&e),
    };
    let id = Step::register(&e, log, wasm, (meta,));
    let admin = Address::generate(&e);
    let oracle = Address::generate(&e);
    let deploy = |rate: u32, positions: u32, min: i128, salt: u8| {
        Step::invoke(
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
    log.push(Step::invoke(&e, &id, "is_pool", (&oracle,).into_val(&e)));
    e.set_auths(&[]);
    log.push(deploy(0, 2, 0, 0));
    e.mock_all_auths();
    for (r, n, m) in [(10_000_000, 2, 0), (0, 1, 0), (0, 61, 0), (0, 2, -1)] {
        log.push(deploy(r, n, m, 0));
    }
    for (r, n, m, s) in [(0, 2, 0, 0), (9_999_999, 60, i128::MAX, 1)] {
        log.push(deploy(r, n, m, s));
        let child =
            Address::try_from_val(&e, log.last().unwrap().trace.result.as_ref().unwrap()).unwrap();
        log.push(Step::invoke(&e, &id, "is_pool", (&child,).into_val(&e)));
        log.push(deploy(r, n, m, s));
    }
}
#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn factory_parity() {
    // Keep the original constructor input (including the pool hash) on all sides.
    let pool = reference("pool", true);
    let mut builds = Builds::new("factory");
    builds.replay("factory", |wasm, log| factory(wasm, &pool, log));
    builds.finish();
}
fn record_benchmark(case: &str, rust: &[Step], soro: &[Step]) {
    use sha2::{Digest, Sha256};
    use xdr::{Limits, WriteXdr};
    let digest = |val: &ScVal| format!("{:x}", Sha256::digest(val.to_xdr(Limits::none()).unwrap()));
    for (i, (r, s)) in rust.iter().zip(soro).enumerate() {
        let outcome = match &s.trace.result {
            Ok(val) => format!("ok:{}", digest(val)),
            Err(err) => format!("error:{err:?}"),
        };
        benchmark::record(
            "call",
            serde_json::json!({
                "scenario":case, "ordinal":i, "method":s.input.method, "input":digest(&s.input.args),
                "outcome":outcome, "soro":s.costs, "sdk":r.costs,
            }),
        );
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
fn pool(wasm: &[u8], test_caps: bool, log: &mut Vec<Step>) {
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
    let id = Step::register(
        &e,
        log,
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
    let mut call = |name, args| log.push(Step::invoke(&e, &id, name, args));
    let empty = || soroban_sdk::vec![&e];
    call("get_config", empty());
    call("get_admin", empty());
    call("accept_admin", empty());
    call("propose_admin", (&next,).into_val(&e));
    call("accept_admin", empty());
    call("get_admin", empty());
    call("update_pool", (0u32, 1u32, 0i128).into_val(&e));
    call("update_pool", (100u32, 60u32, 1i128).into_val(&e));
    call("get_config", empty());
    call("get_positions", (&admin,).into_val(&e));
    call("get_reserve_list", empty());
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
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    m.decimals = 7;
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    call("cancel_set_reserve", (&asset,).into_val(&e));
    for _ in 0..2 {
        call("queue_set_reserve", (&asset, &m).into_val(&e));
        call("set_reserve", (&asset,).into_val(&e));
        call("get_reserve", (&asset,).into_val(&e));
        call("get_reserve_list", empty());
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
    call("submit", requests(&[(0, 1)]));
    call("update_status", empty());
    call("set_status", (0u32,).into_val(&e));
    call("update_status", empty());
    call("submit", requests(&[(0, -1)]));
    call("submit", requests(&[(0, 0)]));
    call("submit", requests(&[(0, 1_000_000_001)]));
    call("submit", requests(&[(0, 500_000_000), (2, 300_000_000)]));
    call("submit", requests(&[(4, 790_000_000)]));
    call("submit", requests(&[(4, 250_000_000)]));
    call("submit", requests(&[(4, 100_000_000)]));
    call("get_positions", (&admin,).into_val(&e));
    if test_caps {
        // Both rates are still 1:1. A second burn against the emptied position
        // must roll back the first. Then burn just below, exactly and just above.
        for (burn, mint, balance) in [(1, 0, 500_000_000), (5, 4, 100_000_000)] {
            call("submit", requests(&[(burn, balance + 1), (burn, 1)]));
            call("submit", requests(&[(burn, balance - 1)]));
            call("submit", requests(&[(burn, 1)]));
            call("submit", requests(&[(mint, balance)]));
            call("submit", requests(&[(burn, balance + 1)]));
        }
        return;
    }
    call("submit", requests(&[(3, 300_000_000)]));
    e.ledger().set_timestamp(86400);
    call("get_reserve", (&asset,).into_val(&e));
    call("submit", requests(&[(5, 110_000_000)]));
    call(
        "submit",
        requests(&[(1, 1_000_000_000), (3, 1_000_000_000)]),
    );
    call("get_positions", (&admin,).into_val(&e));
    soroban_sdk::token::TokenClient::new(&e, &asset).approve(&admin, &id, &10_000_000, &100);
    call(
        "submit_with_allowance",
        requests(&[(0, 10_000_000), (1, 1_000_000)]),
    );
    call("gulp", (&asset,).into_val(&e));
    call("bad_debt", (&admin,).into_val(&e));
    call("del_auction", (0u32, &admin).into_val(&e));
    call("submit", requests(&[(9, 0)]));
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
    call("flash_loan", (&admin, loan, repay).into_val(&e));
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
    call("get_reserve_emissions", (1u32,).into_val(&e));
    call("get_user_emissions", (&admin, 1u32).into_val(&e));
    call("claim", claim(2));
    call("claim", claim(1));
    call("set_emissions_config", config(0));
    call("set_emissions_config", config(u64::MAX));
    call("gulp_emissions", empty());
    call("get_reserve_emissions", (1u32,).into_val(&e));
    e.ledger().set_timestamp(86_500);
    call("submit", requests(&[(0, 10_000_000)]));
    call("get_user_emissions", (&admin, 1u32).into_val(&e));
    call("gulp_emissions", empty());
    StellarAssetClient::new(&e, &blnd).mint(&bstop, &2_000_000_000_000);
    soroban_sdk::token::TokenClient::new(&e, &blnd).approve(&bstop, &id, &2_000_000_000_000, &100);
    e.ledger().set_timestamp(800_000);
    call("claim", claim(1));
    call("claim", claim(1));
    call("get_user_emissions", (&admin, 1u32).into_val(&e));
    let lot = soroban_sdk::vec![&e, asset.clone()];
    let bid = soroban_sdk::vec![&e, bstop.clone()];
    let interest = || (2u32, &bstop, &bid, &lot, 100u32).into_val(&e);
    call(
        "new_auction",
        (0u32, &admin, &lot, &lot, 50u32).into_val(&e),
    );
    call(
        "new_auction",
        (1u32, &bstop, &lot, &bid, 100u32).into_val(&e),
    );
    StellarAssetClient::new(&e, &asset).mint(&id, &3_000_000_000);
    call("gulp", (&asset,).into_val(&e));
    call("new_auction", interest());
    call("new_auction", interest());
    let key = || (2u32, &bstop).into_val(&e);
    call("get_auction", key());
    call("del_auction", key());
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
    call("submit", fill(101));
    call("submit", fill(50));
    call("get_auction", key());
    e.ledger().set_sequence_number(block + 300);
    call("submit", fill(100));
    call("get_reserve", (&asset,).into_val(&e));
    // Lower the collateral factor after the timelock. A late fill takes
    // the collateral for zero bid, leaving the debt with the backstop.
    call("submit", requests(&[(2, 100_000_000), (4, 60_000_000)]));
    m.c_factor = 1_000_000;
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    call("set_reserve", (&asset,).into_val(&e));
    e.ledger().set_timestamp(1_404_800);
    call("set_reserve", (&asset,).into_val(&e));
    call(
        "new_auction",
        (0u32, &admin, &lot, &lot, 100u32).into_val(&e),
    );
    call("submit", requests(&[]));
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
    call("submit", take(6, &admin));
    call("get_positions", (&bstop,).into_val(&e));
    call(
        "new_auction",
        (1u32, &bstop, &lot, &bid, 100u32).into_val(&e),
    );
    e.ledger().set_sequence_number(block + 1102);
    call("submit", take(7, &bstop));
    // Revisit a pending reserve after touching a second one. A failed final
    // request must not persist either balance or acquire reserve writes.
    let other = e
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    StellarAssetClient::new(&e, &other).mint(&admin, &100_000_000);
    call("queue_set_reserve", (&other, &m).into_val(&e));
    e.ledger().set_timestamp(2_009_600);
    call("set_reserve", (&other,).into_val(&e));
    let batch = |last| {
        let mut list = soroban_sdk::Vec::new(&e);
        for (address, amount) in [(&other, 10_000_000), (&asset, 1_000_000), (&other, last)] {
            list.push_back(Request {
                address: address.clone(),
                request_type: 0,
                amount,
            });
        }
        (&admin, &admin, &admin, list).into_val(&e)
    };
    call("submit", batch(1_000_000_000));
    call("submit", batch(20_000_000));
    call("get_reserve", (&asset,).into_val(&e));
    call("get_reserve", (&other,).into_val(&e));
    call("get_positions", (&admin,).into_val(&e));
    // Fill between two supplies. The over-cap final request must roll
    // back the auction, token transfer and pending reserve updates.
    StellarAssetClient::new(&e, &asset).mint(&id, &3_000_000_000);
    call("gulp", (&asset,).into_val(&e));
    call("new_auction", interest());
    e.ledger().set_sequence_number(block + 1303);
    let mixed = |buyer: &Address, kind, seller: &Address, last| {
        let mut list = soroban_sdk::Vec::new(&e);
        for (request_type, address, amount) in [
            (0, &asset, 1_000_000),
            (kind, seller, 100),
            (0, &asset, last),
        ] {
            list.push_back(Request {
                request_type,
                address: address.clone(),
                amount,
            });
        }
        (buyer, buyer, buyer, list).into_val(&e)
    };
    call("submit", mixed(&admin, 8, &bstop, 1_000_000_000));
    call("get_auction", key());
    call("submit", mixed(&admin, 8, &bstop, 1_000_000));
    call("get_reserve", (&asset,).into_val(&e));
    // Repeat with liquidation and a transfer of residual debt.
    m.c_factor = 8_000_000;
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    e.ledger().set_timestamp(2_614_400);
    call("set_reserve", (&asset,).into_val(&e));
    call("submit", requests(&[(2, 200_000_000), (4, 120_000_000)]));
    m.c_factor = 1_000_000;
    call("queue_set_reserve", (&asset, &m).into_val(&e));
    e.ledger().set_timestamp(3_219_200);
    call("set_reserve", (&asset,).into_val(&e));
    call(
        "new_auction",
        (0u32, &admin, &lot, &lot, 100u32).into_val(&e),
    );
    StellarAssetClient::new(&e, &asset).mint(&next, &10_000_000);
    e.ledger().set_sequence_number(block + 1704);
    call("submit", mixed(&next, 6, &admin, 1_000_000_000));
    call("get_auction", (0u32, &admin).into_val(&e));
    call("submit", mixed(&next, 6, &admin, 1_000_000));
    call("get_reserve", (&asset,).into_val(&e));
    call("get_positions", (&bstop,).into_val(&e));
}

fn rewards(wasm: &[u8], log: &mut Vec<Step>) {
    let e = env();
    e.mock_all_auths();
    e.host().enable_debug().unwrap();
    let [user, pool, usdc] = std::array::from_fn(|_| Address::generate(&e));
    let token = e.register(Market, ());
    let blnd = e.register_stellar_asset_contract_v2(user.clone()).address();
    let id = Step::register(
        &e,
        log,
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
    let mut call = |name, args| log.push(Step::invoke(&e, &id, name, args));
    let empty = || soroban_sdk::vec![&e];
    let add = || (&pool, None::<Address>).into_val(&e);
    let claim = || (&user, soroban_sdk::vec![&e, pool.clone()], 1i128).into_val(&e);
    e.ledger().set_timestamp(90_000);
    call("add_reward", add());
    call("claim", claim());
    call(
        "deposit",
        (&user, &pool, 2_000_000_000_000i128).into_val(&e),
    );
    call("pool_data", (&pool,).into_val(&e));
    call("add_reward", add());
    call("add_reward", add());
    call("remove_reward", (&pool,).into_val(&e));
    call("reward_zone", empty());
    call("distribute", empty());
    call("distribute", empty());
    e.ledger().set_timestamp(190_000);
    call("distribute", empty());
    call("drop", empty());
    call("gulp_emissions", (&pool,).into_val(&e));
    call("gulp_emissions", (&pool,).into_val(&e));
    e.ledger().set_timestamp(200_000);
    call("distribute", empty());
    call(
        "queue_withdrawal",
        (&user, &pool, 500_000_000_000i128).into_val(&e),
    );
    e.ledger().set_timestamp(300_000);
    call("distribute", empty());
    call("gulp_emissions", (&pool,).into_val(&e));
    call("claim", claim());
    call("claim", claim());
    call("user_balance", (&pool, &user).into_val(&e));
}
fn backstop(wasm: &[u8], log: &mut Vec<Step>) {
    let e = env();
    e.mock_all_auths();
    e.host().enable_debug().unwrap();
    let [admin, oracle, blnd, usdc, user, emitter] = std::array::from_fn(|_| Address::generate(&e));
    let token = e
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    StellarAssetClient::new(&e, &token).mint(&user, &10000);
    let pool_wasm = reference("pool", true);
    let factory_wasm = reference("factory", true);
    let deployer = e
        .deployer()
        .with_address(admin.clone(), BytesN::from_array(&e, &[1; 32]));
    let id = deployer.deployed_address();
    let factory = e.register(
        factory_wasm.as_slice(),
        (PoolInitMeta {
            pool_hash: e.deployer().upload_contract_wasm(pool_wasm.as_slice()),
            backstop: id.clone(),
            blnd_id: blnd.clone(),
        },),
    );
    let list = soroban_sdk::vec![&e, (user.clone(), 55i128)];
    let hash = e.deployer().upload_contract_wasm(wasm);
    let before = e.to_snapshot();
    assert_eq!(
        id,
        deployer.deploy_contract(
            soroban_sdk::ContractExecutable::Wasm(hash),
            (&token, &emitter, &blnd, &usdc, &factory, list)
        )
    );
    log.push(Step::deployed(&e, wasm, &id, before));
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
    let mut call = |name, args| log.push(Step::invoke(&e, &id, name, args));
    call("backstop_token", soroban_sdk::vec![&e]);
    call("reward_zone", soroban_sdk::vec![&e]);
    call("user_balance", (&child, &user).into_val(&e));
    call("deposit", (&user, &admin, 100i128).into_val(&e));
    let args = |n: i128| (&user, &child, n).into_val(&e);
    call("deposit", args(-1));
    call("deposit", args(1000));
    call("deposit", args(500));
    call("queue_withdrawal", args(1501));
    call("queue_withdrawal", args(900));
    call("queue_withdrawal", args(100));
    call("dequeue_withdrawal", args(150));
    call("user_balance", (&child, &user).into_val(&e));
    call("withdraw", args(1));
    e.ledger().set_timestamp(1_468_800);
    call("withdraw", args(350));
    call("withdraw", args(500));
    call("user_balance", (&child, &user).into_val(&e));
    soroban_sdk::token::TokenClient::new(&e, &token).approve(&user, &id, &100, &100);
    call("donate", args(100));
    call("draw", (&child, 751i128, &user).into_val(&e));
    call("draw", (&child, 100i128, &user).into_val(&e));
}
#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn pool_setup() {
    let mut builds = Builds::new("pool");
    builds.replay("pool", |wasm, log| pool(wasm, false, log));
    builds.replay("pool_caps", |wasm, log| pool(wasm, true, log));
    builds.finish();
}
#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn backstop_lifecycle() {
    let mut builds = Builds::new("backstop");
    builds.replay("backstop", backstop);
    builds.replay("rewards", rewards);
    builds.finish();
}
