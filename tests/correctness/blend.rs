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
    release: Vec<u8>,
    rust: Vec<u8>,
    soro: Vec<u8>,
}

impl Builds {
    fn new(name: &str) -> Self {
        let release = reference(name, true);
        let rust = reference(name, false);
        let soro = compile_blend(name);
        benchmark::artifact(name, &soro, &rust);
        Self {
            release,
            rust,
            soro,
        }
    }

    fn check_interfaces(&self) {
        check_pair(&self.release, &self.soro);
        assert!(self.soro.len() <= self.rust.len());
        assert_eq!(api(&self.release).0, api(&self.rust).0, "SDK migration");
    }

    fn replay(&self, case: &str, expected: usize, run: impl Fn(Build) -> Vec<Step>) {
        use sha2::{Digest, Sha256};
        let release = run(Build {
            wasm: &self.release,
            release: Some(xdr::Hash(Sha256::digest(&self.release).into())),
        });
        let rust = run(Build {
            wasm: &self.rust,
            release: None,
        });
        let soro = run(Build {
            wasm: &self.soro,
            release: None,
        });
        compare(case, expected, release, rust, soro);
    }
}

struct Build<'a> {
    wasm: &'a [u8],
    release: Option<xdr::Hash>,
}

#[contracttype]
#[derive(Clone)]
struct PoolInitMeta {
    pool_hash: BytesN<32>,
    backstop: Address,
    blnd_id: Address,
}

struct Step {
    method: &'static str,
    args: ScVal,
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
    costs
}

fn deployed(e: &Env, wasm: &[u8], id: &Address, before: usize) -> Step {
    use sha2::{Digest, Sha256};
    let hash = xdr::Hash(Sha256::digest(wasm).into());
    let mut trace = capture(e, &hash, before, Ok(ScVal::Address(id.into())));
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
    assert_eq!(create.executable, xdr::ContractExecutable::Wasm(hash));
    create.executable = xdr::ContractExecutable::Wasm([0; 32].into());
    let args = ScVal::Vec(Some(create.constructor_args.clone().into()));
    Step {
        method: "__constructor",
        args,
        trace,
        costs,
    }
}

impl Build<'_> {
    fn invoke_step(
        &self,
        e: &Env,
        id: &Address,
        method: &'static str,
        args: soroban_sdk::Vec<Val>,
    ) -> Step {
        let before = e.to_ledger_snapshot();
        let input = ScVal::try_from_val(e, &args.to_val()).unwrap();
        // The release is a third behavioral control, outside the two-implementation
        // benchmark journal. Capture the same ledger, auth and event observations.
        let trace = if let Some(hash) = &self.release {
            let auth = e.to_snapshot().auth.0.len();
            let result =
                match e.try_invoke_contract::<Val, Error>(id, &Symbol::new(e, method), args) {
                    Ok(Ok(v)) => Ok(ScVal::try_from_val(e, &v).unwrap()),
                    Err(Ok(err)) => Err(err.try_into().unwrap()),
                    _ => panic!("invalid release outcome"),
                };
            capture(e, hash, auth, result)
        } else {
            trace(e, id, method, args)
        };
        let costs = measured_costs(e);
        if trace.result.is_err() {
            assert_eq!(
                before.ledger_entries,
                e.to_ledger_snapshot().ledger_entries,
                "{method} rollback"
            );
        }
        Step {
            method,
            args: input,
            trace,
            costs,
        }
    }
}

fn factory(build: Build, pool: &[u8]) -> Vec<Step> {
    let wasm = build.wasm;
    let e = env();
    e.host().enable_debug().unwrap();
    let meta = PoolInitMeta {
        pool_hash: e.deployer().upload_contract_wasm(pool),
        backstop: Address::generate(&e),
        blnd_id: Address::generate(&e),
    };
    let before = e.to_snapshot().auth.0.len();
    let id = e.register(wasm, (meta,));
    let mut log = vec![deployed(&e, wasm, &id, before)];
    let admin = Address::generate(&e);
    let oracle = Address::generate(&e);
    let deploy = |rate: u32, positions: u32, min: i128, salt: u8| {
        build.invoke_step(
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
    let unknown = build.invoke_step(&e, &id, "is_pool", (&oracle,).into_val(&e));
    assert_eq!(unknown.trace.result, Ok(ScVal::Bool(false)));
    log.push(unknown);
    e.set_auths(&[]);
    let denied = deploy(0, 2, 0, 0);
    assert!(denied.trace.result.is_err());
    log.push(denied);
    e.mock_all_auths();
    for (r, n, m) in [(10_000_000, 2, 0), (0, 1, 0), (0, 61, 0), (0, 2, -1)] {
        let t = deploy(r, n, m, 0);
        assert_eq!(t.trace.result, Err(xdr::ScError::Contract(1300)));
        log.push(t);
    }
    for (r, n, m, s) in [(0, 2, 0, 0), (9_999_999, 60, i128::MAX, 1)] {
        let t = deploy(r, n, m, s);
        let child = Address::try_from_val(&e, t.trace.result.as_ref().unwrap()).unwrap();
        log.push(t);
        let found = build.invoke_step(&e, &id, "is_pool", (&child,).into_val(&e));
        assert_eq!(found.trace.result, Ok(ScVal::Bool(true)));
        log.push(found);
        let duplicate = deploy(r, n, m, s);
        assert!(duplicate.trace.result.is_err());
        log.push(duplicate);
    }
    log
}
#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn factory_parity() {
    // Keep the original constructor input (including the pool hash) on all sides.
    let pool = reference("pool", true);
    let builds = Builds::new("factory");
    builds.replay("factory", 13, |build| factory(build, &pool));
    builds.check_interfaces();
}
fn compare(case: &str, expected: usize, release: Vec<Step>, rust: Vec<Step>, soro: Vec<Step>) {
    assert_eq!([release.len(), rust.len(), soro.len()], [expected; 3]);
    let mut overruns = vec![];
    for (i, (r, s)) in rust.iter().zip(&soro).enumerate() {
        let label = format!("{case} #{i} {}", r.method);
        let original = &release[i];
        assert_eq!(
            (original.method, &original.args),
            (r.method, &r.args),
            "{label} SDK migration"
        );
        assert_eq!(original.trace, r.trace, "{label} SDK migration");
        assert_eq!((r.method, &r.args), (s.method, &s.args), "{label}");
        assert_eq!(r.trace, s.trace, "{label}");
        if std::env::var_os("SORO_BENCHMARK_EVIDENCE").is_some() {
            use sha2::{Digest, Sha256};
            use xdr::{Limits, WriteXdr};
            let digest =
                |val: &ScVal| format!("{:x}", Sha256::digest(val.to_xdr(Limits::none()).unwrap()));
            let outcome = match &s.trace.result {
                Ok(val) => format!("ok:{}", digest(val)),
                Err(err) => format!("error:{err:?}"),
            };
            benchmark::record(
                "call",
                serde_json::json!({
                    "scenario":case, "ordinal":i, "method":s.method, "input":digest(&s.args),
                    "outcome":outcome, "soro":s.costs, "sdk":r.costs,
                }),
            );
        }
        for costs in [s.costs, r.costs, original.costs] {
            assert!(costs[0] > 0 && costs[1] > 0 && costs[12] > 0, "{label}");
        }
        for (role, costs) in [("SDK 30", r.costs), ("release", original.costs)] {
            for (j, (a, b)) in s.costs.into_iter().zip(costs).enumerate() {
                assert!(a >= 0 && b >= 0);
                if a > b {
                    overruns.push(format!("{label} cost[{j}]: {a} > {b} ({role})"));
                }
            }
        }
    }
    assert!(overruns.is_empty(), "{}", overruns.join("\n"));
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
fn pool(build: Build, test_caps: bool) -> Vec<Step> {
    let wasm = build.wasm;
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
    let before = e.to_snapshot().auth.0.len();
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
    let mut log = vec![deployed(&e, wasm, &id, before)];
    let mut call = |name, args, err: Option<u32>| {
        let t = build.invoke_step(&e, &id, name, args);
        assert_eq!(
            t.trace.result.as_ref().err(),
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
    if test_caps {
        // Both rates are still 1:1. A second burn against the emptied position
        // must roll back the first. Then burn just below, exactly and just above.
        for (burn, mint, balance, error) in [(1, 0, 500_000_000, 1217), (5, 4, 100_000_000, 1219)] {
            call(
                "submit",
                requests(&[(burn, balance + 1), (burn, 1)]),
                Some(error),
            );
            call("submit", requests(&[(burn, balance - 1)]), None);
            call("submit", requests(&[(burn, 1)]), None);
            call("submit", requests(&[(mint, balance)]), None);
            call("submit", requests(&[(burn, balance + 1)]), None);
        }
        return log;
    }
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
    soroban_sdk::token::TokenClient::new(&e, &blnd).approve(&bstop, &id, &2_000_000_000_000, &100);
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
    // Revisit a pending reserve after touching a second one. A failed final
    // request must not persist either balance or acquire reserve writes.
    let other = e
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    StellarAssetClient::new(&e, &other).mint(&admin, &100_000_000);
    call("queue_set_reserve", (&other, &m).into_val(&e), None);
    e.ledger().set_timestamp(2_009_600);
    call("set_reserve", (&other,).into_val(&e), None);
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
    call("submit", batch(1_000_000_000), Some(1220));
    call("submit", batch(20_000_000), None);
    call("get_reserve", (&asset,).into_val(&e), None);
    call("get_reserve", (&other,).into_val(&e), None);
    call("get_positions", (&admin,).into_val(&e), None);
    // Fill between two supplies. The over-cap final request must roll
    // back the auction, token transfer and pending reserve updates.
    StellarAssetClient::new(&e, &asset).mint(&id, &3_000_000_000);
    call("gulp", (&asset,).into_val(&e), None);
    call("new_auction", interest(), None);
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
    call(
        "submit",
        mixed(&admin, 8, &bstop, 1_000_000_000),
        Some(1220),
    );
    call("get_auction", key(), None);
    call("submit", mixed(&admin, 8, &bstop, 1_000_000), None);
    call("get_reserve", (&asset,).into_val(&e), None);
    // Repeat with liquidation and a transfer of residual debt.
    m.c_factor = 8_000_000;
    call("queue_set_reserve", (&asset, &m).into_val(&e), None);
    e.ledger().set_timestamp(2_614_400);
    call("set_reserve", (&asset,).into_val(&e), None);
    call(
        "submit",
        requests(&[(2, 200_000_000), (4, 120_000_000)]),
        None,
    );
    m.c_factor = 1_000_000;
    call("queue_set_reserve", (&asset, &m).into_val(&e), None);
    e.ledger().set_timestamp(3_219_200);
    call("set_reserve", (&asset,).into_val(&e), None);
    call(
        "new_auction",
        (0u32, &admin, &lot, &lot, 100u32).into_val(&e),
        None,
    );
    StellarAssetClient::new(&e, &asset).mint(&next, &10_000_000);
    e.ledger().set_sequence_number(block + 1704);
    call("submit", mixed(&next, 6, &admin, 1_000_000_000), Some(1220));
    call("get_auction", (0u32, &admin).into_val(&e), None);
    call("submit", mixed(&next, 6, &admin, 1_000_000), None);
    call("get_reserve", (&asset,).into_val(&e), None);
    call("get_positions", (&bstop,).into_val(&e), None);
    log
}

fn rewards(build: Build) -> Vec<Step> {
    let wasm = build.wasm;
    let e = env();
    e.mock_all_auths();
    e.host().enable_debug().unwrap();
    let [user, pool, usdc] = std::array::from_fn(|_| Address::generate(&e));
    let token = e.register(Market, ());
    let blnd = e.register_stellar_asset_contract_v2(user.clone()).address();
    let before = e.to_snapshot().auth.0.len();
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
    let mut log = vec![deployed(&e, wasm, &id, before)];
    let mut call = |name, args, err: Option<u32>| {
        let t = build.invoke_step(&e, &id, name, args);
        assert_eq!(
            t.trace.result.as_ref().err(),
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
fn backstop(build: Build) -> Vec<Step> {
    let wasm = build.wasm;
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
    let before = e.to_snapshot().auth.0.len();
    assert_eq!(
        id,
        deployer.deploy_contract(
            soroban_sdk::ContractExecutable::Wasm(hash),
            (&token, &emitter, &blnd, &usdc, &factory, list)
        )
    );
    let mut log = vec![deployed(&e, wasm, &id, before)];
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
    let mut call = |name, args, err: Option<u32>| {
        let t = build.invoke_step(&e, &id, name, args);
        assert_eq!(
            t.trace.result.as_ref().err(),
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
    let builds = Builds::new("pool");
    builds.replay("pool", 107, |build| pool(build, false));
    builds.replay("pool_caps", 46, |build| pool(build, true));
    builds.check_interfaces();
}
#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn backstop_lifecycle() {
    let builds = Builds::new("backstop");
    builds.replay("backstop", 20, backstop);
    builds.replay("rewards", 22, rewards);
    builds.check_interfaces();
}
