use super::*;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

type Modules = BTreeMap<&'static str, Vec<u8>>;

#[derive(serde::Serialize)]
struct TradeChildren<'a> {
    version: u8,
    profile: &'a str,
    rust: bool,
    pair: String,
    count: usize,
}

fn soroswap(code: &Modules, log: &mut Vec<Step>) -> (xdr::Hash, usize) {
    let e = env();
    e.mock_all_auths();
    let admin = Address::generate(&e);
    let user = Address::generate(&e);
    let [a, b, c] = ["AAA", "BBB", "CCC"].map(|symbol| {
        let id = Step::register(&e, log, &code["token"], ());
        let name = soroban_sdk::String::from_str(&e, symbol);
        log.push(Step::invoke(
            &e,
            &id,
            "initialize",
            (&admin, 7u32, &name, &name).into_val(&e),
        ));
        log.push(Step::invoke(
            &e,
            &id,
            "mint",
            (&user, 100_000_000i128).into_val(&e),
        ));
        id
    });
    let factory = Step::register(&e, log, &code["factory"], ());
    let pair = e.deployer().upload_contract_wasm(code["pair"].as_slice());
    let expected = xdr::Hash(pair.to_array());
    let uploaded = log.len();
    log.push(Step::invoke(
        &e,
        &factory,
        "initialize",
        (&admin, pair).into_val(&e),
    ));
    let router = Step::register(&e, log, &code["router"], ());
    let trade = log.len();
    let mut run = |id, name, args| log.push(Step::invoke(&e, id, name, args));
    run(&router, "initialize", (&factory,).into_val(&e));
    for (x, y) in [(&a, &b), (&c, &b)] {
        run(
            &router,
            "add_liquidity",
            (
                x,
                y,
                1_000_000i128,
                2_000_000i128,
                0i128,
                0i128,
                &user,
                100u64,
            )
                .into_val(&e),
        );
    }
    run(&factory, "set_fees_enabled", (true,).into_val(&e));
    for tokens in [[&a, &b, &c], [&c, &b, &a]] {
        let path = soroban_sdk::Vec::from_array(&e, tokens.map(Clone::clone));
        for (method, amount, limit) in [
            ("swap_exact_tokens_for_tokens", 10_000i128, 100_000i128),
            ("swap_exact_tokens_for_tokens", 10_000, 1),
            ("swap_tokens_for_exact_tokens", 5_000, 1),
            ("swap_tokens_for_exact_tokens", 5_000, 20_000),
        ] {
            run(
                &router,
                method,
                (amount, limit, &path, &user, 100u64).into_val(&e),
            );
            for token in [&a, &b, &c] {
                run(token, "balance", (&user,).into_val(&e));
            }
        }
    }
    for (x, y) in [(&a, &b), (&b, &c)] {
        run(
            &router,
            "remove_liquidity",
            (x, y, 100_000i128, 0i128, 0i128, &user, 100u64).into_val(&e),
        );
        run(&router, "get_reserves", (&factory, x, y).into_val(&e));
    }
    // Resolve the factory's two children after recording the trade, so these
    // reads cannot affect any measured invocation or its expiry.
    let pairs = [(&a, &b), (&b, &c)].map(|(x, y)| {
        log.push(Step::invoke(&e, &factory, "get_pair", (x, y).into_val(&e)));
        let id =
            Address::try_from_val(&e, log.last().unwrap().trace.result.as_ref().unwrap()).unwrap();
        xdr::ScAddress::from(&id)
    });
    assert_ne!(pairs[0], pairs[1]);
    for (step, call) in log.iter().enumerate().skip(uploaded) {
        for (index, id) in pairs.iter().enumerate() {
            // The first two add_liquidity calls each install one pair.
            assert_eq!(
                trade_pair(&call.trace, id, &expected).unwrap(),
                step > trade + index
            );
        }
    }
    (expected, pairs.len())
}

// Check physical hashes and both expiry records before normalize_trade
// replaces known dependency hashes with their corresponding Soro identities.
fn trade_pair(
    trace: &Trace,
    id: &xdr::ScAddress,
    expected: &xdr::Hash,
) -> Result<bool, &'static str> {
    let mut found = false;
    let mut uploaded = false;
    for (key, entry, ttl) in &trace.ledger {
        match (key, &entry.data) {
            (xdr::LedgerKey::ContractCode(k), LedgerEntryData::ContractCode(c))
                if &k.hash == expected =>
            {
                if &c.hash != expected || ttl.is_none() {
                    return Err("incorrect pair code or missing code expiry");
                }
                uploaded = true;
            }
            (xdr::LedgerKey::ContractData(k), LedgerEntryData::ContractData(d))
                if &k.contract == id && k.key == ScVal::LedgerKeyContractInstance =>
            {
                let ScVal::ContractInstance(i) = &d.val else {
                    return Err("invalid pair instance");
                };
                if &d.contract != id
                    || i.executable != xdr::ContractExecutable::Wasm(expected.clone())
                    || ttl.is_none()
                {
                    return Err("incorrect pair executable or missing instance expiry");
                }
                found = true;
            }
            _ => {}
        }
    }
    if !uploaded {
        return Err("missing pair code");
    }
    Ok(found)
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn soroswap_round_trip() {
    let mut children = vec![];
    let mut failures = vec![];
    for profile in ["reference", "first", "second"] {
        compare_trades(
            "soroswap",
            profile,
            |role, code, log| {
                let (pair, count) = soroswap(code, log);
                if role == "soro" || role == profile {
                    children.push(TradeChildren {
                        version: 1,
                        profile,
                        rust: role == profile,
                        pair: pair.to_string(),
                        count,
                    });
                }
            },
            &mut failures,
        );
    }
    if let Some(path) = std::env::var_os("SORO_TRADE_EVIDENCE") {
        use std::io::Write;
        let mut file = std::fs::File::create_new(path).unwrap();
        for row in children {
            serde_json::to_writer(&mut file, &row).unwrap();
            writeln!(file).unwrap();
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

type CodeHashes = BTreeMap<[u8; 32], [u8; 32]>;

fn deployment_hash(key: &ScVal, value: &mut ScVal, hashes: &CodeHashes) {
    if let ScVal::Vec(Some(parts)) = key
        && let [ScVal::Symbol(field)] = parts.as_slice()
        && matches!(
            field.to_string().as_str(),
            "PairWasmHash" | "TokenHash" | "ConstantPoolHash" | "StableSwapPoolHash"
        )
        && let ScVal::Bytes(bytes) = value
        && let Some(hash) = hashes.get(bytes.as_slice())
    {
        *bytes = hash.to_vec().try_into().unwrap();
    }
}

// The root was normalized by capture(). For dependencies, discard only the
// known implementation bytes and their derived cost inputs, never the TTL.
fn normalize_trade(ledger: &mut LedgerState, hashes: &CodeHashes) {
    for (key, entry, _) in ledger.iter_mut() {
        match (&mut *key, &mut entry.data) {
            (xdr::LedgerKey::ContractCode(k), LedgerEntryData::ContractCode(code)) => {
                assert_eq!(k.hash, code.hash);
                if let Some(hash) = hashes.get(&code.hash.0) {
                    assert_eq!(Sha256::digest(code.code.as_slice())[..], code.hash.0);
                    k.hash = (*hash).into();
                    code.hash = k.hash.clone();
                    code.code = Default::default();
                    code.ext = xdr::ContractCodeEntryExt::V0;
                }
            }
            (_, LedgerEntryData::ContractData(d)) => {
                if let ScVal::ContractInstance(instance) = &mut d.val {
                    if let xdr::ContractExecutable::Wasm(h) = &mut instance.executable
                        && let Some(hash) = hashes.get(&h.0)
                    {
                        h.0 = *hash;
                    }
                    if let Some(storage) = &mut instance.storage {
                        for field in storage.0.iter_mut() {
                            deployment_hash(&field.key, &mut field.val, hashes);
                        }
                    }
                } else {
                    deployment_hash(&d.key, &mut d.val, hashes);
                }
            }
            _ => {}
        }
    }
    ledger.sort_by(|a, b| a.0.cmp(&b.0));
}

// Replace only the implementation argument in a setup call. Its root
// authorization must name the same contract, method and exact arguments.
fn normalize_setup(step: &mut Step, hashes: &CodeHashes) {
    let input = &mut step.input;
    if !matches!(
        input.method,
        "initialize" | "set_pool_hash" | "set_stableswap_pool_hash" | "set_token_hash"
    ) {
        return;
    }
    let ScVal::Vec(Some(args)) = &mut input.args else {
        unreachable!()
    };
    let [ScVal::Address(_), ScVal::Bytes(hash)] = args.as_slice() else {
        return;
    };
    let replacement = hashes
        .get(hash.as_slice())
        .expect("unrecognized setup hash");
    let mut normalized = args.clone();
    *normalized.0.iter_mut().last().unwrap() =
        ScVal::Bytes(replacement.to_vec().try_into().unwrap());
    for (_, root) in step.trace.auth.iter_mut().flatten() {
        if let xdr::SorobanAuthorizedFunction::ContractFn(call) = &mut root.function
            && call.contract_address == input.target
            && call.function_name.to_string() == input.method
            && call.args == args.0
        {
            call.args = normalized.0.clone();
        }
    }
    step.physical_args = Some(ScVal::Vec(Some(std::mem::replace(args, normalized))));
}

#[test]
fn trade_comparison_preserves_dependency_expiry_and_unrelated_bytes() {
    let fixture = |byte, ttl| {
        let hash = xdr::Hash(Sha256::digest([byte]).into());
        let hashes = CodeHashes::from([(hash.0, [2; 32])]);
        let key = xdr::LedgerKey::ContractCode(xdr::LedgerKeyContractCode { hash: hash.clone() });
        let entry = xdr::LedgerEntry {
            data: LedgerEntryData::ContractCode(xdr::ContractCodeEntry {
                hash,
                code: vec![byte].try_into().unwrap(),
                ..Default::default()
            }),
            ..Default::default()
        };
        let mut ledger = vec![(key, entry, Some(ttl))];
        normalize_trade(&mut ledger, &hashes);
        ledger
    };
    assert_eq!(fixture(1, 100), fixture(2, 100));
    assert_ne!(fixture(1, 100), fixture(2, 101));

    let bytes = ScVal::Bytes(vec![1; 32].try_into().unwrap());
    let mut value = bytes.clone();
    deployment_hash(
        &ScVal::U32(0),
        &mut value,
        &CodeHashes::from([([1; 32], [2; 32])]),
    );
    assert_eq!(value, bytes);
}

fn record_trade(log: &mut Vec<Step>, hashes: &CodeHashes, run: impl FnOnce(&mut Vec<Step>)) {
    // Compare the completed prefix even if a later operation failed to
    // produce a child address. The replay still needs the original failure.
    let result = catch_unwind(AssertUnwindSafe(|| run(log)));
    for step in log {
        normalize_setup(step, hashes);
        normalize_trade(&mut step.before, hashes);
        normalize_trade(&mut step.trace.ledger, hashes);
        // Diagnostic calls include the physical child hashes. Preserve all
        // contract and system events, including order and failed-call flags.
        step.trace
            .events
            .retain(|(event, _)| event.type_ != xdr::ContractEventType::Diagnostic);
    }
    if let Err(error) = result {
        resume_unwind(error);
    }
}

#[test]
fn stopped_trade_preserves_the_normalized_prefix() {
    let root = soro::compile("contract Router { pub fn ping() {} }").unwrap();
    let child = soro::compile("contract Token { pub fn balance() -> u32 { return 1 } }").unwrap();
    let hashes = CodeHashes::from([(Sha256::digest(&child).into(), [7; 32])]);
    let run = |stop: bool| {
        let mut log = vec![];
        let result = catch_unwind(AssertUnwindSafe(|| {
            record_trade(&mut log, &hashes, |log| {
                let e = env();
                e.register(child.as_slice(), ());
                let id = Step::register(&e, log, &root, ());
                log.push(Step::invoke(&e, &id, "ping", soroban_sdk::vec![&e]));
                assert!(!stop, "missing pool address");
            });
        }));
        assert_eq!(result.is_err(), stop);
        assert_eq!(log.len(), 2);
        log
    };
    for (complete, stopped) in run(false).into_iter().zip(run(true)) {
        assert_eq!(complete.before, stopped.before);
        assert_eq!(complete.trace, stopped.trace);
    }
}

const SOROSWAP_TRADE: &[&str] = &["token", "pair", "factory", "router"];
const AQUARIUS_TRADE: &[&str] = &[
    "plane",
    "calculator",
    "locker_feed",
    "router",
    "pool",
    "stableswap",
    "token",
];

fn trade_modules(suite: &str) -> &'static [&'static str] {
    match suite {
        "soroswap" => SOROSWAP_TRADE,
        "aquarius" => AQUARIUS_TRADE,
        _ => panic!("unknown trade suite: {suite}"),
    }
}

#[test]
fn trade_module_inventory_matches_the_executed_calls() {
    let inventory = include_str!("../../conformance/amm-tests.txt");
    for suite in ["soroswap", "aquarius"] {
        let needed = trade_modules(suite);
        let unique = needed
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(unique.len(), needed.len());
        for name in needed {
            assert!(
                inventory
                    .lines()
                    .any(|row| row.split('\t').next().unwrap() == format!("{suite}_{name}")),
                "{suite} inventory missing {name}"
            );
        }
    }
}

fn compare_trades(
    suite: &str,
    profile: &str,
    mut run: impl FnMut(&str, &Modules, &mut Vec<Step>),
    failures: &mut Vec<String>,
) {
    let mut canonical = BTreeMap::new();
    let needed = trade_modules(suite);
    integration::replay(suite, profile, failures, |role, log| {
        let mut modules = Modules::new();
        let mut hashes = CodeHashes::new();
        for row in include_str!("../../conformance/amm-tests.txt").lines() {
            let mut fields = row.split('\t');
            let case = fields.next().unwrap();
            let (project, name) = case.split_once('_').unwrap();
            if project != suite || !needed.contains(&name) {
                continue;
            }
            let wasm = if role == "soro" {
                example(fields.next().unwrap())
            } else {
                inventory_wasm(case, role)
            };
            let hash = Sha256::digest(&wasm).into();
            assert!(
                hashes
                    .insert(hash, *canonical.entry(name).or_insert(hash))
                    .is_none()
            );
            assert!(modules.insert(name, wasm).is_none());
        }
        assert_eq!(modules.len(), needed.len(), "{suite} trade modules");
        record_trade(log, &hashes, |log| run(role, &modules, log));
    });
}

fn aquarius(code: &Modules, log: &mut Vec<Step>) {
    let e = env();
    // Recording the two-pool strict-receive authorization tree can exhaust
    // the SDK's shadow budget. Keep the stock transaction limits in force.
    e.host()
        .set_shadow_budget_limits(800_000_000, 128 * 1024 * 1024)
        .unwrap();
    e.mock_all_auths();
    let admin = Address::generate(&e);
    let user = Address::generate(&e);
    let mut assets = std::array::from_fn::<_, 3, _>(|_| {
        let id = e
            .register_stellar_asset_contract_v2(admin.clone())
            .address();
        StellarAssetClient::new(&e, &id).mint(&user, &100_000_000);
        id
    });
    assets.sort();
    let [a, b, c] = assets;
    let plane = Step::register(&e, log, &code["plane"], ());
    let calculator = Step::register(&e, log, &code["calculator"], ());
    log.push(Step::invoke(
        &e,
        &calculator,
        "init_admin",
        (&admin,).into_val(&e),
    ));
    log.push(Step::invoke(
        &e,
        &calculator,
        "set_pools_plane",
        (&admin, &plane).into_val(&e),
    ));
    let feed = Step::register(&e, log, &code["locker_feed"], (&admin, &admin, &admin));
    let router = Step::register(&e, log, &code["router"], ());
    let mut run = |name, args| {
        let step = Step::invoke(&e, &router, name, args);
        let value = step.trace.result.clone().ok();
        log.push(step);
        value
    };
    run("init_admin", (&admin,).into_val(&e));
    for (method, case) in [
        ("set_pool_hash", "pool"),
        ("set_stableswap_pool_hash", "stableswap"),
        ("set_token_hash", "token"),
    ] {
        let hash = e.deployer().upload_contract_wasm(code[case].as_slice());
        run(method, (&admin, hash).into_val(&e));
    }
    run("set_pools_plane", (&admin, &plane).into_val(&e));
    run(
        "set_liquidity_calculator",
        (&admin, &calculator).into_val(&e),
    );
    StellarAssetClient::new(&e, &a).mint(&router, &100_000);
    run("set_reward_token", (&admin, &a).into_val(&e));
    run("set_reward_boost_config", (&admin, &b, &feed).into_val(&e));
    run(
        "configure_init_pool_payment",
        (&admin, &a, 10u128, 20u128, &admin).into_val(&e),
    );
    let mut chain = soroban_sdk::Vec::new(&e);
    for (method, x, y) in [
        ("init_standard_pool", &a, &b),
        ("init_stableswap_pool", &b, &c),
    ] {
        let tokens = soroban_sdk::vec![&e, x.clone(), y.clone()];
        let result = run(method, (&user, &tokens, 30u32).into_val(&e)).expect("pool address");
        let (index, _): (BytesN<32>, Address) =
            TryFromVal::try_from_val(&e, &Val::try_from_val(&e, &result).unwrap()).unwrap();
        let amounts = soroban_sdk::vec![&e, 1_000_000u128, 1_000_000u128];
        run(
            "deposit",
            (&user, &tokens, &index, amounts, 0u128).into_val(&e),
        );
        run("get_info", (&tokens, &index).into_val(&e));
        run(
            "estimate_swap",
            (&tokens, x, y, &index, 1000u128).into_val(&e),
        );
        chain.push_back((tokens, index, y.clone()));
    }
    let (pair, index, _) = chain.get(0).unwrap();
    let votes = soroban_sdk::vec![&e, (pair.clone(), 10_000_000u32)];
    for start in [100u64, 400] {
        e.ledger().set_timestamp(start);
        run(
            "config_global_rewards",
            (&admin, 100u128, start + 60, &votes).into_val(&e),
        );
        run("fill_liquidity", (&pair,).into_val(&e));
        run("get_tokens_for_reward", ().into_val(&e));
        run("config_pool_rewards", (&pair, &index).into_val(&e));
        run(
            "distribute_outstanding_reward",
            (&admin, &router, &pair, &index).into_val(&e),
        );
        e.ledger().set_timestamp(start + 30);
        run("get_rewards_info", (&user, &pair, &index).into_val(&e));
        run("claim", (&user, &pair, &index).into_val(&e));
        run("get_total_outstanding_reward", (&pair, &index).into_val(&e));
    }
    run(
        "swap_chained",
        (&user, &chain, &a, 10_000u128, 1u128).into_val(&e),
    );
    run(
        "swap_chained_strict_receive",
        (&user, &chain, &a, 5000u128, 20_000u128).into_val(&e),
    );
    for (tokens, index, _) in chain {
        let mins = soroban_sdk::vec![&e, 0u128, 0u128];
        run(
            "withdraw",
            (&user, &tokens, &index, 100_000u128, mins).into_val(&e),
        );
        run("get_reserves", (&tokens, &index).into_val(&e));
        run("get_total_shares", (&tokens, &index).into_val(&e));
    }
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn aquarius_round_trip() {
    let mut failures = vec![];
    compare_trades(
        "aquarius",
        "reference",
        |_, code, log| aquarius(code, log),
        &mut failures,
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn example(file: &str) -> Vec<u8> {
    let path = std::path::Path::new("examples").join(file);
    let src = std::fs::read_to_string(&path).unwrap();
    soro::Source::new(&src, path.parent().unwrap())
        .compile()
        .unwrap()
}

fn inventory_wasm(case: &str, inventory: &str) -> Vec<u8> {
    std::fs::read(format!("target/reference/matched/{case}/{inventory}.wasm")).unwrap()
}

#[test]
#[ignore = "requires conformance/amm.py soroswap"]
fn soroswap_interfaces() {
    check_interfaces("conformance/amm-tests.txt", "soroswap_", 5);
}

#[test]
#[ignore = "requires conformance/amm.py aquarius"]
fn aquarius_interfaces() {
    check_interfaces("conformance/amm-tests.txt", "aquarius_", 10);
}

pub(super) fn check_interfaces(path: &str, prefix: &str, count: usize) {
    let mut differences = vec![];
    let inventory = std::fs::read_to_string(path).unwrap();
    let cases = inventory.lines().filter(|line| line.starts_with(prefix));
    assert_eq!(cases.clone().count(), count);
    for line in cases {
        let mut fields = line.split('\t');
        let case = fields.next().unwrap();
        let wasm = example(fields.next().unwrap());
        let reference = inventory_wasm(case, "upstream");
        let (mut actual, declarations) = blend::api(&wasm);
        let (expected, sdk) = blend::api(&reference);
        for (name, declaration) in declarations {
            if let Some(other) = sdk.get(&name) {
                assert_eq!(&declaration, other, "{case}.{name}");
            }
        }
        for (name, f) in expected {
            let Some(g) = actual.remove(&name) else {
                differences.push(format!("{case}.{name}: missing"));
                continue;
            };
            if f.inputs != g.inputs {
                differences.push(format!("{case}.{name}: {:?} vs {:?}", f.inputs, g.inputs));
            }
            if case.starts_with("soroswap_") {
                // Soroswap publishes both arms of SDK Result, including void success.
                assert_eq!(f.outputs, g.outputs, "{case}.{name}");
                continue;
            }
            // SDK Result errors cross the host boundary as contract failures.
            let mut outputs = f.outputs.to_vec();
            if let [xdr::ScSpecTypeDef::Result(r)] = outputs.as_slice() {
                outputs = vec![*r.ok_type.clone()];
            }
            if outputs == [xdr::ScSpecTypeDef::Void]
                || matches!(outputs.as_slice(), [xdr::ScSpecTypeDef::Tuple(t)] if t.value_types.is_empty())
            {
                outputs.clear();
            }
            if outputs != g.outputs.to_vec() {
                differences.push(format!("{case}.{name}: {outputs:?} vs {:?}", g.outputs));
            }
        }
        for name in actual.keys() {
            differences.push(format!("{case}.{name}: unexpected"));
        }
    }
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}

// The audit fork repeats the same test_permissions.rs scenarios across
// contracts. Exercise the actual entry points, including constructor variants.
fn permissions(case: &str, wasm: &[u8], log: &mut Vec<Step>) {
    let e = env();
    e.mock_all_auths();
    e.ledger().set_timestamp(1);
    let [admin, emergency, other, next] = std::array::from_fn(|_| Address::generate(&e));
    let hash = e
        .deployer()
        .upload_contract_wasm(example("token/token.soro").as_slice());
    let pool = matches!(case, "aquarius_pool" | "aquarius_stableswap");
    let id = match case {
        "aquarius_locker_feed" => Step::register(&e, log, wasm, (&admin, &other, &emergency)),
        "aquarius_provider_factory" => {
            Step::register(&e, log, wasm, (&admin, &emergency, &other, &hash))
        }
        _ => Step::register(&e, log, wasm, ()),
    };
    macro_rules! call {
        ($name:literal, $args:expr) => {
            log.push(Step::invoke(&e, &id, $name, $args.into_val(&e)))
        };
    }
    let owner = Symbol::new(&e, "Admin");
    let rescue = Symbol::new(&e, "EmergencyAdmin");
    if pool {
        let plane = e.register(example("aquarius/plane.soro").as_slice(), ());
        let token = e
            .deployer()
            .upload_contract_wasm(example("aquarius/token.soro").as_slice());
        let roles = (
            &emergency,
            &admin,
            &admin,
            &admin,
            soroban_sdk::Vec::<Address>::new(&e),
        );
        let coins = soroban_sdk::Vec::from_array(
            &e,
            std::array::from_fn::<_, 2, _>(|_| {
                e.register_stellar_asset_contract_v2(admin.clone())
                    .address()
            }),
        );
        call!("init_pools_plane", (&plane,));
        if case == "aquarius_pool" {
            call!("initialize", (&admin, roles, &admin, &token, coins, 30u32));
        } else {
            call!(
                "initialize",
                (&admin, roles, &admin, &token, coins, 100u128, 30u32)
            );
        }
    } else if !matches!(case, "aquarius_locker_feed" | "aquarius_provider_factory") {
        call!("init_admin", (&admin,));
        call!("get_future_address", (&rescue,));
        call!("commit_transfer_ownership", (&admin, &rescue, &emergency));
        call!("apply_transfer_ownership", (&admin, &rescue));
    }
    for role in [&owner, &rescue] {
        call!("apply_transfer_ownership", (&admin, role));
        call!("commit_transfer_ownership", (&other, role, &next));
        call!("commit_transfer_ownership", (&admin, role, &next));
        call!("get_future_address", (role,));
        call!("commit_transfer_ownership", (&admin, role, &other));
        call!("apply_transfer_ownership", (&admin, role));
        call!("revert_transfer_ownership", (&admin, role));
        call!("apply_transfer_ownership", (&admin, role));
        call!("get_future_address", (role,));
    }
    for user in [&other, &admin] {
        call!("set_emergency_mode", (user, true));
    }
    call!("set_emergency_mode", (&emergency, true));
    call!("get_emergency_mode", ());
    call!("set_emergency_mode", (&emergency, false));
    for user in [&other, &emergency] {
        if pool {
            call!("commit_upgrade", (user, &hash, &hash));
        } else {
            call!("commit_upgrade", (user, &hash));
        }
        call!("apply_upgrade", (user,));
    }
    if pool {
        call!("commit_upgrade", (&admin, &hash, &hash));
    } else {
        call!("commit_upgrade", (&admin, &hash));
    }
    call!("apply_upgrade", (&admin,));
    call!("revert_upgrade", (&admin,));
    call!("commit_transfer_ownership", (&admin, &owner, &next));
    e.ledger().set_timestamp(2);
    call!("commit_transfer_ownership", (&admin, &rescue, &other));
    e.ledger().set_timestamp(259201);
    call!("apply_transfer_ownership", (&admin, &owner));
    call!("apply_transfer_ownership", (&admin, &rescue));
    call!("apply_transfer_ownership", (&next, &rescue));
    e.ledger().set_timestamp(259202);
    call!("apply_transfer_ownership", (&next, &rescue));
    call!("set_emergency_mode", (&other, true));
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn aquarius_permissions() {
    let inventory = std::fs::read_to_string("conformance/amm-tests.txt").unwrap();
    let rows: std::collections::BTreeMap<_, _> = inventory
        .lines()
        .filter_map(|line| {
            let mut fields = line.split('\t');
            let case = fields.next()?;
            (case.starts_with("aquarius_")
                && !matches!(case, "aquarius_token" | "aquarius_provider"))
            .then(|| (case, fields.next().unwrap()))
        })
        .collect();
    assert_eq!(rows.len(), 8);
    let mut failures = vec![];
    for (case, file) in rows {
        integration::replay(case, "reference", &mut failures, |role, log| {
            let wasm = if role == "soro" {
                example(file)
            } else {
                inventory_wasm(case, role)
            };
            permissions(case, &wasm, log)
        });
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
