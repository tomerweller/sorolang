use super::*;

#[derive(serde::Serialize)]
struct TradeChildren<'a> {
    version: u8,
    profile: &'a str,
    rust: bool,
    pair: String,
    count: usize,
}

fn soroswap<'a>(
    rust: bool,
    inventory: &'a str,
    children: &mut Vec<TradeChildren<'a>>,
) -> Vec<Trace> {
    let e = env();
    e.mock_all_auths();
    let code = |name| {
        if rust {
            inventory_wasm(&format!("soroswap_{name}"), inventory)
        } else {
            example(&format!("soroswap/{name}.soro"))
        }
    };
    let admin = Address::generate(&e);
    let user = Address::generate(&e);
    let token = code("token");
    let [a, b, c] = ["AAA", "BBB", "CCC"].map(|symbol| {
        let id = e.register(token.as_slice(), ());
        let name = soroban_sdk::String::from_str(&e, symbol);
        e.invoke_contract::<()>(
            &id,
            &Symbol::new(&e, "initialize"),
            (&admin, 7u32, &name, &name).into_val(&e),
        );
        e.invoke_contract::<()>(
            &id,
            &Symbol::new(&e, "mint"),
            (&user, 100_000_000i128).into_val(&e),
        );
        id
    });
    let factory = e.register(code("factory").as_slice(), ());
    let pair = e.deployer().upload_contract_wasm(code("pair").as_slice());
    let expected = xdr::Hash(pair.to_array());
    e.invoke_contract::<()>(
        &factory,
        &Symbol::new(&e, "initialize"),
        (&admin, pair).into_val(&e),
    );
    let router = e.register(code("router").as_slice(), ());
    let mut log = vec![];
    let mut run = |id, name, args, success| {
        let step = trace(&e, id, name, args);
        assert_eq!(
            step.result.is_ok(),
            success,
            "{name} rust={rust}: {:?}",
            step.result
        );
        log.push(step);
    };
    run(&router, "initialize", (&factory,).into_val(&e), true);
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
            true,
        );
    }
    run(&factory, "set_fees_enabled", (true,).into_val(&e), true);
    for tokens in [[&a, &b, &c], [&c, &b, &a]] {
        let path = soroban_sdk::Vec::from_array(&e, tokens.map(Clone::clone));
        for (method, amount, limit, success) in [
            (
                "swap_exact_tokens_for_tokens",
                10_000i128,
                100_000i128,
                false,
            ),
            ("swap_exact_tokens_for_tokens", 10_000, 1, true),
            ("swap_tokens_for_exact_tokens", 5_000, 1, false),
            ("swap_tokens_for_exact_tokens", 5_000, 20_000, true),
        ] {
            run(
                &router,
                method,
                (amount, limit, &path, &user, 100u64).into_val(&e),
                success,
            );
            for token in [&a, &b, &c] {
                run(token, "balance", (&user,).into_val(&e), true);
            }
        }
    }
    for (x, y) in [(&a, &b), (&b, &c)] {
        run(
            &router,
            "remove_liquidity",
            (x, y, 100_000i128, 0i128, 0i128, &user, 100u64).into_val(&e),
            true,
        );
        run(&router, "get_reserves", (&factory, x, y).into_val(&e), true);
    }
    // Resolve the factory's two children after recording the trade, so these
    // reads cannot affect any measured invocation or its expiry.
    let pairs = [(&a, &b), (&b, &c)].map(|(x, y)| {
        let id: Address =
            e.invoke_contract(&factory, &Symbol::new(&e, "get_pair"), (x, y).into_val(&e));
        xdr::ScAddress::from(&id)
    });
    assert_ne!(pairs[0], pairs[1]);
    for (step, trace) in log.iter().enumerate() {
        for (index, id) in pairs.iter().enumerate() {
            // The first two add_liquidity calls each install one pair.
            assert_eq!(trade_pair(trace, id, &expected).unwrap(), step > index);
        }
    }
    children.push(TradeChildren {
        version: 1,
        profile: inventory,
        rust,
        pair: expected.to_string(),
        count: pairs.len(),
    });
    log
}

// Check physical hashes and both expiry records before normalize_trade
// replaces known dependency hashes with their corresponding SDK identities.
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
    for (inventory, original) in [
        ("reference", "upstream"),
        ("first", "upstream-first"),
        ("second", "upstream-second"),
    ] {
        compare_trades(
            "soroswap",
            original,
            [false, true].map(|rust| soroswap(rust, original, &mut vec![])),
        );
        compare_trades(
            "soroswap",
            inventory,
            [false, true].map(|rust| soroswap(rust, inventory, &mut children)),
        );
    }
    if let Some(path) = std::env::var_os("SORO_TRADE_EVIDENCE") {
        use std::io::Write;
        let mut file = std::fs::File::create(path).unwrap();
        for row in children {
            serde_json::to_writer(&mut file, &row).unwrap();
            writeln!(file).unwrap();
        }
    }
}

type CodeHashes = std::collections::BTreeMap<[u8; 32], [u8; 32]>;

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

// The root was normalized by trace(). For dependencies, discard only the
// known implementation bytes and their derived cost inputs, never the TTL.
fn normalize_trade(t: &mut Trace, hashes: &CodeHashes) {
    for (key, entry, _) in &mut t.ledger {
        match (&mut *key, &mut entry.data) {
            (xdr::LedgerKey::ContractCode(k), LedgerEntryData::ContractCode(code)) => {
                assert_eq!(k.hash, code.hash);
                if let Some(hash) = hashes.get(&code.hash.0) {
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
    t.ledger.sort_by(|a, b| a.0.cmp(&b.0));
}

#[test]
fn trade_comparison_preserves_dependency_expiry_and_unrelated_bytes() {
    let fixture = |byte, ttl| {
        let hash = xdr::Hash([byte; 32]);
        let key = xdr::LedgerKey::ContractCode(xdr::LedgerKeyContractCode { hash: hash.clone() });
        let entry = xdr::LedgerEntry {
            data: LedgerEntryData::ContractCode(xdr::ContractCodeEntry {
                hash,
                code: vec![byte].try_into().unwrap(),
                ..Default::default()
            }),
            ..Default::default()
        };
        let mut t = Trace {
            result: Ok(ScVal::Void),
            ledger: vec![(key, entry, Some(ttl))],
            auth: vec![],
            events: vec![],
        };
        normalize_trade(&mut t, &CodeHashes::from([([byte; 32], [2; 32])]));
        t.ledger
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

fn compare_trades(suite: &str, inventory: &str, [mut s, mut r]: [Vec<Trace>; 2]) {
    let e = env();
    let hash = |wasm: Vec<u8>| {
        e.crypto()
            .sha256(&soroban_sdk::Bytes::from_slice(&e, &wasm))
            .to_array()
    };
    let hashes: std::collections::BTreeMap<_, _> =
        std::fs::read_to_string("conformance/amm-tests.txt")
            .unwrap()
            .lines()
            .filter(|row| row.starts_with(suite))
            .map(|row| {
                let mut fields = row.split('\t');
                let case = fields.next().unwrap();
                (
                    hash(example(fields.next().unwrap())),
                    hash(inventory_wasm(case, inventory)),
                )
            })
            .collect();
    let sdk = hashes.values().map(|&h| (h, h)).collect();
    assert_eq!(s.len(), r.len());
    for (n, (a, b)) in s.iter_mut().zip(&mut r).enumerate() {
        normalize_trade(a, &hashes);
        normalize_trade(b, &sdk);
        assert_eq!(a.result, b.result, "result #{n}");
        assert_eq!(a.ledger, b.ledger, "{suite} storage #{n}");
        assert_eq!(a.auth, b.auth, "auth #{n}");
        let events = |t: &Trace| {
            t.events
                .iter()
                .filter(|(event, _)| event.type_ == xdr::ContractEventType::Contract)
                .cloned()
                .collect::<Vec<_>>()
        };
        assert_eq!(events(a), events(b), "events #{n}");
    }
}

fn aquarius(rust: bool, inventory: &str) -> Vec<Trace> {
    let e = env();
    // The audit fork's two-pool strict-receive transaction exceeds the
    // test host's default resource limits. Compare the full trace on both.
    e.host().set_invocation_resource_limits(None).unwrap();
    e.mock_all_auths();
    let code = |case, name| {
        if rust {
            inventory_wasm(&format!("aquarius_{case}"), inventory)
        } else {
            example(&format!("aquarius/{name}.soro"))
        }
    };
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
    let plane = e.register(code("plane", "plane").as_slice(), ());
    let calculator = e.register(
        code("calculator", "liquidity_pool_liquidity_calculator").as_slice(),
        (),
    );
    e.invoke_contract::<()>(
        &calculator,
        &Symbol::new(&e, "init_admin"),
        (&admin,).into_val(&e),
    );
    e.invoke_contract::<()>(
        &calculator,
        &Symbol::new(&e, "set_pools_plane"),
        (&admin, &plane).into_val(&e),
    );
    let feed = e.register(
        code("locker_feed", "locker_feed").as_slice(),
        (&admin, &admin, &admin),
    );
    let router = e.register(code("router", "liquidity_pool_router").as_slice(), ());
    let setup = |name, args| e.invoke_contract::<()>(&router, &Symbol::new(&e, name), args);
    setup("init_admin", (&admin,).into_val(&e));
    for (method, case, file) in [
        ("set_pool_hash", "pool", "liquidity_pool"),
        (
            "set_stableswap_pool_hash",
            "stableswap",
            "liquidity_pool_stableswap",
        ),
        ("set_token_hash", "token", "token"),
    ] {
        let hash = e
            .deployer()
            .upload_contract_wasm(code(case, file).as_slice());
        setup(method, (&admin, hash).into_val(&e));
    }
    setup("set_pools_plane", (&admin, &plane).into_val(&e));
    setup(
        "set_liquidity_calculator",
        (&admin, &calculator).into_val(&e),
    );
    StellarAssetClient::new(&e, &a).mint(&router, &100_000);
    setup("set_reward_token", (&admin, &a).into_val(&e));
    setup("set_reward_boost_config", (&admin, &b, &feed).into_val(&e));
    setup(
        "configure_init_pool_payment",
        (&admin, &a, 10u128, 20u128, &admin).into_val(&e),
    );
    let mut log = vec![];
    let mut run = |name, args| {
        let step = trace(&e, &router, name, args);
        let value = step
            .result
            .clone()
            .unwrap_or_else(|err| panic!("{name} rust={rust}: {err:?}"));
        log.push(step);
        value
    };
    let mut chain = soroban_sdk::Vec::new(&e);
    for (method, x, y) in [
        ("init_standard_pool", &a, &b),
        ("init_stableswap_pool", &b, &c),
    ] {
        let tokens = soroban_sdk::vec![&e, x.clone(), y.clone()];
        let result = run(method, (&user, &tokens, 30u32).into_val(&e));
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
    log
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn aquarius_round_trip() {
    for inventory in ["upstream", "reference"] {
        compare_trades(
            "aquarius",
            inventory,
            [false, true].map(|rust| aquarius(rust, inventory)),
        );
    }
}

fn example(file: &str) -> Vec<u8> {
    let path = std::path::Path::new("examples").join(file);
    let src = std::fs::read_to_string(&path).unwrap();
    soro::Source::new(&src, path.parent().unwrap())
        .compile()
        .unwrap()
}

fn reference(case: &str) -> Vec<u8> {
    inventory_wasm(case, "reference")
}

fn inventory_wasm(case: &str, inventory: &str) -> Vec<u8> {
    std::fs::read(format!("target/reference/matched/{case}/{inventory}.wasm")).unwrap()
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn interfaces() {
    check_interfaces("conformance/amm-tests.txt", 15);
}

pub(super) fn check_interfaces(path: &str, count: usize) {
    let mut differences = vec![];
    let inventory = std::fs::read_to_string(path).unwrap();
    assert_eq!(inventory.lines().count(), count);
    for line in inventory.lines() {
        let mut fields = line.split('\t');
        let case = fields.next().unwrap();
        let wasm = example(fields.next().unwrap());
        let reference = reference(case);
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
fn permissions(case: &str, wasm: &[u8]) -> Vec<Trace> {
    let e = env();
    e.mock_all_auths();
    e.ledger().set_timestamp(1);
    let [admin, emergency, other, next] = std::array::from_fn(|_| Address::generate(&e));
    let hash = e
        .deployer()
        .upload_contract_wasm(example("token/token.soro").as_slice());
    let pool = matches!(case, "aquarius_pool" | "aquarius_stableswap");
    let id = match case {
        "aquarius_locker_feed" => e.register(wasm, (&admin, &other, &emergency)),
        "aquarius_provider_factory" => e.register(wasm, (&admin, &emergency, &other, &hash)),
        _ => e.register(wasm, ()),
    };
    let mut log = vec![];
    let mut invoke = |name, args, error: Option<u32>| {
        let step = trace(&e, &id, name, args);
        assert_eq!(
            step.result.as_ref().err(),
            error.map(xdr::ScError::Contract).as_ref(),
            "{case}.{name}"
        );
        log.push(step);
    };
    macro_rules! call {
        ($name:literal, $args:expr $(, $err:literal)?) => {
            invoke($name, $args.into_val(&e), None$(.or(Some($err)))?)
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
        call!("get_future_address", (&rescue,), 101);
        call!("commit_transfer_ownership", (&admin, &rescue, &emergency));
        call!("apply_transfer_ownership", (&admin, &rescue));
    }
    for role in [&owner, &rescue] {
        call!("apply_transfer_ownership", (&admin, role), 2907);
        call!("commit_transfer_ownership", (&other, role, &next), 102);
        call!("commit_transfer_ownership", (&admin, role, &next));
        call!("get_future_address", (role,));
        call!("commit_transfer_ownership", (&admin, role, &other), 2906);
        call!("apply_transfer_ownership", (&admin, role), 2908);
        call!("revert_transfer_ownership", (&admin, role));
        call!("apply_transfer_ownership", (&admin, role), 2907);
        call!("get_future_address", (role,));
    }
    for user in [&other, &admin] {
        call!("set_emergency_mode", (user, true), 102);
    }
    call!("set_emergency_mode", (&emergency, true));
    call!("get_emergency_mode", ());
    call!("set_emergency_mode", (&emergency, false));
    for user in [&other, &emergency] {
        if pool {
            call!("commit_upgrade", (user, &hash, &hash), 102);
        } else {
            call!("commit_upgrade", (user, &hash), 102);
        }
        call!("apply_upgrade", (user,), 102);
    }
    if pool {
        call!("commit_upgrade", (&admin, &hash, &hash));
    } else {
        call!("commit_upgrade", (&admin, &hash));
    }
    call!("apply_upgrade", (&admin,), 2908);
    call!("revert_upgrade", (&admin,));
    call!("commit_transfer_ownership", (&admin, &owner, &next));
    e.ledger().set_timestamp(2);
    call!("commit_transfer_ownership", (&admin, &rescue, &other));
    e.ledger().set_timestamp(259201);
    call!("apply_transfer_ownership", (&admin, &owner));
    call!("apply_transfer_ownership", (&admin, &rescue), 102);
    call!("apply_transfer_ownership", (&next, &rescue), 2908);
    e.ledger().set_timestamp(259202);
    call!("apply_transfer_ownership", (&next, &rescue));
    call!("set_emergency_mode", (&other, true));
    log
}

#[test]
#[ignore = "requires conformance/amm.py"]
fn aquarius_permissions() {
    let inventory = std::fs::read_to_string("conformance/amm-tests.txt").unwrap();
    let rows: Vec<_> = inventory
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
    parallel(rows.len(), |i| {
        let (case, file) = rows[i];
        let s = permissions(case, &example(file));
        for inventory in ["upstream", "reference"] {
            let r = permissions(case, &inventory_wasm(case, inventory));
            assert_eq!(s.len(), r.len());
            for (n, (a, b)) in s.iter().zip(&r).enumerate() {
                assert_eq!(a.result, b.result, "{case} #{n}");
                assert_eq!(a.ledger, b.ledger, "{case} #{n}");
                assert_eq!(a.auth, b.auth, "{case} #{n}");
                assert_eq!(a.events, b.events, "{case} #{n}");
            }
        }
    });
}
