//! The adjacent factory tests install the same pair fixture on both hosts.
//! Check the returned address against physical entries, not just equal snapshots.
use super::*;

// Component minima over the three pinned SDK inventories with the original
// protocol-20 pair fixture (SHA-256 2416a0dd9033fdeef41356386ad07b69a26b7ac4d1583ec433a7291315adfd35).
// A larger fixture increases rent on BOTH hosts and can hide a regression.
const CREATE_PAIR_LIMIT: [i64; 16] = [
    1_555_041,
    1_620_878,
    0,
    9,
    4,
    0,
    1120,
    300,
    156_656_608_785,
    4,
    0,
    0,
    1_510_992_591,
    1_510_972_827,
    0,
    125_914_402,
];

fn pair_hash(root: &Path, protocol: u32) -> Hash {
    let source = std::fs::read_to_string(root.join("pair.soro")).unwrap();
    let (contract, _) = syntax::parse_suite(&source, root).unwrap();
    Hash(Sha256::digest(compile_contract(contract, protocol).unwrap().wasm).into())
}

fn child_key(call: &Call) -> Result<LedgerKey> {
    let ScVal::Address(address @ ScAddress::Contract(_)) = &call.outcome else {
        return Err("create_pair did not return a contract".into());
    };
    Ok(LedgerKey::ContractData(LedgerKeyContractData {
        contract: address.clone(),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    }))
}

fn child(call: &Call, pair: &Hash) -> Result<(u32, u32)> {
    let key = child_key(call)?;
    if call.before.contains_key(&key) {
        return Err("create_pair returned a pre-existing instance".into());
    }
    let Some((ScVal::ContractInstance(instance), Some(instance_ttl))) = call.storage.get(&key)
    else {
        return Err("missing pair instance or expiry".into());
    };
    if instance.executable != ContractExecutable::Wasm(pair.clone()) {
        return Err("unexpected pair executable".into());
    }
    let physical = Some(pair.clone());
    let Some(Some(before)) = call.before_code.get(&physical) else {
        return Err("missing uploaded pair".into());
    };
    let Some(Some(code_ttl)) = call.code.get(&physical) else {
        return Err("missing pair code or expiry".into());
    };
    // initialize() renews the new instance and uploaded code for 30 days.
    let expected = call.ledger + 518_400;
    if *instance_ttl != expected || *code_ttl != expected || *before != call.ledger + 4095 {
        return Err("incorrect pair instance or code expiry".into());
    }
    Ok((*instance_ttl, *code_ttl))
}

pub(super) fn check(
    root: &Path,
    protocol: u32,
    name: &str,
    a: &[Call],
    b: &[Call],
    rows: &mut [Row],
) {
    let mut created = 0;
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        if x.name != "create_pair" || !x.success {
            continue;
        }
        let pair = pair_hash(root, protocol);
        let expiry = child(x, &pair).unwrap();
        assert_eq!(child(y, &pair).unwrap(), expiry);
        if name.contains("create pair in reverse order") {
            let measured = costs(x.resources.as_ref().expect("unmetered create_pair"));
            for (i, (actual, limit)) in measured.into_iter().zip(CREATE_PAIR_LIMIT).enumerate() {
                assert!(
                    actual <= limit,
                    "create_pair metric {i}: {actual} exceeds frozen {limit}"
                );
            }
        }
        let row = rows
            .iter_mut()
            .find(|r| r.ordinal == i)
            .expect("missing create_pair");
        row.child = Some(evidence::FactoryChild {
            pair: pair.to_string(),
            prior: x.before_code[&Some(pair.clone())].unwrap(),
            instance: expiry.0,
            code: expiry.1,
        });
        created += 1;
    }
    if name.contains("create pair in reverse order") {
        assert_eq!(created, 1);
    }
}

#[test]
fn factory_rejects_wrong_pair_and_independent_expiry_changes() {
    let root = Path::new("examples/soroswap");
    let (src, _) = suite_source(&root.join("factory.soro")).unwrap();
    let (mut contract, _) = syntax::parse_suite(&src, root).unwrap();
    let tests = std::mem::take(&mut contract.tests);
    let checks = &tests
        .iter()
        .find(|t| t.name.contains("create pair in reverse order"))
        .unwrap()
        .checks;
    let p = compile_contract(contract, 20).unwrap();
    let mut call = measure(&p.wasm, root, 20, "soroswap_factory", &p.schema, checks)
        .unwrap()
        .into_iter()
        .find(|c| c.success && c.name == "create_pair")
        .unwrap();
    let pair = pair_hash(root, 20);
    let (instance, code) = child(&call, &pair).unwrap();
    let key = child_key(&call).unwrap();
    let original = call.storage[&key].clone();
    let ScVal::ContractInstance(i) = &mut call.storage.get_mut(&key).unwrap().0 else {
        panic!()
    };
    i.executable = ContractExecutable::Wasm(call.implementation.clone().unwrap());
    assert!(child(&call, &pair).is_err());
    call.storage.insert(key.clone(), original);
    call.storage.get_mut(&key).unwrap().1 = Some(instance - 1);
    assert!(child(&call, &pair).is_err());
    call.storage.get_mut(&key).unwrap().1 = Some(instance);
    call.code.insert(Some(pair.clone()), Some(code - 1));
    assert!(child(&call, &pair).is_err());
    call.code.insert(Some(pair.clone()), Some(code));
    call.before_code.insert(Some(pair.clone()), Some(code));
    assert!(child(&call, &pair).is_err());
}
