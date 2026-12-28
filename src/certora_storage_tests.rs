use soro_compiler::certora::presence_probe;
use soroban_env_host::{Env, EnvBase, Host, Symbol, TryFromVal, Val};

// Same fields, order and encodings as the standalone fork's record and
// vector controls. Look up freshly built keys so handle identity cannot pass.
#[test]
fn host_matches_structural_key_controls() {
    let h = Host::test_host_with_recording_footprint();
    let key = |s: &str| Val::from(Symbol::try_from_val(&h, &s).unwrap());
    let values = [0u32.into(), 1u32.into()];
    let bulk = h.map_new_from_slices(&["Z", "a"], &values).unwrap();
    let a = h
        .map_put(h.map_new().unwrap(), key("a"), values[1])
        .unwrap();
    let reversed = h.map_put(a, key("Z"), values[0]).unwrap();
    let changed = h.map_put(reversed, key("a"), values[0]).unwrap();
    let vector = h.vec_new_from_slice(&values).unwrap();
    let mut pushed = h.vec_new().unwrap();
    for v in values {
        pushed = h.vec_push_back(pushed, v).unwrap();
    }
    for (left, right, other) in [
        (Val::from(bulk), Val::from(reversed), Val::from(changed)),
        (
            Val::from(vector),
            Val::from(pushed),
            Val::from(h.vec_new().unwrap()),
        ),
    ] {
        assert_eq!(h.obj_cmp(left, right).unwrap(), 0);
        assert_ne!(h.obj_cmp(left, other).unwrap(), 0);
        let table = h.map_put(h.map_new().unwrap(), left, values[1]).unwrap();
        assert_eq!(
            h.map_get(table, right).unwrap().get_payload(),
            values[1].get_payload()
        );
        assert!(h.map_get(table, other).is_err());
    }
    assert_eq!(
        h.vec_first_index_of(pushed, values[1])
            .unwrap()
            .get_payload(),
        values[1].get_payload()
    );
}

#[test]
fn proof_presence_detects_only_writes_to_the_declared_key() {
    let host = Host::test_host_with_recording_footprint();
    let symbol = |s: &str| Val::from(Symbol::try_from_val(&host, &s).unwrap());
    let vector = |args: &[Val]| Val::from(host.vec_new_from_slice(args).unwrap());
    let detects = |wasm: &[u8], key| {
        let id = host.register_test_contract_wasm(wasm);
        let result = host
            .call(
                id,
                Symbol::try_from_small_str("probe").unwrap(),
                host.vec_new_from_slice(&[key]).unwrap(),
            )
            .unwrap();
        bool::try_from_val(&host, &result).unwrap()
    };
    let number = presence_probe("number", &[]);
    assert!(!detects(&number, symbol("4294967295")));
    assert!(!detects(&number, (u32::MAX - 1).into()));
    assert!(detects(&number, u32::MAX.into()));
    let tagged = presence_probe("tagged", &["4294967295", "7"]);
    assert!(!detects(
        &tagged,
        vector(&[symbol("K"), symbol("4294967295"), 7u32.into()])
    ));
    assert!(detects(
        &tagged,
        vector(&[symbol("K"), u32::MAX.into(), 7u32.into()])
    ));
}
