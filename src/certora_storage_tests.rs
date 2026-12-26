use soro_compiler::certora::presence_probe;
use soroban_env_host::{Env, EnvBase, Host, Symbol, TryFromVal, Val};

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
