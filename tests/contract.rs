use soroban_env_host::{
    Env, Host, Symbol, TryFromVal,
    xdr::{Limits, ReadXdr, ScSpecEntry, ScSpecTypeDef},
};
use wasmparser::{Parser, Payload};

#[test]
fn host_executes_tagged_u32_exports() {
    for value in [42, 0, u32::MAX] {
        let wasm = soro::constant_contract("answer", value).unwrap();
        let host = Host::test_host_with_recording_footprint();
        let address = host.register_test_contract_wasm(&wasm);
        let name = Symbol::try_from_val(&host, &"answer").unwrap();
        let result = host.call(address, name, host.vec_new().unwrap()).unwrap();
        assert_eq!(u32::try_from_val(&host, &result).unwrap(), value);
    }
}

#[test]
fn client_can_read_the_exported_signature() {
    let wasm = soro::constant_contract("answer", 42).unwrap();
    let spec = Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            Payload::CustomSection(s) if s.name() == "contractspecv0" => {
                Some(ScSpecEntry::from_xdr(s.data(), Limits::none()).unwrap())
            }
            _ => None,
        });
    let Some(ScSpecEntry::FunctionV0(f)) = spec else {
        panic!("missing function specification");
    };
    assert_eq!(f.name.0.as_slice(), b"answer");
    assert!(f.inputs.is_empty());
    assert_eq!(f.outputs.as_slice(), &[ScSpecTypeDef::U32]);
}
