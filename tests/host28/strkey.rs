mod vectors;
use vectors::{C, G, M, W};

#[test]
fn host_version_controls_muxed_contract_support() {
    use host28::{Env, EnvBase, Host, Symbol, TryFromVal};
    let source = r#"contract Roundtrip {
        pub fn text(s: String) -> String { return strkey(muxed_address(s)) }
        pub fn raw(s: String) -> String { return strkey(muxed_address(bytes(s))) }
    }"#;
    let wasm = soro_compiler::compile_for_protocol(source, 28).unwrap();
    let host = Host::test_host_with_recording_footprint();
    assert_eq!(
        host.with_ledger_info(|l| Ok(l.protocol_version)).unwrap(),
        28
    );
    let id = host.register_test_contract_wasm(&wasm);
    for name in ["text", "raw"] {
        let method = Symbol::try_from_val(&host, &name).unwrap();
        for key in [G, C, M, W] {
            let input = host.string_new_from_slice(key.as_bytes()).unwrap();
            let result = host.call(
                id,
                method,
                host.vec_new_from_slice(&[input.into()]).unwrap(),
            );
            if key == W {
                assert!(result.is_err(), "host 28 accepted W via {name}");
            } else {
                let value = host28::xdr::ScVal::try_from_val(&host, &result.unwrap()).unwrap();
                assert_eq!(
                    value,
                    host28::xdr::ScVal::String(host28::xdr::ScString(key.try_into().unwrap()))
                );
            }
        }
    }
}
