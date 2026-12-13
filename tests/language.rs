use soroban_env_host::{AddressObject, Env, EnvBase, Host, HostError, Symbol, TryFromVal, Val};

struct Contract(Host, AddressObject);
impl Contract {
    fn new(src: &str) -> Self {
        let host = Host::test_host_with_recording_footprint();
        let wasm = soro::compile(src).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let id = host.register_test_contract_wasm(&wasm);
        Self(host, id)
    }
    fn call(&self, name: &str, args: &[Val]) -> Result<Val, HostError> {
        self.0.call(
            self.1,
            Symbol::try_from_val(&self.0, &name).unwrap(),
            self.0.vec_new_from_slice(args)?,
        )
    }
    fn number(&self, name: &str, args: &[Val]) -> u32 {
        u32::try_from_val(&self.0, &self.call(name, args).unwrap()).unwrap()
    }
}

#[test]
fn counter_persists_across_invocations() {
    let c = Contract::new(include_str!("../examples/counter.soro"));
    for i in 1..=5 {
        assert_eq!(c.number("increment", &[]), i)
    }
}

#[test]
fn checked_arithmetic_and_private_calls() {
    let c = Contract::new(include_str!("../examples/math.soro"));
    assert_eq!(c.number("sum", &[2u32.into(), 20u32.into()]), 42);
    assert_eq!(c.number("sum", &[u32::MAX.into(), 0u32.into()]), u32::MAX);
    assert!(c.call("sum", &[u32::MAX.into(), 1u32.into()]).is_err());
    assert!(c.call("sum", &[0u32.into(), u32::MAX.into()]).is_err());
    assert!(c.call("sum", &[true.into(), 0u32.into()]).is_err());
    assert!(c.call("double", &[1u32.into()]).is_err());
}

#[test]
fn reports_source_errors() {
    for (body, err) in [
        ("return true", "expected u32"),
        ("return 4294967296", "invalid u32"),
        ("return z", "unknown value"),
        ("let x = 1", "missing return"),
    ] {
        let msg = soro::compile(&format!(
            "contract Test {{\n pub fn f() -> u32 {{ {body} }} }}"
        ))
        .unwrap_err();
        assert!(msg.starts_with("2:") && msg.contains(err), "{msg}");
    }
}
