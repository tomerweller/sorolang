//! The compiler returns errors through internal functions. That must not change
//! what a contract does.
use soroban_sdk::{Address, Env, Error, IntoVal, Symbol, Val, Vec, testutils::EnvTestConfig};

fn env() -> Env {
    let mut e = Env::default();
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    e
}

fn call(e: &Env, id: &Address, name: &str, args: impl IntoVal<Env, Vec<Val>>) -> Result<u32, u32> {
    let name = Symbol::new(e, name);
    match e.try_invoke_contract::<u32, Error>(id, &name, args.into_val(e)) {
        Ok(value) => Ok(value.unwrap()),
        Err(error) => Err(error.unwrap().get_code()),
    }
}

/// Host functions a module imports.
fn imports(wasm: &[u8], module: &str, name: &str) -> bool {
    wasmparser::Parser::new(0)
        .parse_all(wasm)
        .any(|p| match p.unwrap() {
            wasmparser::Payload::ImportSection(r) => r.into_imports().any(|i| {
                let i = i.unwrap();
                (i.module, i.name) == (module, name)
            }),
            _ => false,
        })
}

#[test]
fn errors_leave_helpers_loops_and_values_without_an_import() {
    let e = env();
    let source = "contract Example {
        errors { Low = 1, High = 2 }
        instance n: u32
        fn limit(x: u32) -> u32 { check x < 5 else High; return x }
        fn step(sum: u32, i: u32) -> u32 { write n = i; return sum + limit(i) }
        fn total(x: u32) -> u32 { check x > 0 else Low; return repeat(x, 0, step) }
        pub fn run(x: u32) -> u32 { return if x == 9 { limit(x) + 1 } else { total(x) + total(1) } }
        pub fn last() -> u32 { return read n ?? 77 }
    }";
    let wasm = soro::compile(source).unwrap();
    assert!(!imports(&wasm, "x", "5"), "fail_with_error");
    let id = e.register(wasm.as_slice(), ());
    assert_eq!(call(&e, &id, "run", (0u32,)), Err(1));
    assert_eq!(call(&e, &id, "run", (9u32,)), Err(2));
    assert_eq!(call(&e, &id, "run", (7u32,)), Err(2));
    // A failure rolls back what the loop wrote.
    assert_eq!(call(&e, &id, "last", ()), Ok(77));
    assert_eq!(call(&e, &id, "run", (3u32,)), Ok(3));
    assert_eq!(call(&e, &id, "last", ()), Ok(0));

    // A result that could itself be an error keeps the explicit failure.
    let any = "contract Example {
        errors { Low = 1 }
        fn pick(v: Any, x: u32) -> Any { check x > 0 else Low; return v }
        pub fn run(v: Any, x: u32) -> u32 {
            return if pick(v, x) == pick(v, x + 1) { 1 } else { 2 }
        }
    }";
    let wasm = soro::compile(any).unwrap();
    assert!(imports(&wasm, "x", "5"), "fail_with_error");
    let id = e.register(wasm.as_slice(), ());
    let error = Error::from_contract_error(5).to_val();
    assert_eq!(call(&e, &id, "run", (error, 1u32)), Ok(1));
    assert_eq!(call(&e, &id, "run", (error, 0u32)), Err(1));
}
