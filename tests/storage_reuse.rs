//! The compiler reuses storage keys, presence, values and lifetimes within a
//! function. That must not change what a contract does.
use soroban_sdk::{
    Address, Env, Error, IntoVal, Symbol, Val, Vec,
    testutils::{
        Address as _, EnvTestConfig, Ledger,
        storage::{Instance, Persistent},
    },
};

fn env() -> Env {
    let mut e = Env::default();
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    e.ledger().with_mut(|l| {
        l.sequence_number = 1_000;
        l.min_persistent_entry_ttl = 150;
        l.max_entry_ttl = 10_000;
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

#[test]
fn a_repeated_key_keeps_the_effects_of_computing_it() {
    let e = env();
    let wasm = soro::compile(
        "contract Example {
            persistent x[a: Address]: u32 key ['x', a]
            instance log: u32
            fn note(a: Address) -> Address { write log = (read log ?? 0) + 1; return a }
            fn swap(a: Address) -> Address { delete x[a]; return a }
            pub fn count(a: Address) -> u32 {
                write x[note(a)] = 1
                write x[note(a)] = (read x[note(a)] ?? 9) + 1
                return (read log ?? 0) * 10 + (read x[a] ?? 0)
            }
            pub fn gone(a: Address) -> u32 {
                write x[a] = 1
                return read x[swap(a)] ?? 7
            }
        }",
    )
    .unwrap();
    let id = e.register(wasm.as_slice(), ());
    let a = Address::generate(&e);
    assert_eq!(call(&e, &id, "count", (a.clone(),)), Ok(32));
    assert_eq!(call(&e, &id, "gone", (a,)), Ok(7));
}

#[test]
fn a_write_invalidates_an_entry_that_another_key_names() {
    let e = env();
    let wasm = soro::compile(
        "contract Example {
            persistent x[a: Address]: u32 key ['x', a]
            fn held(a: Address) -> u32 {
                if exists x[a] { extend x[a] to 500 threshold 400 }
                return read x[a] ?? 0
            }
            fn add(a: Address, n: u32) { write x[a] = held(a) + n }
            pub fn move(a: Address, b: Address, n: u32) -> u32 {
                let before = held(a)
                add(a, n)
                add(b, n)
                return before * 100 + held(a) * 10 + held(b)
            }
            pub fn drop(a: Address, b: Address) -> u32 {
                let kept = held(a)
                delete x[b]
                return kept * 10 + held(a)
            }
        }",
    )
    .unwrap();
    let id = e.register(wasm.as_slice(), ());
    let [a, b] = [(); 2].map(|()| Address::generate(&e));
    assert_eq!(call(&e, &id, "move", (&a, &b, 1u32)), Ok(11));
    // One entry under two names.
    assert_eq!(call(&e, &id, "move", (&a, &a, 1u32)), Ok(133));
    assert_eq!(call(&e, &id, "drop", (&a, &b)), Ok(33));
    assert_eq!(call(&e, &id, "drop", (&a, &a)), Ok(30));
}

#[test]
fn an_entry_created_after_a_test_still_gets_its_extension() {
    let e = env();
    let wasm = soro::compile(
        "contract Example {
            persistent x: u32
            pub fn make(again: bool) -> u32 {
                if exists x { extend x to 500 threshold 400 }
                write x = 1
                if exists x { extend x to 500 threshold 400 }
                if again {
                    extend x to 500 threshold 400
                    delete x
                    write x = 2
                    extend x to 500 threshold 400
                }
                extend instance to 600 threshold 300
                extend instance to 600 threshold 300
                return read x ?? 0
            }
        }",
    )
    .unwrap();
    for (again, value) in [(false, 1), (true, 2)] {
        let id = e.register(wasm.as_slice(), ());
        assert_eq!(call(&e, &id, "make", (again,)), Ok(value));
        let key = Symbol::new(&e, "x");
        e.as_contract(&id, || {
            assert_eq!(e.storage().persistent().get_ttl(&key), 500);
            assert_eq!(e.storage().instance().get_ttl(), 600);
        });
    }
}
