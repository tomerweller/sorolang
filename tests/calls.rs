use soroban_env_host::{Env, EnvBase, Host, Symbol, TryFromVal, Val};

#[test]
fn square_root_covers_small_and_object_boundaries() {
    use soroban_sdk::{Env as Sdk, IntoVal, Symbol as Sym};
    let wasm = soro::compile("contract Roots { pub fn root(n: i128) -> i128 { return sqrt(n) } }")
        .unwrap();
    let e = Sdk::default();
    let id = e.register(wasm.as_slice(), ());
    let name = Sym::new(&e, "root");
    for n in [0i128, 1, 2, 4, 123456789, (1 << 55) - 1, 1 << 55, i128::MAX] {
        assert_eq!(
            e.invoke_contract::<i128>(&id, &name, (n,).into_val(&e)),
            n.isqrt()
        );
    }
    assert!(
        e.try_invoke_contract::<i128, soroban_sdk::Error>(&id, &name, (-1i128,).into_val(&e))
            .is_err()
    );
}

#[test]
fn swap_settles_and_rolls_back_both_legs() {
    use soroban_sdk::{
        Address, Env as Sdk, IntoVal, Symbol as Sym, testutils::Address as _, token,
    };
    let env = Sdk::default();
    env.mock_all_auths();
    let a = Address::generate(&env);
    let b = Address::generate(&env);
    let admin = Address::generate(&env);
    let ta = env
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    let tb = env.register_stellar_asset_contract_v2(admin).address();
    let x = token::StellarAssetClient::new(&env, &ta);
    let y = token::StellarAssetClient::new(&env, &tb);
    x.mint(&a, &1000);
    let wasm = soro::compile(include_str!("../examples/swap/swap.soro")).unwrap();
    let id = env.register(wasm.as_slice(), ());
    let swap = || {
        env.try_invoke_contract::<(), soroban_sdk::Error>(
            &id,
            &Sym::new(&env, "swap"),
            (&a, &b, &ta, &tb, 1000i128, 4500i128, 5000i128, 950i128).into_val(&env),
        )
    };
    assert!(swap().is_err());
    assert_eq!((x.balance(&a), x.balance(&b)), (1000, 0));
    y.mint(&b, &5000);
    assert_eq!(swap(), Ok(Ok(())));
    assert_eq!(env.auths().len(), 2);
    assert_eq!((x.balance(&a), x.balance(&b)), (50, 950));
    assert_eq!((y.balance(&a), y.balance(&b)), (4500, 500));
}

#[test]
fn arithmetic_matches_rust_checked_i128() {
    let h = Host::test_host_with_recording_footprint();
    h.enable_debug().unwrap();
    for (op, oracle) in [
        ("+", i128::checked_add as fn(i128, i128) -> Option<i128>),
        ("-", i128::checked_sub),
        ("*", i128::checked_mul),
        ("/", i128::checked_div),
    ] {
        let src =
            format!("contract C {{ pub fn calc(a: i128, b: i128) -> i128 {{ return a {op} b }} }}");
        let id = h.register_test_contract_wasm(&soro::compile(&src).unwrap());
        for (a, b) in [
            (8, 2),
            (-7, 3),
            (i128::MAX, 1),
            (i128::MIN, -1),
            (i128::MAX, i128::MAX),
            (1 << 100, -3),
            (0, 0),
            (-1, 1 << 55),
        ] {
            let args = h
                .vec_new_from_slice(&[
                    Val::try_from_val(&h, &a).unwrap(),
                    Val::try_from_val(&h, &b).unwrap(),
                ])
                .unwrap();
            let result = h.call(id, Symbol::try_from_val(&h, &"calc").unwrap(), args);
            assert_eq!(
                result
                    .as_ref()
                    .ok()
                    .map(|v| i128::try_from_val(&h, v).unwrap()),
                oracle(a, b),
                "{a} {op} {b}: {result:?}"
            );
        }
    }
}

#[test]
fn recoverable_call_outcomes() {
    let h = Host::test_host_with_recording_footprint();
    let caller = h.register_test_contract_wasm(
        &soro::compile(
            "contract Caller {
        interface Child { fn run() }
        pub fn test(target: Address) -> u32 {
            return match try call Child(target).run() {
                Ok => 0, ContractError => 1, InvokeError => 2, DecodeError => 3
            }
        }
    }",
        )
        .unwrap(),
    );
    for (code, body) in [
        "pub fn run() { write value = 1 }",
        "errors { Bad = 7 } pub fn run() { write value = 1; check false else Bad }",
        "pub fn run() { write value = 1; let x = 1 / 0 }",
        "pub fn run() -> u32 { write value = 1; return 123 }",
    ]
    .iter()
    .enumerate()
    {
        let child = h.register_test_contract_wasm(
            &soro::compile(&format!(
                "contract Child {{
                    instance value: u32 key 'VALUE'
                    pub view fn read() -> u32 {{ return optional(value) ?? 0 }}
                    {body}
                }}"
            ))
            .unwrap(),
        );
        let result = h
            .call(
                caller,
                Symbol::try_from_val(&h, &"test").unwrap(),
                h.vec_new_from_slice(&[child.into()]).unwrap(),
            )
            .unwrap();
        assert_eq!(u32::try_from_val(&h, &result).unwrap(), code as u32);
        // A bad receipt is decoded after the child has already committed.
        let stored = h
            .call(
                child,
                Symbol::try_from_val(&h, &"read").unwrap(),
                h.vec_new().unwrap(),
            )
            .unwrap();
        assert_eq!(
            u32::try_from_val(&h, &stored).unwrap(),
            u32::from(matches!(code, 0 | 3)),
            "{body}"
        );
    }
}
