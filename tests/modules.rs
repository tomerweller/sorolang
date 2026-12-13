use soroban_sdk::{Address, Env, Symbol, testutils::Address as _, token::TokenClient};
const HARBOR: &str = include_str!("../examples/harbor.soro");

#[test]
fn guard_covers_exported_and_local_calls() {
    let src = HARBOR.replacen(
        "error Paused",
        "pub fn via(to: Address) { mint(to, 1i128) } error Paused",
        1,
    );
    let wasm = soro::compile(&src).unwrap();
    let env = Env::default();
    let owner = Address::generate(&env);
    let user = Address::generate(&env);
    let id = env.register(wasm.as_slice(), (&owner, 1000i128));
    let token = TokenClient::new(&env, &id);
    env.mock_all_auths();
    env.invoke_contract::<()>(&id, &Symbol::new(&env, "pause"), soroban_sdk::vec![&env]);
    token.approve(&owner, &user, &100, &1000);
    assert!(token.try_transfer_from(&user, &owner, &user, &5).is_err());
    assert!(token.try_transfer(&owner, &user, &5).is_err());
    assert!(token.try_burn(&owner, &5).is_err());
    assert!(token.try_burn_from(&user, &owner, &5).is_err());
    use soroban_sdk::IntoVal;
    assert!(
        env.try_invoke_contract::<(), soroban_sdk::Error>(
            &id,
            &Symbol::new(&env, "via"),
            (&user,).into_val(&env)
        )
        .is_err()
    );
    assert_eq!(token.allowance(&owner, &user), 100);
    env.invoke_contract::<()>(&id, &Symbol::new(&env, "unpause"), soroban_sdk::vec![&env]);
    token.transfer_from(&user, &owner, &user, &5);
    assert_eq!(token.balance(&user), 5);
}

#[test]
fn reject_incomplete_policies_and_hidden_access() {
    for src in [
        HARBOR.replace(", burn_from", ""),
        HARBOR.replace("always: approve", "always: burn, approve"),
        HARBOR.replace("export mint", "export issue"),
        HARBOR.replace("export mint", "export burn"),
        HARBOR
            .replace(
                "export mint",
                "instance theft: i128 key 'token_balances' export mint",
            )
            .replace("instance theft", "persistent theft"),
        HARBOR.replace(
            "export mint",
            "pub fn bypass() { token.issue(self, 100i128) } export mint",
        ),
        HARBOR.replace(
            "export mint",
            "pub fn bypass() { token.init(self, 100i128) } export mint",
        ),
    ] {
        assert!(soro::compile(&src).is_err(), "{src}")
    }
}

#[test]
fn ordered_specializations() {
    let wasm = soro::compile(
        "contract Test {
        view fn larger<T: Ordered>(a: T, b: T) -> T { return if a > b { a } else { b } }
        pub fn narrow() -> u32 { return larger::<u32>(11, 10) }
        pub fn wide() -> i128 { return larger::<i128>(11i128, 12i128) }
    }",
    )
    .unwrap();
    let e = Env::default();
    let id = e.register(wasm.as_slice(), ());
    assert_eq!(
        e.invoke_contract::<u32>(&id, &Symbol::new(&e, "narrow"), soroban_sdk::vec![&e]),
        11
    );
    assert_eq!(
        e.invoke_contract::<i128>(&id, &Symbol::new(&e, "wide"), soroban_sdk::vec![&e]),
        12
    );
}
