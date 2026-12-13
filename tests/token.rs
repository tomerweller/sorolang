use soroban_sdk::{
    Address, Env, String,
    testutils::{Address as _, Ledger},
    token::TokenClient,
};

#[test]
fn rust_client_exercises_sep41() {
    let e = Env::default();
    let alice = Address::generate(&e);
    let bob = Address::generate(&e);
    let wasm = soro::compile(include_str!("../examples/token/token.soro")).unwrap();
    let id = e.register(wasm.as_slice(), (&alice, 1000i128));
    let token = TokenClient::new(&e, &id);
    assert_eq!(token.name(), String::from_str(&e, "Soro Dollar"));
    assert_eq!(token.symbol(), String::from_str(&e, "SRD"));
    assert_eq!(token.decimals(), 7);
    assert_eq!(token.balance(&alice), 1000);
    assert!(token.try_transfer(&alice, &bob, &10).is_err());
    e.mock_all_auths();
    assert!(token.try_transfer(&alice, &bob, &-1).is_err());
    token.transfer(&alice, &bob, &250);
    token.transfer(&alice, &alice, &750);
    assert_eq!(token.balance(&alice), 750);
    let until = e.ledger().sequence() + 10;
    token.approve(&alice, &bob, &500, &until);
    token.transfer_from(&bob, &alice, &bob, &100);
    token.burn_from(&bob, &alice, &50);
    token.burn(&bob, &25);
    assert_eq!(token.balance(&alice), 600);
    assert_eq!(token.balance(&bob), 325);
    assert_eq!(token.allowance(&alice, &bob), 350);
    assert!(token.try_transfer_from(&bob, &alice, &bob, &351).is_err());
    e.ledger().set_sequence_number(until);
    assert_eq!(token.allowance(&alice, &bob), 350);
    e.ledger().set_sequence_number(until + 1);
    assert_eq!(token.allowance(&alice, &bob), 0);
    assert!(token.try_burn_from(&bob, &alice, &1).is_err());
    assert!(token.try_approve(&alice, &bob, &5, &until).is_err());
    token.approve(&alice, &bob, &0, &0);
}
