use soroban_sdk::{
    Address, Env, String,
    testutils::{Address as _, Ledger},
    token::TokenClient,
};

#[test]
fn composed_tokens_expose_only_the_intended_entry_points() {
    use std::collections::BTreeSet;
    use wasmparser::{ExternalKind, Parser, Payload};

    const COMMON: &str = "__constructor allowance approve balance burn burn_from decimals mint
        name pause paused symbol transfer transfer_from unpause";
    for (source, extra) in [
        (
            include_str!("../examples/composition/governance.soro"),
            "allow_user allowed delegate disallow_user get_delegate get_total_supply
             get_total_supply_at_checkpoint get_votes get_votes_at_checkpoint",
        ),
        (
            include_str!("../examples/composition/capped.soro"),
            "grant_role revoke_role total_supply",
        ),
    ] {
        let wasm = soro::compile(source).unwrap();
        let mut actual = BTreeSet::new();
        for payload in Parser::new(0).parse_all(&wasm) {
            if let Payload::ExportSection(exports) = payload.unwrap() {
                for export in exports {
                    let export = export.unwrap();
                    if export.kind == ExternalKind::Func {
                        actual.insert(export.name);
                    }
                }
            }
        }
        let expected = COMMON
            .split_whitespace()
            .chain(extra.split_whitespace())
            .collect();
        assert_eq!(actual, expected);
    }
}

#[test]
fn voting_allowlist_accepts_sdk_transfers() {
    use soroban_sdk::{IntoVal, Symbol};
    let e = Env::default();
    let alice = Address::generate(&e);
    let bob = Address::generate(&e);
    let wasm = soro::compile(include_str!("../examples/composition/governance.soro")).unwrap();
    let id = e.register(wasm.as_slice(), (&alice,));
    let token = TokenClient::new(&e, &id);
    let mint = Symbol::new(&e, "mint");
    let args: soroban_sdk::Vec<soroban_sdk::Val> = (&alice, 10i128).into_val(&e);
    assert!(
        e.try_invoke_contract::<(), soroban_sdk::Error>(&id, &mint, args.clone())
            .is_err()
    );
    e.mock_all_auths();
    e.invoke_contract::<()>(&id, &mint, args);
    assert!(token.try_transfer(&alice, &bob, &4).is_err());
    e.invoke_contract::<()>(
        &id,
        &Symbol::new(&e, "allow_user"),
        (&bob, &alice).into_val(&e),
    );
    token.transfer(&alice, &bob, &4);
    assert_eq!(token.balance(&bob), 4);
}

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
