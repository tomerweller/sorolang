//! Exercise the OpenZeppelin dispatcher and real Soro policies together.
use soroban_sdk::{Address, Env, Error, IntoVal, Symbol, contracttype, testutils::Address as _};

#[contracttype]
#[derive(Clone)]
struct Snapshot {
    address: Address,
    balance: i128,
    frozen: i128,
}

#[contracttype]
#[derive(Clone)]
enum Hook {
    Created,
    Transferred,
}

#[contracttype]
#[derive(Clone)]
enum Transfer {
    Recovery,
    Standard,
}

#[test]
fn failed_policy_rolls_back_prior_hooks_and_recovery_moves_partial_locks() {
    let e = Env::default();
    e.mock_all_auths();
    let admin = Address::generate(&e);
    let manager = Address::generate(&e);
    let token = Address::generate(&e);
    let deploy = |src| {
        let wasm = soro::compile(src).unwrap();
        e.register(wasm.as_slice(), (&admin, &manager))
    };
    let dispatcher = deploy(include_str!("../examples/openzeppelin/rwa/compliance.soro"));
    let locks = deploy(include_str!(
        "../examples/openzeppelin/rwa/compliance_initial_lockup_period.soro"
    ));
    let supply = deploy(include_str!(
        "../examples/openzeppelin/rwa/compliance_supply_limit.soro"
    ));
    let invoke = |id, name, args| e.invoke_contract::<()>(id, &Symbol::new(&e, name), args);
    invoke(&dispatcher, "bind_token", (&token, &manager).into_val(&e));
    for policy in [&locks, &supply] {
        invoke(
            policy,
            "set_compliance_address",
            (&token, &dispatcher, &admin).into_val(&e),
        );
        invoke(
            &dispatcher,
            "add_module_to",
            (Hook::Created, policy, &manager).into_val(&e),
        );
    }
    invoke(
        &dispatcher,
        "add_module_to",
        (Hook::Transferred, &locks, &manager).into_val(&e),
    );
    invoke(
        &locks,
        "set_lockup_period",
        (&token, 100u32, &manager).into_val(&e),
    );
    invoke(
        &supply,
        "set_supply_limit",
        (&token, 90i128, &manager).into_val(&e),
    );
    let mut source = Snapshot {
        address: Address::generate(&e),
        balance: 0,
        frozen: 0,
    };
    let target = Snapshot {
        address: Address::generate(&e),
        balance: 0,
        frozen: 0,
    };
    let locked = |account: &Snapshot| {
        e.invoke_contract::<i128>(
            &locks,
            &Symbol::new(&e, "get_locked_amount"),
            (&token, &account.address).into_val(&e),
        )
    };
    invoke(
        &dispatcher,
        "created",
        (&source, 80i128, &token).into_val(&e),
    );
    source.balance = 80;
    assert_eq!(locked(&source), 80);
    // The lock policy runs first; the supply cap then rejects this mint.
    assert!(
        e.try_invoke_contract::<(), Error>(
            &dispatcher,
            &Symbol::new(&e, "created"),
            (&source, 20i128, &token).into_val(&e)
        )
        .is_err()
    );
    assert_eq!(locked(&source), 80);
    let args = |kind: Transfer| (&source, &target, 30i128, kind, &token).into_val(&e);
    assert!(
        e.try_invoke_contract::<(), Error>(
            &dispatcher,
            &Symbol::new(&e, "transferred"),
            args(Transfer::Standard)
        )
        .is_err()
    );
    invoke(&dispatcher, "transferred", args(Transfer::Recovery));
    assert_eq!((locked(&source), locked(&target)), (50, 30));
}
