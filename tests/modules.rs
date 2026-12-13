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
fn existing_modules_require_constructorless_contracts() {
    let upgrade = include_str!("../examples/openzeppelin/lazy_v2.soro");
    assert!(soro::compile(&upgrade.replace("OzAccess(existing)", "OzAccess()")).is_err());
    assert!(soro::compile(&upgrade.replace("struct Score", "init() {} struct Score")).is_err());
}

#[test]
fn delegated_roles_survive_admin_renunciation_and_reindex_members() {
    use soroban_sdk::{IntoVal, Vec};
    let wasm = soro::compile(include_str!(
        "../examples/openzeppelin/allowlist_policy.soro"
    ))
    .unwrap();
    let e = Env::default();
    let admin = Address::generate(&e);
    let manager = Address::generate(&e);
    let other = Address::generate(&e);
    let id = e.register(wasm.as_slice(), (&admin, &manager));
    e.mock_all_auths();
    let role = Symbol::new(&e, "manager");
    let delegate = Symbol::new(&e, "delegate");
    let call = |name, args| e.invoke_contract::<()>(&id, &Symbol::new(&e, name), args);
    call("grant_role", (&other, &delegate, &admin).into_val(&e));
    call("set_role_admin", (&role, &delegate).into_val(&e));
    call("renounce_admin", soroban_sdk::vec![&e]);
    call("grant_role", (&other, &role, &other).into_val(&e));
    call("revoke_role", (&manager, &role, &other).into_val(&e));
    assert_eq!(
        e.invoke_contract::<Option<u32>>(
            &id,
            &Symbol::new(&e, "has_role"),
            (&other, &role).into_val(&e)
        ),
        Some(0)
    );
    assert_eq!(
        e.invoke_contract::<Address>(
            &id,
            &Symbol::new(&e, "get_role_member"),
            (&role, 0u32).into_val(&e)
        ),
        other
    );
    call("renounce_role", (&role, &other).into_val(&e));
    assert_eq!(
        e.invoke_contract::<Vec<Symbol>>(
            &id,
            &Symbol::new(&e, "get_existing_roles"),
            soroban_sdk::vec![&e]
        ),
        soroban_sdk::vec![&e, delegate]
    );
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
#[test]
fn module_registry_covers_the_standard_library() {
    use std::collections::BTreeSet;
    let files = std::fs::read_dir("stdlib")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "soro"))
        .collect::<BTreeSet<_>>();
    let mut names = BTreeSet::new();
    let mut registered = BTreeSet::new();
    for (name, file) in soro::bundled_modules() {
        assert!(names.insert(name), "duplicate module: {name}");
        assert!(
            registered.insert(std::path::PathBuf::from(file)),
            "duplicate source: {file}"
        );
    }
    assert_eq!(registered, files);
    let files = std::fs::read_dir("stdlib/extensions")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect::<BTreeSet<_>>();
    let mut extensions = BTreeSet::new();
    for (name, file) in soro::bundled_extensions() {
        assert!(names.insert(name));
        assert!(extensions.insert(std::path::PathBuf::from(file)));
    }
    assert_eq!(extensions, files);
}

#[test]
fn extensions_share_hooks_but_reject_collisions() {
    let example = include_str!("../examples/openzeppelin/auditor.soro");
    soro::compile(example).unwrap();
    for broken in [
        example.replace("use OzAuditor", "use OzAuditor use OzAuditor"),
        example.replace("use OzAuditor", "use Unknown"),
        example.replace("fn authorize", "fn missing"),
        example.replace("use OzAuditor", "use OzAuditor fn validate() {}"),
    ] {
        assert!(soro::compile(&broken).is_err());
    }
}
