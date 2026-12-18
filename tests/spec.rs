use std::path::Path;

const TALLIES: &str = "contract Counts {
    persistent totals[user: Address]: u32 key ['Counter', user]
    pub view fn total(user: Address) -> u32 { return optional(totals[user]) ?? 0 }
    pub fn increment(user: Address, value: u32) -> u32 { return value }
    spec {
        increment(user, value) {
            ensures authorized(user)
            ensures result == old(total(user)) + value
        }
    }
}";

#[test]
fn specifications_are_erased() {
    for text in [
        TALLIES,
        include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro"),
    ] {
        let plain = format!("{}}}", text.split_once("    spec {").unwrap().0);
        assert_eq!(soro::compile(text).unwrap(), soro::compile(&plain).unwrap());
        assert_eq!(soro::analyze(text).unwrap(), soro::analyze(&plain).unwrap());
        let formatted = soro::format_source(text).unwrap();
        assert_eq!(
            soro::Source::new(text, Path::new("."))
                .guarantees()
                .unwrap()
                .render_lock(),
            soro::Source::new(&formatted, Path::new("."))
                .guarantees()
                .unwrap()
                .render_lock()
        );
        assert_eq!(
            soro::Source::new(text, Path::new("."))
                .emit_certora(28)
                .unwrap()
                .wasm(),
            soro::Source::new(&formatted, Path::new("."))
                .emit_certora(28)
                .unwrap()
                .wasm()
        );
    }
}

#[test]
fn plain_address_rule_arguments_do_not_narrow_muxed_inputs() {
    let src = r#"contract Pay {
        pub fn pay(to: MuxedAddress) {}
        spec { rule plain(to: Address) { call pay(to); assert true } }
    }"#;
    soro::emit_certora(src).unwrap();
    for bad in [
        src.replace("pay(to: MuxedAddress)", "pay(to: Address)")
            .replace("plain(to: Address)", "plain(to: MuxedAddress)"),
        src.replace("plain(to: Address)", "plain(to: Bytes)"),
    ] {
        assert!(
            soro::compile(&bad)
                .unwrap_err()
                .contains("rule value must have type")
        );
    }
    let wrong_key = src
        .replace(
            "pub fn pay",
            "persistent n[k: MuxedAddress]: u32 key ['N', k]\n pub fn pay",
        )
        .replace(
            "call pay(to)",
            "let seen: bool = present(n[to]); call pay(to)",
        );
    assert!(
        soro::compile(&wrong_key)
            .unwrap_err()
            .contains("rule value must have type MuxedAddress")
    );
}

#[test]
fn mint_obligations_follow_the_public_api_not_the_credited_amount() {
    let token = include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let plain = format!("{}}}", token.split_once("    spec {").unwrap().0);
    let mint_claims = |src: &str| {
        soro::Source::new(src, Path::new("."))
            .guarantees()
            .unwrap()
            .methods
            .remove("mint")
            .unwrap()
            .claims
            .into_iter()
            .map(|c| c.text)
            .collect::<Vec<_>>()
    };
    let expected = mint_claims(&plain);
    assert!(
        expected.iter().any(|c| c.contains("balance(to)"))
            && expected.iter().any(|c| c.contains("total_supply()"))
    );
    assert!(
        !expected.iter().any(|c| c.contains("admin"))
            && !expected.iter().any(|c| c.contains("paused()"))
    );
    let extra = plain.replace("token.issue(to, amount)", "token.issue(to, amount + 1i128)");
    assert_eq!(mint_claims(&extra), expected);
    let combined = mint_claims(token);
    assert!(
        combined
            .iter()
            .any(|c| c.contains("authorized(old(admin))"))
            && combined.iter().any(|c| c.contains("!old(paused())"))
    );
}

#[test]
fn reject_invalid_observations_before_emission() {
    for clause in [
        "authorized(value)",
        "old(result) == value",
        "old(old(value)) == value",
        "increment(user, value) == result",
        "total(value) == 1",
        "result + true",
        "optional(totals[user]) ?? false",
        "user == 0",
        "result",
        "missing()",
    ] {
        let err = soro::compile(&TALLIES.replace("authorized(user)", clause)).unwrap_err();
        assert!(err.starts_with("7:"), "{clause}: {err}");
    }
    for bad in [
        TALLIES.replace("increment(user, value)", "increment(value, user)"),
        TALLIES.replace("increment(user, value)", "unknown(user, value)"),
        TALLIES.replace("persistent", "temporary"),
        TALLIES.replace("spec {", "spec { invariant authorized(user)\n"),
    ] {
        assert!(soro::compile(&bad).is_err());
    }
}

#[test]
fn invariant_covers_unspecified_entries() {
    let text = TALLIES.replace("spec {", "spec { invariant 1 > -2i128\n");
    let source = soro::Source::new(&text, Path::new("."));
    let bundle = source.emit_certora(30).unwrap();
    let names: Vec<&str> = bundle.rules().iter().map(|r| r.name.as_str()).collect();
    for name in [
        "__certora_inv_0_total",
        "__certora_inv_0_increment",
        "__certora_method_increment",
    ] {
        assert!(names.contains(&name), "missing {name} in {names:?}");
    }
}
