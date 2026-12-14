use std::path::Path;

const TALLIES: &str = "contract Counts {
    persistent totals[Address]: u32 key 'Counter'
    pub view fn total(user: Address) -> u32 { return read_or(totals[user], 0) }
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
            soro::emit_lean(text).unwrap(),
            soro::emit_lean(&formatted).unwrap()
        );
    }
}

#[test]
fn mint_obligations_follow_the_public_api_not_the_credited_amount() {
    let token = include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let plain = format!("{}}}", token.split_once("    spec {").unwrap().0);
    let model = |src: &str| {
        let lean = soro::Source::new(src, Path::new("."))
            .emit_shared_lean()
            .unwrap();
        lean.split_once("def post_mint :")
            .unwrap()
            .1
            .split_once("\ndef ")
            .unwrap()
            .0
            .to_owned()
    };
    let expected = model(&plain);
    assert!(expected.contains("balances v_to") && expected.contains("supply"));
    assert!(!expected.contains("s_admin") && !expected.contains("s_stopped"));
    let extra = plain.replace("token.issue(to, amount)", "token.issue(to, amount + 1i128)");
    assert_eq!(model(&extra), expected);
    let combined = model(token);
    assert!(combined.contains("s_admin") && combined.contains("s_stopped"));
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
        "read_or(totals[user], false)",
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
    let script = source.emit_proofs().unwrap();
    for name in ["initial", "keep_total", "keep_increment", "post_increment"] {
        assert!(script.contains(&format!("theorem {name} :")));
    }
}
