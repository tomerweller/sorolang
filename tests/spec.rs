use std::path::Path;

const TALLIES: &str = include_str!("../examples/tallies/tallies.soro");

#[test]
fn specifications_are_erased() {
    for text in [
        TALLIES,
        include_str!("../examples/swap/swap.soro"),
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
        assert!(err.starts_with("18:"), "{clause}: {err}");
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
