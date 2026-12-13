#[test]
fn tests_execute_isolated_wasm_and_do_not_ship() {
    let src = include_str!("../examples/counter.soro");
    let test = format!(
        "{src}\ntest \"a\" {{ assert increment() == 1 assert increment() == 2 }}\ntest \"b\" {{ assert increment() == 1 }}"
    );
    assert_eq!(soro::compile(src), soro::compile(&test));
    assert_eq!(soro::run_tests(&test).unwrap(), 2);
    assert!(soro::run_tests(&test.replace("== 2", "== 3")).is_err());
}

#[test]
fn failed_expectations_cannot_pass_as_contract_errors() {
    let src = include_str!("../examples/counter.soro");
    for check in [
        "assert fails(increment()) == error(1)",
        "assert fails(error(1)) == error(1)",
        "mock(address(1), 'foo', vec(), unit) assert increment() == 1",
        "mock(address(1), 'foo', vec(2), unit) assert fails(invoke_at(address(1), 'foo', 3)) == error(1)",
        "for i in 0 { assert false }",
    ] {
        let test = format!("{src}\ntest \"negative\" {{ {check} }}");
        assert!(soro::run_tests(&test).is_err(), "{check}");
    }
}

#[test]
fn formatter_preserves_literals_and_comments() {
    let src = "contract C {\n// }\npub fn s() -> String {\nreturn \"{  // \"\n}\n}";
    let text = soro::format_source(src).unwrap();
    assert!(text.contains("        return \"{  // \""));
    assert_eq!(soro::format_source(&text).unwrap(), text);
}
