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
fn formatter_preserves_literals_and_comments() {
    let src = "contract C {\n// }\npub fn s() -> String {\nreturn \"{  // \"\n}\n}";
    let text = soro::format_source(src).unwrap();
    assert!(text.contains("        return \"{  // \""));
    assert_eq!(soro::format_source(&text).unwrap(), text);
}
