//! Exercise syntax through the compiled host, not just the parser.
use soro::{compile, run_tests};

#[test]
fn expression_depth_includes_else_if_and_composed_chains() {
    let check = |expr: &str| {
        compile(&format!(
            "contract C {{ pub fn f() -> u32 {{ return {expr} }} }}"
        ))
    };
    let arm = "if false { 1 } else ";
    assert!(check(&format!("{}{{ 2 }}", arm.repeat(8))).is_ok());
    for expression in [
        format!("{}{{ 2 }}", arm.repeat(80)),
        format!("(1{}){}", " + 1".repeat(40), " + 1".repeat(40)),
    ] {
        assert!(
            check(&expression)
                .unwrap_err()
                .contains("expression too deeply nested")
        );
    }
}

#[test]
fn repeated_deposits_and_skipped_fallbacks() {
    let source = r#"contract Balances {
        instance reads: u32
        persistent funds[u32]: u32
        fn key() -> u32 {
            write reads = read_or(reads, 0) + 1
            return 7
        }
        pub fn deposit(n: u32) -> u32 {
            let next = read_or(funds[key()], 0) + n
            write funds[7] = next
            return read_or(funds[7], 1 / 0)
        }
        pub fn counted() -> u32 { return require reads else trap }
    }
    test "two deposits" {
        assert deposit(8) == 8
        assert deposit(3) == 11
        assert counted() == 2
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        source.replace("read_or(funds[key()], 0)", "funds[key()] ?? 0"),
        source.replace("write funds", "funds"),
        source.replace("reads", "instance"),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn records_branches_and_numeric_boundaries() {
    let source = r#"contract Probe {
    const STEP = 0x10
    instance balance: u32
    struct Payment { amount: u32, fee: u32 }
    enum Rate: u32 { Low = 1, High = 42 }
    error Bad = 1
    pub fn deposit() -> u32 {
        let old = Payment(amount: read_or(balance, 0), fee: 1)
        let next = Payment(amount: old.amount + STEP, ..old)
        write balance = next.amount
        return next.amount
    }
    pub fn early(n: u32) -> u32 {
        if n == 0 { return 7 } else if n == 1 { return 9 }
        return n % 2
    }
    pub fn option(n: Option<u32>) -> u32 {
        return match n { Some(x) => x, None => fail Bad, }
    }
    pub fn rate(n: Rate) -> u32 { return match n { Low => 1, High => 42 } }
    pub fn rem() -> i128 { return -7i128 % 3i128 }
    pub fn remu() -> u128 { return 7u128 % 3u128 }
    pub fn big() -> u64 { return 123u64 }
    pub fn minimum() -> i128 { return -170141183460469231731687303715884105728i128 % -1i128 }
    pub fn negate(n: i32) -> i32 { return -n }
    pub fn text() -> String { return "abc\"\n" }
}
test "effects" {
    assert deposit() == 16
    assert deposit() == 32
    assert early(0) == 7 && early(1) == 9 && early(22) == 0
    assert option(8) == 8
    assert env::fails(option(unit)) == env::error(1)
    assert rate(42) == 42
    assert rem() < 0i128
    assert remu() == 1u128
    assert big() == 123u64
    assert minimum() == 0i128
    assert negate(1_000i32) == -1000i32
    assert 0x10u32 / 2 * 3 - 4 == 20
    assert text() == "abc\"\n"
}
"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        source.replace("amount: old.amount + STEP, ..old", "old.amount, old.fee"),
        source.replace("..old", "amount: 4"),
        source.replace("return 7", "return 7; return 8"),
        source.replace("return next.amount", "return next.amount; deposit(2)"),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn syntax_errors_are_not_silent_reinterpretations() {
    for body in [
        "let a = 1 let b = 2",
        "let a = f\n(1)",
        "let v = empty()",
        "let n = 5u32u32",
        "let n = 20 / 2; let n = 1",
        "let x = \"\\x\"",
        "let y = read_or(slot)",
    ] {
        let source = format!(
            "contract C {{ fn empty() {{}} fn f(n:u32)->u32 {{ return n }} pub fn test_it() {{ {body} }} }}"
        );
        assert!(compile(&source).is_err(), "{body}");
    }
    let source = "contract C { pub fn sum(n:u32,) -> u32 { let x = n; return x + 1 } }";
    let formatted = soro::format_source(source).unwrap();
    assert!(formatted.contains("n;\n"));
    assert_eq!(soro::format_source(&formatted).unwrap(), formatted);
    assert_eq!(compile(source), compile(&source.replace(';', "/*\n*/")));
}

#[test]
fn fixture_order_and_helper_names_are_explicit() {
    let src = r#"contract C { pub fn len() -> u32 { return 2 } }
        fixture other { pub fn len() -> u32 { return 5 } }
        test "override" with other { assert len() == 5 }
        test "regular" { assert len() == env::len(env::vec(4, 5)) }"#;
    assert_eq!(run_tests(src).unwrap(), 2);
    assert!(run_tests(&src.replace("with other", "with missing")).is_err());
}

#[test]
fn malformed_constructors_and_capture_are_rejected() {
    for source in [
        "contract C { pub fn bad() -> u32 { return empty_map::<u32>() } }",
        "contract C { pub fn bad() -> u32 { return empty_map::<u32,u32,u32>() } }",
        "contract C { fn f(n:u32) {} pub fn bad() { f(..x) } }",
        "contract C { fn f(n:u32) {} pub fn bad() { f(n: 1) } }",
        "contract C { fn f() {} pub fn bad() { f\n() } }",
        "contract C { error trap = 4 pub fn bad() {} }",
        "contract C { fn v() {} pub fn bad() { _ = tuple(v()) } }",
        "contract C { const LIMIT = 9; pub fn bad(n:Option<u32>) -> u32 { return match n { Some(LIMIT) => LIMIT, None => 0 } } }",
        "contract C { fn len(x:Bytes)->u32 { return 4 } pub fn bad(x:Bytes)->u32 { return len(x) } }",
        "contract C { group mint { mint } pub fn mint() {} }",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
}

#[test]
fn declared_values_cross_the_test_boundary() {
    let source = r#"contract C {
        enum State { Ready, Pending }
        union Rate { Fixed(u32), Missing }
        struct Quote { state: State, rate: Rate }
        error Invalid = 77
        pub fn fee(q: Quote) -> u32 {
            check q.state == State.Ready else Invalid
            return match q.rate { Fixed(n) => n, Missing => fail Invalid }
        }
    }
    test "named inputs" {
        assert fee(Quote(state: State.Ready, rate: Rate.Fixed(7))) == 7
        assert env::fails(fee(Quote(state: State.Pending, rate: Rate.Missing))) == env::error(Invalid)
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
}
