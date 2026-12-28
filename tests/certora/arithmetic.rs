use super::*;

const EXACT: &str = r#"contract Exact {
    const LIMIT = 5u32
    const MIN = -2147483648i32
    pub fn square(x: u32) -> u32 { return x }
    pub fn unsigned(x: u64) -> u64 { return x }
    pub fn signed(x: i64) -> i64 { return x }
    pub fn refund(x: i128, y: i128) -> i128 { return x - y }
    pub fn high() -> i128 { return 18446744073709551617i128 }
    pub fn low() -> i128 { return -170141183460469231731687303715884105728i128 }
    spec {
        square(x) {
            ensures result * x + 1 > 0
            ensures -(result * x) <= 0
            ensures result >= -LIMIT
            ensures -old(LIMIT) == 0 - LIMIT
            ensures -MIN == 2147483648
        }
        unsigned(x) {
            ensures true || 340282366920938463463374607431768211455 + 1 == 0
            ensures !(false && result + 340282366920938463463374607431768211455 == 0)
            ensures x != 0 || result + 340282366920938463463374607431768211455 == 340282366920938463463374607431768211455
            ensures !(x == 0 && result + 340282366920938463463374607431768211455 == 0)
            ensures result + 1 > x
            ensures -result + x == 0
            ensures x - 18446744073709551615 <= 0
            ensures result != -1
            ensures result * x >= 0
        }
        signed(x) {
            ensures -result <= 9223372036854775808
            ensures result * (-1) == -x
            ensures -9223372036854775808 <= result
        }
        refund(x, y) {
            ensures result + y == x
            ensures result == x - y
        }
        rule conditional_sum(x: i128, y: i128, pick: bool) {
            let debit: i128 = if pick { y } else { 0 }
            let credit: i128 = if pick { 0 } else { y }
            call refund(x, y)
            assert x - debit == result + credit
        }
        rule mixed_sum(x: i128, pick: bool) {
            let wide = call high()
            let value: i128 = if pick { wide } else { x }
            call refund(x, x)
            assert (pick && value - x == 18446744073709551617 - x) ||
                (!pick && value - x == result)
        }
        high() {
            ensures result == 18446744073709551617
            ensures result * 18446744073709551615 == 340282366920938463463374607431768211455
        }
        low() {
            ensures -result == 170141183460469231731687303715884105728
            ensures result < -9223372036854775808
        }
    }
}"#;

const BOUNDARIES: &str = r#"test "integer boundaries" {
    assert env::init() == unit
    assert square(3037000499) == 3037000499
    assert square(3037000500) == 3037000500
    assert square(4294967295) == 4294967295
    assert unsigned(0u64) == 0u64
    assert unsigned(9223372036854775808u64) == 9223372036854775808u64
    assert unsigned(18446744073709551615u64) == 18446744073709551615u64
    assert signed(-9223372036854775808i64) == -9223372036854775808i64
    assert signed(9223372036854775807i64) == 9223372036854775807i64
    assert refund(281474976710656i128, -281474976710656i128) == 562949953421312i128
    assert high() == 18446744073709551617i128
    assert low() == -170141183460469231731687303715884105728i128
}"#;

fn false_claims() -> String {
    EXACT
        .replace("result + 1 > x", "result + 1 <= 18446744073709551615")
        .replace(
            "-result <= 9223372036854775808",
            "-result < 9223372036854775808",
        )
        .replace("result == 18446744073709551617", "result == 1")
        .replace("result < -9223372036854775808", "result == 0")
}

#[test]
fn host_integer_controls() {
    soro::run_tests(&format!("{EXACT}\n{BOUNDARIES}")).unwrap();
    for call in [
        "unsigned(18446744073709551615u64)",
        "signed(-9223372036854775808i64)",
        "high()",
        "low()",
    ] {
        let source = format!(
            "{}\ntest \"violates\" {{ assert env::init() == unit\n assert {call} == {call} }}",
            false_claims()
        );
        let err = soro::run_tests(&source).unwrap_err();
        assert!(err.contains("ensures"), "{err}");
    }
    for src in [EXACT, &false_claims()] {
        let b = soro::emit_certora(src).unwrap();
        assert!(b.skipped().iter().all(|s| !s.required), "{:?}", b.skipped());
    }
    for wrong in ["-LIMIT == 5", "-MIN < 0"] {
        let source = EXACT.replace("-MIN == 2147483648", wrong);
        let err = soro::run_tests(&format!("{source}\n{BOUNDARIES}")).unwrap_err();
        assert!(err.contains("violated ensures"), "{err}");
    }
}

#[test]
#[ignore = "requires Certora Prover"]
fn prove_integer_controls() {
    let prove =
        |src: &str| prove_bundle(&soro::emit_certora(src).unwrap(), &ProveOptions::default());
    prove(EXACT).unwrap();
    // At y = i128::MIN the mathematical product is -2^128, one
    // beyond the supported magnitude. Full-width inputs must expose it.
    let overflow = EXACT.replace(
        "x - debit == result + credit",
        "x - debit + credit == result + credit * 2",
    );
    let err = prove(&overflow).unwrap_err();
    assert!(
        err.contains("__certora_rule_conditional_sum") && err.contains("got FAIL"),
        "{err}"
    );
    let err = prove(&false_claims()).unwrap_err();
    for method in ["unsigned", "signed", "high", "low"] {
        assert!(
            err.contains(&format!(
                "__certora_method_{method} ({method}) failed: expected SUCCESS, got FAIL"
            )),
            "{err}"
        );
    }
}

const OVERFLOW: &str = r#"contract Outside {
    pub fn id(x: u64) -> u64 { return x }
    spec {
        id(x) {
            ensures result + 340282366920938463463374607431768211455 > 0 || true
        }
        rule premise(x: u64) {
            assume x + 340282366920938463463374607431768211455 > 0
            call id(x)
            assert result == x
        }
        rule borrow(x: u64) {
            call id(x)
            assert -340282366920938463463374607431768211455 - x < 0
        }
        rule product(x: u64) {
            call id(x)
            satisfy result * 340282366920938463463374607431768211455 >= 0
        }
        rule upper(x: u64) {
            call id(x)
            assert false || 18446744073709551616 * 18446744073709551616 > result
        }
        rule conjunction(x: u64) {
            call id(x)
            assert !(x != 0 && result + 340282366920938463463374607431768211455 < 0)
        }
    }
}"#;

#[test]
fn outside_integer_domain() {
    for (ty, value) in [("u128", "1u128"), ("i256", "1i256"), ("u256", "1u256")] {
        let src = format!(
            "contract Wide {{ pub fn id(x: {ty}) -> {ty} {{ return x }} spec {{ id(x) {{ ensures result == x }} }} }}"
        );
        soro::compile(&src).unwrap();
        soro::run_tests(&format!(
            "{src}\ntest \"wide\" {{ assert id({value}) == {value} }}"
        ))
        .unwrap();
        let error = soro::emit_certora(&src).unwrap_err();
        assert!(
            error.contains(ty) && error.contains("host tests"),
            "{error}"
        );
    }
    // The BigInt host observer accepts the mathematically true postcondition.
    soro::run_tests(&format!(
        "{OVERFLOW}\ntest \"outside\" {{ assert env::init() == unit\n assert id(1u64) == 1u64 }}"
    ))
    .unwrap();
    // The unsuffixed parser itself stops at u128::MAX.
    let too_big = "340282366920938463463374607431768211456u256";
    let src = EXACT.replace("result + 1 > x", &format!("result + {too_big} > x"));
    soro::compile(&src).unwrap();
    assert!(soro::emit_certora(&src).unwrap_err().contains("2^128 - 1"));
    let bad = OVERFLOW.replace(
        "assume x + 340282366920938463463374607431768211455",
        &format!("assume x + {too_big}"),
    );
    let err = soro::emit_certora(&bad).unwrap_err();
    assert!(
        err.contains("premise") && err.contains("2^128 - 1"),
        "{err}"
    );
}

#[test]
#[ignore = "requires Certora Prover"]
fn overflow_is_not_a_path_filter() {
    let err = prove_bundle(
        &soro::emit_certora(OVERFLOW).unwrap(),
        &ProveOptions::default(),
    )
    .unwrap_err();
    for rule in [
        "method_id",
        "rule_premise",
        "rule_borrow",
        "rule_product",
        "rule_upper",
        "rule_conjunction",
    ] {
        assert!(
            err.lines()
                .any(|l| l.contains(&format!("__certora_{rule} "))
                    && l.contains("expected SUCCESS, got FAIL")),
            "{err}"
        );
    }
    assert!(!err.contains("__certora_witness_"), "{err}");
    assert!(err.contains("intermediate magnitude"), "{err}");
}
