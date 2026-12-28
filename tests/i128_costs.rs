//! Compare the same arithmetic workload across compiler revisions.
use soroban_sdk::{Env, Error, IntoVal, Symbol, testutils::EnvTestConfig};

const SOURCE: &str = "contract Arithmetic {
    pub fn mul(x:i128,y:i128,d:i128)->i128 { return x*y }
    pub fn div(x:i128,y:i128,d:i128)->i128 { return x/y }
    pub fn rem(x:i128,y:i128,d:i128)->i128 { return x%y }
    pub fn scaled(x:i128,y:i128,d:i128)->i128 { return mul_div(x,y,d) }
    pub fn residue(x:i128,y:i128,d:i128)->i128 { return mul_rem(x,y,d) }
    pub fn root(x:i128,y:i128,d:i128)->i128 { return sqrt(x) }
}";

fn env() -> Env {
    let mut e = Env::default();
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    e
}

#[test]
fn early_exit_before_inlined_arithmetic() {
    // Limits from a8069a20. WASM charges a whole scope up front, even
    // when the first check prevents the addition or subtraction.
    let x = 1i128 << 100;
    for (op, expected, cpu) in [("+", x + 1, 80440), ("-", x - 1, 80444)] {
        let wasm = soro::compile(&format!(
            "contract Balance {{
                pub fn adjust(ok: bool, x: i128, y: i128) -> i128 {{
                    check ok else trap
                    return x {op} y
                }}
            }}"
        ))
        .unwrap();
        let e = env();
        let id = e.register(wasm.as_slice(), ());
        for (ok, cpu, mem) in [(false, 77410, 77084), (true, cpu, 77188)] {
            let result = e.try_invoke_contract::<i128, Error>(
                &id,
                &Symbol::new(&e, "adjust"),
                (ok, x, 1i128).into_val(&e),
            );
            if ok {
                assert_eq!(result.unwrap().unwrap(), expected);
            } else {
                assert!(matches!(result, Err(Ok(_))));
            }
            let cost = e.cost_estimate().resources();
            println!(
                "I128_GUARD {op} {ok} {} {}",
                cost.instructions, cost.mem_bytes
            );
            assert!(
                cost.instructions <= cpu && cost.mem_bytes <= mem,
                "{cost:?}"
            );
        }
    }
}

#[test]
fn repeated_full_width_division() {
    // Keep the dividend full-width on every iteration. Limits measured on
    // 7d7dab8f include one module instantiation and 32 calls to step.
    for (d, plain, mixed) in [
        (3i128, (638429, 96145), (647302, 97197)),
        (7, (638429, 96145), (647302, 97197)),
        (1 << 32, (638429, 96145), (647302, 97197)),
        ((1 << 64) + 1, (796317, 102801), (805190, 103853)),
    ] {
        for (extra, (cpu, mem)) in [
            ("", plain),
            ("pub fn other(x:i128,y:i128)->i128 { return x*y }", mixed),
        ] {
            let source = format!(
                "contract Run {{
                {extra}
                view fn step(x:i128,i:u32)->i128 {{
                    let q = x/{d}i128
                    return if q > 0i128 {{ x }} else {{ 0i128 }}
                }}
                pub view fn calc(x:i128,n:u32)->i128 {{ return repeat(n,x,step) }}
            }}"
            );
            let wasm = soro::compile(&source).unwrap();
            let e = env();
            let id = e.register(wasm.as_slice(), ());
            let result = e.invoke_contract::<i128>(
                &id,
                &Symbol::new(&e, "calc"),
                (i128::MAX, 32u32).into_val(&e),
            );
            assert_eq!(result, i128::MAX);
            let cost = e.cost_estimate().resources();
            println!(
                "I128_REPEAT divisor={d} mixed={} CPU={} memory={}",
                !extra.is_empty(),
                cost.instructions,
                cost.mem_bytes
            );
            assert!(
                cost.instructions <= cpu && cost.mem_bytes <= mem,
                "divisor {d} with {extra:?}: {cost:?}"
            );
        }
    }
}

#[test]
fn signed_arithmetic_costs() {
    let wasm = soro::compile(SOURCE).unwrap();
    let (min, max) = (i128::MIN, i128::MAX);
    let e = env();
    let id = e.register(wasm.as_slice(), ());
    // Protocol 30 CPU and memory for this exact fixture compiled at 7d7dab8f.
    // Check each invocation separately, including the overflow paths.
    let limits = [
        (161108, 86723),
        (170254, 87059),
        (168200, 86955),
        (174119, 87187),
        (169163, 87059),
        (173028, 87187),
        (167109, 86955),
        (178593, 87257),
        (166687, 86822),
        (185100, 87518),
        (183046, 87414),
        (175954, 87182),
        (185100, 87518),
        (863058, 106608),
    ];
    let cases = [
        ("mul", 7, 9, 0, Some(63)),
        ("mul", 1, max, 0, Some(max)),
        ("mul", min, -1, 0, None),
        (
            "mul",
            (1 << 63) - 1,
            (1 << 64) - 1,
            0,
            Some(((1i128 << 63) - 1) * ((1i128 << 64) - 1)),
        ),
        ("div", max, 1, 0, Some(max)),
        ("div", max, (1 << 64) + 1, 0, Some(max / ((1 << 64) + 1))),
        ("div", min, -1, 0, None),
        ("rem", max, 1, 0, Some(0)),
        ("scaled", 30, 50, 20, Some(75)),
        ("scaled", max, max, max, Some(max)),
        ("scaled", min, min, max, None),
        ("residue", max, max, 1, Some(0)),
        ("residue", -max, max, min, Some(max)),
        ("root", max, 0, 0, Some(max.isqrt())),
    ];
    assert_eq!(cases.len(), limits.len());
    for ((method, x, y, d, expected), (cpu, mem)) in cases.into_iter().zip(limits) {
        let result = e.try_invoke_contract::<i128, Error>(
            &id,
            &Symbol::new(&e, method),
            (x, y, d).into_val(&e),
        );
        let cost = e.cost_estimate().resources();
        match expected {
            Some(v) => assert_eq!(result.unwrap().unwrap(), v),
            None => assert!(matches!(result, Err(Ok(_)))),
        }
        println!(
            "I128_COST {method} {x} {y} {d} {} {}",
            cost.instructions, cost.mem_bytes
        );
        assert!(
            cost.instructions <= cpu && cost.mem_bytes <= mem,
            "{method}({x}, {y}, {d}) exceeded {cpu} CPU or {mem} bytes"
        );
    }
}
