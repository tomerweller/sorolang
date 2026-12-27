//! The approved stock-budget difference in the liquidity calculator. The
//! pinned Rust contract exhausts its CPU budget on one upstream input. Soro
//! finishes within it. See conformance/PARITY.md.
use super::*;
use evidence::addr;

const TEST: &str = "\"test_out_of_fuel\"";
const METHOD: &str = "get_liquidity";
/// `ScError::Budget(ExceededLimit)`.
const EXHAUSTED: ScVal = ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit));
/// The Rust contract's own answer when given more CPU.
const LIQUIDITY: u128 = 345_242_385_178;
const LIMITS: [u64; 2] = [100_000_000, 40 * 1024 * 1024];

pub(super) fn applies(case: &str, name: &str) -> bool {
    case == "aquarius_calculator" && name == TEST
}

/// Run the companion test, replacing its assertion about the expensive call.
fn run(
    wasm: &[u8],
    root: &Path,
    schema: &ir::Contract,
    checks: &[Expr],
    cpu: u64,
    exhausted: bool,
) -> Vec<Call> {
    let mut test = Test::new(wasm, schema, root).unwrap();
    test.paired_meter = true;
    let mut measured = false;
    for step in checks {
        let target_arg = match &step.kind {
            syntax::ExprKind::Assert(cond) => match &cond.kind {
                syntax::ExprKind::Binary {
                    op: syntax::BinaryOp::Eq,
                    left,
                    ..
                } => match &left.kind {
                    syntax::ExprKind::Call { name, args, .. } if name == METHOD => Some(args),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let Some(call_args) = target_arg else {
            test.step(step).unwrap();
            continue;
        };
        assert!(!std::mem::replace(&mut measured, true));
        test.h
            .with_budget(|b| b.reset_limits(cpu, LIMITS[1]))
            .unwrap();
        let id = test.current.clone();
        let [arg] = call_args.as_slice() else {
            panic!("expected one pool vector");
        };
        let pools = test.eval(arg, false).unwrap();
        test.invoke(&id, Some(METHOD), &[pools], CallMode::Try)
            .unwrap();
        let expected = if exhausted {
            EXHAUSTED
        } else {
            vector(vec![u256(LIQUIDITY)]).unwrap()
        };
        test.calls.last_mut().unwrap().expectation.1 = xdr(&expected);
        test.h
            .with_budget(|b| b.reset_limits(LIMITS[0], LIMITS[1]))
            .unwrap();
    }
    assert!(measured, "missing {METHOD} assertion");
    test.verify_mocks().unwrap();
    let expected = Hash(Sha256::digest(wasm).into());
    assert!(
        test.calls
            .iter()
            .all(|c| c.implementation.as_ref() == Some(&expected))
    );
    let id = default_contract_id(&test.h).unwrap();
    let pools = vector(vec![addr(3)]).unwrap();
    let amounts = |values: &[u64]| {
        vector(
            values
                .iter()
                .map(|&lo| ScVal::U128(UInt128Parts { hi: 0, lo }))
                .collect(),
        )
        .unwrap()
    };
    let row = vector(vec![
        symbol("stable").unwrap(),
        amounts(&[10, 5000, 1718230749, 5000, 1718230749]),
        amounts(&[5157363573, 61817519211, 11875744570237, 5866985200]),
    ])
    .unwrap();
    let get = xdr(&vector(vec![
        addr(2),
        symbol("get").unwrap(),
        vector(vec![pools.clone()]).unwrap(),
        vector(vec![row]).unwrap(),
    ])
    .unwrap());
    assert_eq!(test.calls.len(), 5);
    for (i, call) in test.calls.iter().enumerate() {
        assert_eq!(call.id, id);
        assert_eq!(
            call.inputs.limits,
            Some([if i == 3 { cpu } else { LIMITS[0] }, LIMITS[1]])
        );
        if i == 3 {
            assert_eq!(call.args, std::slice::from_ref(&pools));
            assert_eq!(call.inputs.mocks, std::slice::from_ref(&get));
        } else {
            assert!(call.success && call.inputs.mocks.is_empty());
            assert_eq!(call.outcome, if i == 4 { addr(2) } else { ScVal::Void });
        }
    }
    assert_eq!(test.calls[1].args, [addr(1)]);
    assert_eq!(test.calls[2].args, [addr(1), addr(2)]);
    assert_eq!(
        (test.calls[3].ledger, test.calls[3].inputs.timestamp),
        (1, 1918465537)
    );
    test.calls
}

/// Compare every other call exactly. Return the usual rows and gaps.
pub(super) fn compare(
    soro: &Program,
    original: &[u8],
    sdk: &[u8],
    root: &Path,
    checks: &[Expr],
    strict: bool,
) -> Comparison {
    assert_eq!(
        abi::sha256(original),
        pins::sha256("aquarius_calculator_sdk")
    );
    assert_eq!(abi::sha256(sdk), pins::sha256("aquarius_calculator_sdk30"));
    verify_decision(
        compare_one(soro, original, root, checks, strict),
        compare_one(soro, sdk, root, checks, strict),
    )
}

fn compare_one(
    soro: &Program,
    sdk: &[u8],
    root: &Path,
    checks: &[Expr],
    strict: bool,
) -> Comparison {
    let a = run(&soro.wasm, root, &soro.schema, checks, LIMITS[0], false);
    let b = run(sdk, root, &soro.schema, checks, LIMITS[0], true);
    let names = |calls: &[Call]| calls.iter().map(|c| c.name.clone()).collect::<Vec<_>>();
    let order = [
        "__constructor",
        "init_admin",
        "set_pools_plane",
        METHOD,
        "get_pools_plane",
    ];
    assert_eq!(
        (names(&a), names(&b)),
        (
            order.map(String::from).to_vec(),
            order.map(String::from).to_vec()
        )
    );
    let (x, y) = (&a[3], &b[3]);
    // Only the outcome and whether the budget ran out may differ.
    assert_eq!(
        (&x.id, &x.name, &x.args, x.ledger),
        (&y.id, &y.name, &y.args, y.ledger)
    );
    let answer = vector(vec![u256(LIQUIDITY)]).unwrap();
    assert_eq!((x.success, &x.outcome), (true, &answer));
    assert_eq!((y.success, &y.outcome), (false, &EXHAUSTED));
    assert_eq!(x.inputs, y.inputs);
    assert_eq!((&x.before, &x.before_code), (&y.before, &y.before_code));
    assert_eq!(x.exceeded, [false; 4]);
    assert_eq!(y.exceeded[1..], [false; 3]);
    // WASM stops before a charge it cannot pay, so the reference ends just
    // below its limit. The host's error identifies the exhausted budget.
    assert!(x.cpu < y.cpu && x.cpu <= LIMITS[0] as i64);
    for call in [x, y] {
        assert!(call.events.is_empty() && call.auth.is_empty());
        assert_eq!(
            (&call.before, &call.before_code),
            (&call.storage, &call.code)
        );
    }
    let (left, right) = (
        evidence::measured(x.resources.as_ref().unwrap()),
        evidence::measured(y.resources.as_ref().unwrap()),
    );
    assert!(
        left.iter().zip(right).all(|(&s, r)| s <= r),
        "{left:?} vs {right:?}"
    );
    // The answer itself comes from the reference, not from Soro.
    let raised = run(sdk, root, &soro.schema, checks, 4 * LIMITS[0], false);
    assert_eq!((raised[3].success, &raised[3].outcome), (true, &answer));
    assert_effects("aquarius_calculator", TEST, 3, x, &raised[3]);
    let mut approved = Row::new(
        "aquarius_calculator",
        TEST,
        3,
        x,
        y,
        Costs {
            soro: left,
            sdk: right,
        },
    );
    approved.disposition = Disposition::ApprovedDifference;
    approved.decision = Some(evidence::Decision::new(&raised[3]));
    let (mut rows, mut regressions, mut gaps) =
        compare_trace("aquarius_calculator", TEST, &a[..3], &b[..3], strict);
    rows.push(approved);
    let (reads, bad, missing) =
        compare_trace_at("aquarius_calculator", TEST, &a[4..], &b[4..], strict, 4);
    rows.extend(reads);
    regressions.extend(bad);
    gaps.extend(missing);
    (rows, regressions, gaps)
}

fn u256(n: u128) -> ScVal {
    ScVal::U256(UInt256Parts {
        hi_hi: 0,
        hi_lo: 0,
        lo_hi: (n >> 64) as u64,
        lo_lo: n as u64,
    })
}
