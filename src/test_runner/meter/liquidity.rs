//! The approved stock-budget difference in the liquidity calculator. The
//! pinned Rust contract exhausts its CPU budget on one upstream input. Soro
//! finishes within it. See conformance/PARITY.md.
use super::*;

const TEST: &str = "\"test_out_of_fuel\"";
const METHOD: &str = "get_liquidity";
const SDK: &str = "01972d66068825157dd553a14efefee157c560437e829f41b8ae3c8af31dcef6";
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
    schema: &syntax::Contract,
    checks: &[Expr],
    cpu: u64,
) -> Vec<Call> {
    let mut test = Test::new(wasm, schema, root, 30).unwrap();
    test.paired_meter = true;
    let mut measured = false;
    for step in checks {
        let target = step.op == "assert"
            && step.args[0].op == "=="
            && step.args[0].args[0].op.trim_start_matches('@') == METHOD;
        if !target {
            test.step(step).unwrap();
            continue;
        }
        assert!(!std::mem::replace(&mut measured, true));
        test.h
            .with_budget(|b| b.reset_limits(cpu, LIMITS[1]))
            .unwrap();
        let id = test.current.clone();
        let pools = test.vars["pools"].clone();
        test.invoke(&id, Some(METHOD), &[pools], CallMode::Try)
            .unwrap();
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
    test.calls
}

/// Compare every other call exactly. Return the usual rows and gaps.
pub(super) fn compare(
    soro: &Program,
    sdk: &[u8],
    root: &Path,
    checks: &[Expr],
    strict: bool,
) -> Comparison {
    assert_eq!(abi::sha256(sdk), SDK);
    let [mut a, mut b] =
        [&soro.wasm[..], sdk].map(|wasm| run(wasm, root, &soro.schema, checks, LIMITS[0]));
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
    let (x, y) = (a.remove(3), b.remove(3));
    // Only the outcome and whether the budget ran out may differ.
    assert_eq!(
        (&x.id, &x.name, &x.args, x.ledger),
        (&y.id, &y.name, &y.args, y.ledger)
    );
    let answer = vector(vec![u256(LIQUIDITY)]).unwrap();
    assert_eq!((x.success, &x.outcome), (true, &answer));
    assert_eq!((y.success, &y.outcome), (false, &EXHAUSTED));
    // WASM stops before a charge it cannot pay, so the reference ends just
    // below its limit. The host's error identifies the exhausted budget.
    assert!(x.cpu < y.cpu && x.cpu <= LIMITS[0] as i64);
    for call in [&x, &y] {
        assert!(call.events.is_empty() && call.auth.is_empty());
        assert_eq!(
            (&call.before, &call.before_code),
            (&call.storage, &call.code)
        );
    }
    let (left, right) = (
        costs(x.resources.as_ref().unwrap()),
        costs(y.resources.as_ref().unwrap()),
    );
    assert!(
        left.iter().zip(right).all(|(&s, r)| s <= r),
        "{left:?} vs {right:?}"
    );
    // The answer itself comes from the reference, not from Soro.
    let raised = run(sdk, root, &soro.schema, checks, 4 * LIMITS[0]);
    assert_eq!((raised[3].success, &raised[3].outcome), (true, &answer));
    let mut approved = Row::new(
        "aquarius_calculator",
        TEST,
        3,
        &x,
        y.implementation.as_ref().unwrap(),
        Costs {
            soro: left,
            sdk: right,
        },
    );
    approved.disposition = Disposition::ApprovedDifference;
    let mut comparison = compare_trace("aquarius_calculator", TEST, &a, &b, strict);
    // Preserve the real ordinal of the read after the approved call.
    for row in &mut comparison.0 {
        if row.ordinal >= 3 {
            row.ordinal += 1;
        }
    }
    let position = comparison.0.partition_point(|row| row.ordinal < 3);
    comparison.0.insert(position, approved);
    comparison
}

fn u256(n: u128) -> ScVal {
    ScVal::U256(UInt256Parts {
        hi_hi: 0,
        hi_lo: 0,
        lo_hi: (n >> 64) as u64,
        lo_lo: n as u64,
    })
}
