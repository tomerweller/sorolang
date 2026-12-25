//! The approved stock-budget difference in Privacy Pools. The pinned Rust
//! contract cannot complete a second deposit. Soro can. See
//! conformance/PARITY.md.
use super::*;

const TEST: &str = "\"local::later deposits fit the stock budget\"";
const METHOD: &str = "deposit";
const SDK: &str = "895e0e1c4d88a48ed457afdc4d5852f51f451f318fc0e36f6a645e6c02fc2bf3";
const CPU: i64 = 100_000_000;

pub(super) fn applies(case: &str, name: &str) -> bool {
    case == "privacy-pools/contract" && name == TEST
}

fn start<'a>(
    wasm: &'a [u8],
    root: &'a Path,
    protocol: u32,
    schema: &'a crate::ir::Contract,
    checks: &[Expr],
) -> Test<'a> {
    let mut test = Test::new(wasm, schema, root, protocol).unwrap();
    test.paired_meter = true;
    for step in checks {
        test.step(step).unwrap();
    }
    test
}

/// Compare everything up to the second deposit exactly. It must exhaust the
/// reference's CPU budget and nothing else, and leave the contract unchanged.
/// Soro must finish it. The test then compares the new root with the one the
/// upstream tree library computes for the same commitments.
pub(super) fn compare(
    soro: &Program,
    sdk: &[u8],
    root: &Path,
    protocol: u32,
    checks: &[Expr],
    strict: bool,
) -> Comparison {
    assert_eq!(abi::sha256(sdk), SDK);
    let deposits = checks
        .iter()
        .enumerate()
        .filter(|(_, step)| {
            step.op == "assert"
                && step.args[0].op == "=="
                && step.args[0].args[0].op.trim_start_matches('@') == METHOD
        })
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    let [_, second] = deposits[..] else {
        panic!("expected two deposits");
    };
    let mut a = start(&soro.wasm, root, protocol, &soro.schema, &checks[..second]);
    let b = start(sdk, root, protocol, &soro.schema, &checks[..second]);
    let names = |t: &Test| t.calls.iter().map(|c| c.name.clone()).collect::<Vec<_>>();
    assert_eq!(names(&a), ["__constructor", METHOD]);
    assert_eq!(names(&a), names(&b));
    let mut rows = compare_trace("privacy-pools/contract", TEST, &a.calls, &b.calls, strict);

    for step in &checks[second..] {
        a.step(step).unwrap();
    }
    a.verify_mocks().unwrap();
    assert_eq!(
        names(&a),
        ["__constructor", METHOD, METHOD, "get_merkle_root"]
    );
    let [_, first, x, _] = &a.calls[..] else {
        unreachable!();
    };
    assert_eq!((&x.id, &x.args), (&first.id, &first.args));
    assert_eq!((x.success, &x.outcome), (true, &ScVal::U32(1)));
    assert!(x.cpu <= CPU);

    // Call the reference directly. When the budget runs out, the host cannot
    // discard the one-time nonce it recorded for the mocked authorization.
    let h = b.h.clone();
    let hash = b.root_hash.clone();
    let id = b.current.clone();
    let before = snapshot(&h, &id, hash.as_ref(), None).unwrap();
    h.with_budget(|budget| budget.reset()).unwrap();
    let failure = h
        .call(
            object(&h, &id).unwrap(),
            Symbol::try_from_val(&h, &METHOD).unwrap(),
            values(&h, &first.args).unwrap(),
        )
        .unwrap_err();
    let y = h.get_last_invocation_resources().unwrap();
    let exceeded = b.check_observation_budget(METHOD, Some(&failure)).unwrap();
    assert_eq!(exceeded, [true, false, false, false]);
    assert_eq!(
        failure.error,
        soroban_env_common::Error::from_type_and_code(
            ScErrorType::Budget,
            ScErrorCode::ExceededLimit
        )
    );
    h.with_budget(|budget| budget.reset()).unwrap();
    let mut after = snapshot(&h, &id, hash.as_ref(), None).unwrap();
    let mut nonces = 0;
    after.storage.retain(|key, _| {
        let new = !before.storage.contains_key(key)
            && matches!(key, LedgerKey::ContractData(d)
                if matches!(d.key, ScVal::LedgerKeyNonce(_)));
        nonces += usize::from(new);
        !new
    });
    assert_eq!(nonces, 1);
    assert_eq!(
        (&before.storage, &before.code, &before.implementation),
        (&after.storage, &after.code, &after.implementation)
    );
    let events = h.get_contract_events().unwrap().0;
    assert!(events.iter().all(|e| e.failed_call));

    let (left, right) = (costs(x.resources.as_ref().unwrap()), costs(&y));
    assert!(
        left[0] < right[0] && left[1] <= right[1],
        "{left:?} vs {right:?}"
    );
    let mut approved = Row::new(
        "privacy-pools/contract",
        TEST,
        2,
        x,
        before.implementation.as_ref().unwrap(),
        Costs {
            soro: left,
            sdk: right,
        },
    );
    approved.disposition = Disposition::ApprovedDifference;
    rows.0.push(approved);
    rows
}
