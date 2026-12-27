//! The approved stock-budget difference in Privacy Pools. The pinned Rust
//! contract cannot complete a second deposit. Soro can. See
//! conformance/PARITY.md.
use super::*;
use evidence::addr;

const TEST: &str = "\"local::later deposits fit the stock budget\"";
const METHOD: &str = "deposit";
const CPU: i64 = 100_000_000;

pub(super) fn applies(case: &str, name: &str) -> bool {
    case == "privacy-pools/contract" && name == TEST
}

fn start<'a>(
    wasm: &'a [u8],
    root: &'a Path,
    schema: &'a ir::Contract,
    checks: &[Expr],
) -> Test<'a> {
    let mut test = Test::new(wasm, schema, root).unwrap();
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
    original: &[u8],
    sdk: &[u8],
    root: &Path,
    checks: &[Expr],
    strict: bool,
) -> Comparison {
    assert_eq!(abi::sha256(original), pins::sha256("privacy_pools_sdk"));
    assert_eq!(abi::sha256(sdk), pins::sha256("privacy_pools_sdk30"));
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
    let deposits = checks
        .iter()
        .enumerate()
        .filter(|(_, step)| {
            matches!(
                &step.kind,
                syntax::ExprKind::Assert(cond)
                    if matches!(
                        &cond.kind,
                        syntax::ExprKind::Binary {
                            op: syntax::BinaryOp::Eq,
                            left,
                            ..
                        } if matches!(&left.kind, syntax::ExprKind::Call { name, .. } if name == METHOD)
                    )
            )
        })
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    let [_, second] = deposits[..] else {
        panic!("expected two deposits");
    };
    let mut a = start(&soro.wasm, root, &soro.schema, &checks[..second]);
    let mut b = start(sdk, root, &soro.schema, &checks[..second]);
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
    let [init, first, x, root] = &a.calls[..] else {
        unreachable!();
    };
    let bytes = |s| ScVal::Bytes(hex(s).unwrap().try_into().unwrap());
    let id = default_contract_id(&a.h).unwrap();
    assert_eq!(init.args, [bytes("00"), addr(3), addr(4), addr(5)]);
    assert_eq!((init.success, &init.outcome), (true, &ScVal::Void));
    assert_eq!(
        first.args,
        [
            addr(6),
            bytes("0100000000000000000000000000000000000000000000000000000000000007")
        ]
    );
    let transfer = xdr(&vector(vec![
        addr(3),
        symbol("transfer").unwrap(),
        vector(vec![
            addr(6),
            address(&id),
            ScVal::I128(Int128Parts {
                hi: 0,
                lo: 1_000_000_000,
            }),
        ])
        .unwrap(),
        ScVal::Void,
    ])
    .unwrap());
    for call in &a.calls {
        assert_eq!(call.id, id);
        assert_eq!((call.ledger, call.inputs.timestamp), (0, 0));
        assert_eq!(call.inputs.limits, Some([CPU as u64, 40 * 1024 * 1024]));
        assert_eq!(call.exceeded, [false; 4]);
        if call.name == METHOD {
            assert_eq!(call.inputs.mocks, std::slice::from_ref(&transfer));
        }
    }
    assert_eq!((first.success, &first.outcome), (true, &ScVal::U32(0)));
    assert_eq!((&x.id, &x.args), (&first.id, &first.args));
    assert_eq!((x.success, &x.outcome), (true, &ScVal::U32(1)));
    assert!(root.success && root.args.is_empty());
    assert_eq!(
        root.outcome,
        bytes("3beb522bc2510019f1f1663565bd6f646254d1dacd916cceed7da310c8d4ee34")
    );
    assert_eq!((&x.storage, &x.code), (&root.before, &root.before_code));
    assert_eq!(
        (&root.before, &root.before_code),
        (&root.storage, &root.code)
    );
    assert!(root.events.is_empty() && root.auth.is_empty() && root.upgrade.is_none());
    assert!(x.cpu <= CPU);

    // Call the reference directly. When the budget runs out, the host cannot
    // discard the one-time nonce it recorded for the mocked authorization.
    let h = b.h.clone();
    let hash = b.root_hash.clone();
    let id = b.current.clone();
    let before = snapshot(&h, &id, hash.as_ref(), None).unwrap();
    assert_eq!((&before.storage, &before.code), (&x.before, &x.before_code));
    let inputs = Inputs::capture(&b, &id, &x.args);
    h.with_budget(|budget| budget.reset()).unwrap();
    let failure = h
        .call(
            object(&h, &id).unwrap(),
            Symbol::try_from_val(&h, &METHOD).unwrap(),
            values(&h, &x.args).unwrap(),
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
    let inputs = inputs.with_limits(&h);
    assert_eq!(x.inputs, inputs);
    b.verify_mocks().unwrap();
    let mut after = snapshot(&h, &id, hash.as_ref(), None).unwrap();
    let mut decision = evidence::Decision::new(root);
    after.storage.retain(|key, (value, ttl)| {
        let new = !before.storage.contains_key(key)
            && matches!(key, LedgerKey::ContractData(d)
                if ScVal::Address(d.contract.clone()) == addr(6)
                    && d.durability == ContractDataDurability::Temporary
                    && matches!(d.key, ScVal::LedgerKeyNonce(_)));
        if new {
            assert_eq!((value.clone(), *ttl), (ScVal::Void, Some(6_311_999)));
            decision.nonce(key, value, *ttl);
        }
        !new
    });
    assert!(decision.recording_nonce.is_some());
    assert_eq!(
        (&before.storage, &before.code, &before.implementation),
        (&after.storage, &after.code, &after.implementation)
    );
    let events = h.get_contract_events().unwrap().0;
    assert!(events.iter().all(|e| e.failed_call));

    let (left, right) = (
        evidence::measured(x.resources.as_ref().unwrap()),
        evidence::measured(&y),
    );
    assert!(
        left[0] < right[0] && left[1] <= right[1],
        "{left:?} vs {right:?}"
    );
    let rejected = Call {
        expectation: (
            checks[second].at,
            xdr(&ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit))),
        ),
        inputs,
        exceeded,
        id,
        deployment: false,
        name: METHOD.into(),
        args: x.args.clone(),
        success: false,
        outcome: ScVal::try_from_val(&h, &Val::from(failure.error)).unwrap(),
        ledger: h.get_ledger_sequence().unwrap().into(),
        implementation: before.implementation,
        upgrade: None,
        before: before.storage,
        before_code: before.code,
        storage: after.storage,
        code: after.code,
        auth: h.get_authenticated_authorizations().unwrap(),
        events: vec![],
        cpu: y.instructions,
        memory: y.mem_bytes,
        resources: Some(y),
        callback: None,
        nested: vec![],
    };
    let mut approved = Row::new(
        "privacy-pools/contract",
        TEST,
        2,
        x,
        &rejected,
        Costs {
            soro: left,
            sdk: right,
        },
    );
    approved.disposition = Disposition::ApprovedDifference;
    approved.decision = Some(decision);
    rows.0.push(approved);
    rows
}
