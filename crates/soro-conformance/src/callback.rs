//! Probe.protected is the envelope, not the account implementation. Credit
//! only a direct, metered __check_auth subcall at the selected account.
use super::*;

pub(super) fn measure_account(
    wasm: &[u8],
    root: &Path,
    protocol: u32,
    schema: &ir::Contract,
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut t = Test::new(wasm, schema, root, protocol)?;
    t.h.enable_debug().map_err(err)?;
    t.paired_meter = true;
    t.paired_probe = true;
    for check in checks {
        t.step(check)?;
    }
    t.verify_mocks()?;
    let expected = Hash(Sha256::digest(wasm).into());
    let mut callbacks = t.calls.iter().filter(|call| call.callback.is_some());
    let call = callbacks.next().ok_or("missing account callback")?;
    if callbacks.next().is_some() || call.implementation.as_ref() != Some(&expected) {
        return Err("unexpected account callback implementation or count".into());
    }
    let probe = ContractExecutable::Wasm(Hash(
        Sha256::digest(t.dependency("../../../tests/fixtures/probe.soro")?).into(),
    ));
    for state in [&call.before, &call.storage] {
        let key = instance_key(&call.id);
        if !matches!(state.get(key.as_ref()), Some((ScVal::ContractInstance(instance), _))
            if instance.executable == probe)
        {
            return Err("unexpected probe executable".into());
        }
    }
    Ok(t.calls)
}

#[test]
fn a_shared_probe_is_not_evidence_of_a_specific_callback() {
    let root = repo_path("examples/soroban-examples/modular_account");
    let input = read_suite(&root.join("modular_account.soro")).unwrap();
    let protocol = input.protocol;
    let suite = input.parse(&root).unwrap();
    let p = compile_contract(suite.contract, protocol).unwrap();
    let mut test = Test::new(&p.wasm, &p.schema, &root, protocol).unwrap();
    test.h.enable_debug().unwrap();
    test.paired_meter = true;
    test.paired_probe = true;
    for check in &suite.tests[0].checks {
        test.step(check).unwrap();
        if test.calls.last().is_some_and(|c| c.callback.is_some()) {
            break;
        }
    }
    let call = test.calls.last().unwrap();
    assert!(call.callback.is_some());
    assert_eq!(call.inputs.auth_mode, "enforcing");
    assert_eq!(call.inputs.auth_entries.len(), 1);
    assert!(test.tracker.entries.borrow().is_empty());
    let wrong = ContractId(Hash([99; 32]));
    assert!(callback_resources(&test.h, &wrong, &call.id, &[address(&wrong)]).is_err());
    assert!(callback_resources(&test.h, &test.current, &wrong, &call.args).is_err());
    assert_eq!(call.auth.len(), 1);
    assert_eq!(call.auth[0].0, ScAddress::Contract(test.current.clone()));
    let probe = call.id.clone();
    let args = call.args.clone();
    let account = test.current.clone();
    let supplied = call.inputs.auth_entries.clone();
    let entry = SorobanAuthorizationEntry::from_xdr_base64(&supplied[0], XDR_LIMITS).unwrap();
    test.enforce_auth(vec![entry]).unwrap();
    test.invoke(&account, Some("__constructor"), &[], CallMode::ExpectFail)
        .unwrap();
    let rejected = test.calls.last().unwrap();
    assert!(!rejected.deployment && rejected.callback.is_none());
    assert!(rejected.auth.is_empty());
    assert_eq!(rejected.inputs.auth_entries, supplied);
    assert_eq!(*test.tracker.entries.borrow(), supplied);
    assert_eq!(
        rejected.outcome,
        ScVal::Error(ScError::Context(ScErrorCode::InvalidAction))
    );
    // Same probe and arguments, but recording auth bypasses __check_auth.
    test.h.switch_to_recording_auth(true).unwrap();
    test.h
        .call(
            object(&test.h, &probe).unwrap(),
            Symbol::try_from_val(&test.h, &"protected").unwrap(),
            values(&test.h, &args).unwrap(),
        )
        .unwrap();
    assert!(callback_resources(&test.h, &test.current, &probe, &args).is_err());
}
