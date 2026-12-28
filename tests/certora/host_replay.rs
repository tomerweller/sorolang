//! Cross-check the linked rule using the same bytes and real constructors.
use soroban_env_host::{Env, EnvBase, Host, xdr::*};
use std::collections::BTreeMap;

fn account(n: u8) -> AccountId {
    AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([n; 32])))
}
fn amount(n: u64) -> ScVal {
    ScVal::I128(Int128Parts { hi: 0, lo: n })
}
fn symbol(s: &str) -> ScVal {
    ScVal::Symbol(s.try_into().unwrap())
}

fn deploy(h: &Host, wasm: &[u8], salt: u8, args: Vec<ScVal>) -> ScAddress {
    let hash = h
        .upload_wasm(h.bytes_new_from_slice(wasm).unwrap())
        .unwrap();
    let mut bytes = [0; 32];
    h.bytes_copy_to_slice(hash, 0.into(), &mut bytes).unwrap();
    let create = HostFunction::CreateContractV2(CreateContractArgsV2 {
        contract_id_preimage: ContractIdPreimage::Address(ContractIdPreimageFromAddress {
            address: ScAddress::Account(account(9)),
            salt: Uint256([salt; 32]),
        }),
        executable: ContractExecutable::Wasm(Hash(bytes)),
        constructor_args: args.try_into().unwrap(),
    });
    let ScVal::Address(id) = h.invoke_function(create).unwrap() else {
        panic!("deployment")
    };
    id
}

pub(super) fn host_replay(swap: &[u8], token: &[u8], late: &[u8], child: &[u8]) {
    for (case, caller, second, error) in [
        ("refund", swap, token, 0),
        ("exact", swap, token, 0),
        ("short", swap, token, 100),
        ("late", late, token, 2),
        ("child", swap, child, 103),
    ] {
        let h = Host::test_host_with_recording_footprint();
        h.with_mut_ledger_info(|li| {
            assert_eq!(li.protocol_version, 30);
            li.sequence_number = 100;
            li.min_persistent_entry_ttl = 2;
            li.max_entry_ttl = 600000;
        })
        .unwrap();
        h.set_source_account(account(9)).unwrap();
        h.switch_to_recording_auth(false).unwrap();
        let escrow = deploy(&h, caller, 1, vec![]);
        let sellers = [1, 2].map(|i| ScVal::Address(ScAddress::Account(account(i))));
        let offers = [1000, 5001];
        let dues = if case == "exact" { offers } else { [950, 4500] };
        let assets = [0, 1].map(|i| {
            let funds = offers[i] - u64::from(case == "short" && i == 1);
            deploy(
                &h,
                if i == 0 { token } else { second },
                2 + i as u8,
                vec![
                    ScVal::String(ScString("Token".try_into().unwrap())),
                    ScVal::String(ScString("TOK".try_into().unwrap())),
                    sellers[i].clone(),
                    amount(funds),
                ],
            )
        });
        let snapshot = || {
            h.get_stored_entries()
                .unwrap()
                .into_iter()
                .filter_map(|(k, v)| {
                    let (entry, ttl) = v?;
                    let LedgerEntryData::ContractData(data) = &entry.data else {
                        return None;
                    };
                    // Recording authorization also creates account nonces. Compare
                    // all data owned by the three deployed contracts.
                    if !matches!(data.contract, ScAddress::Contract(_)) {
                        return None;
                    }
                    Some((k, (data.val.clone(), ttl)))
                })
                .collect::<BTreeMap<_, _>>()
        };
        let mut expected = snapshot();
        let events = || {
            h.get_contract_events()
                .unwrap()
                .0
                .into_iter()
                .filter(|e| !e.failed_call && e.event.type_ == ContractEventType::Contract)
                .map(|e| {
                    let ContractEventBody::V0(body) = e.event.body;
                    (
                        ScAddress::Contract(e.event.contract_id.unwrap()),
                        body.topics.to_vec(),
                        body.data,
                    )
                })
                .collect::<Vec<_>>()
        };
        let mut emitted = events();
        let result = h.invoke_function(HostFunction::InvokeContract(InvokeContractArgs {
            contract_address: escrow.clone(),
            function_name: "swap".try_into().unwrap(),
            args: vec![
                sellers[0].clone(),
                sellers[1].clone(),
                ScVal::Address(assets[0].clone()),
                ScVal::Address(assets[1].clone()),
                amount(offers[0]),
                amount(dues[1]),
                amount(offers[1]),
                amount(dues[0]),
            ]
            .try_into()
            .unwrap(),
        }));
        if error != 0 {
            assert_eq!(
                result.unwrap_err().error,
                soroban_env_host::Error::from_contract_error(error),
                "{case}"
            );
        } else {
            assert_eq!(result.unwrap(), ScVal::Void);
            for i in 0..2 {
                let seller = &sellers[i];
                let buyer = &sellers[1 - i];
                let pool = &ScVal::Address(escrow.clone());
                let refund = offers[i] - dues[i];
                for (who, value, ttl) in [
                    (seller, refund, 518400),
                    (buyer, dues[i], 1),
                    (pool, 0, 518400),
                ] {
                    let key = LedgerKey::ContractData(LedgerKeyContractData {
                        contract: assets[i].clone(),
                        durability: ContractDataDurability::Persistent,
                        key: ScVal::Vec(Some(
                            vec![symbol("Balance"), who.clone()].try_into().unwrap(),
                        )),
                    });
                    let old = expected.insert(key.into(), (amount(value), Some(100 + ttl)));
                    assert_eq!(old, (who == seller).then(|| (amount(offers[i]), Some(101))));
                }
                for (from, to, n) in [
                    (seller, pool, offers[i]),
                    (pool, buyer, dues[i]),
                    (pool, seller, refund),
                ] {
                    emitted.push((
                        assets[i].clone(),
                        vec![symbol("transfer"), from.clone(), to.clone()],
                        amount(n),
                    ));
                }
            }
        }
        assert_eq!(events(), emitted, "{case}");
        assert_eq!(snapshot(), expected, "{case}");
        println!("host replay {case}: ok");
    }
}
