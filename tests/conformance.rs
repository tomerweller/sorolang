//! Run the same vectors against emitted WASM and, when requested, pinned Rust WASM.
use soroban_sdk::xdr::ToXdr;
use soroban_sdk::{
    Address, BytesN, Env, Error, IntoVal, String as Text, Symbol, Val, Vec,
    auth::{Context, ContractContext},
    contracttype,
    testutils::{
        Address as _, Events as _, Ledger as _,
        storage::{Instance as _, Persistent as _, Temporary as _},
    },
    token,
};
use std::string::String;

#[path = "support/benchmark.rs"]
mod benchmark;

fn auth_log(e: &Env) -> String {
    use soroban_sdk::testutils::{AuthorizedFunction, AuthorizedInvocation};
    fn node(e: &Env, inv: AuthorizedInvocation) -> String {
        let AuthorizedFunction::Contract((id, name, args)) = inv.function else {
            panic!("unexpected deployment auth")
        };
        let children = inv
            .sub_invocations
            .into_iter()
            .map(|v| node(e, v))
            .collect::<std::vec::Vec<_>>();
        format!("{id:?}:{name:?}:{:?}:{children:?}", args.to_xdr(e))
    }
    e.auths()
        .into_iter()
        .map(|(id, inv)| format!("{id:?}:{}", node(e, inv)))
        .collect()
}

fn wasm(case: &str, rust: bool) -> std::vec::Vec<u8> {
    if rust {
        return std::fs::read(format!("target/reference/{case}.wasm")).unwrap();
    }
    let name = match case {
        "increment" => "counter",
        "atomic_swap" => "sdk_swap",
        "token" => "reference_token",
        _ => case,
    };
    let folder = match name {
        "sdk_swap" => "atomic_swap",
        "contract_a" | "contract_b" => "cross_contract",
        "contract" => "deployer",
        "old_contract" | "new_contract" => "upgrade",
        _ => name,
    };
    let src =
        std::fs::read_to_string(format!("examples/soroban-examples/{folder}/{name}.soro")).unwrap();
    let bytes = soro::compile(&src).unwrap();
    if std::env::var_os("SORO_DIFFERENTIAL").is_some() {
        let reference = wasm(case, true);
        benchmark::artifact(case, &bytes, &reference);
        let limit = reference.len();
        if matches!(case, "events" | "token") {
            let spec = |module: &[u8]| {
                use soroban_env_host::xdr::{Limited, Limits, ReadXdr, ScSpecEntry};
                let mut entries = std::vec::Vec::new();
                for section in wasmparser::Parser::new(0).parse_all(module) {
                    if let wasmparser::Payload::CustomSection(s) = section.unwrap()
                        && s.name() == "contractspecv0"
                    {
                        let mut data = s.data();
                        while !data.is_empty() {
                            let entry =
                                ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none()))
                                    .unwrap();
                            if case == "events" || matches!(entry, ScSpecEntry::EventV0(_)) {
                                entries.push(entry);
                            }
                        }
                    }
                }
                entries.sort();
                entries
            };
            let expected = spec(&reference);
            assert!(!expected.is_empty());
            assert_eq!(spec(&bytes), expected);
        }
        assert!(
            bytes.len() <= limit,
            "{case}: {} bytes exceeds optimized Rust {limit}",
            bytes.len()
        );
    }
    bytes
}

macro_rules! invoke{
    ($e:expr,$id:expr,$name:expr,$t:ty $(,$arg:expr)*)=>{
        $e.invoke_contract::<$t>(&$id,&Symbol::new(&$e,$name),soroban_sdk::vec![&$e,$(($arg).into_val(&$e)),*])
    };
}
#[path = "../src/test_runner/meter/resources.rs"]
mod resources;

fn meter(e: &Env, id: &Address, case: &str, op: &str, rust: bool, size: usize) {
    use soroban_sdk::xdr::{ContractExecutable, LedgerEntryData, ScAddress, ScVal};
    let values = resources::costs(&e.cost_estimate().resources());
    let budget = e.host().budget_cloned();
    assert!(!budget.shadow_cpu_limit_exceeded().unwrap());
    assert!(!budget.shadow_mem_limit_exceeded().unwrap());
    // Read the invoked instance, independently of the bytes loaded for the size comparison.
    let address: ScAddress = id.into();
    let implementation = e
        .to_ledger_snapshot()
        .ledger_entries
        .iter()
        .find_map(|(_, (entry, _))| {
            if let LedgerEntryData::ContractData(data) = &entry.data
                && data.contract == address
                && data.key == ScVal::LedgerKeyContractInstance
                && let ScVal::ContractInstance(instance) = &data.val
                && let ContractExecutable::Wasm(hash) = &instance.executable
            {
                return Some(hash.to_string());
            }
            None
        })
        .expect("missing metered WASM instance");
    benchmark::record(
        "measurement",
        serde_json::json!({
            "case": case, "operation": op, "rust": rust, "bytes": size,
            "implementation": implementation, "costs": values,
        }),
    );
}

#[contracttype]
#[derive(Clone)]
enum TimeBoundKind {
    Before,
    After,
}
#[contracttype]
#[derive(Clone)]
struct TimeBound {
    kind: TimeBoundKind,
    timestamp: u64,
}
#[contracttype]
#[derive(Clone)]
struct SwapSpec {
    address: Address,
    amount: i128,
    min_recv: i128,
}
#[contracttype]
#[derive(Clone)]
struct AccSignature {
    public_key: BytesN<32>,
    signature: BytesN<64>,
}

fn contract_state(e: &Env, id: &Address) -> String {
    let logs = format!("{:?} {}", e.events().all().events(), auth_log(e));
    let storage = e.as_contract(id, || {
        format!(
            "{:?} {:?} {:?}",
            e.storage().instance().all().to_xdr(e),
            e.storage().persistent().all().to_xdr(e),
            e.storage().temporary().all().to_xdr(e)
        )
    });
    format!("{logs} {storage}")
}

fn basic(case: &str, rust: bool) -> String {
    let e = Env::default();
    e.mock_all_auths();
    let bytes = wasm(case, rust);
    let id = e.register(bytes.as_slice(), ());
    let user = Address::generate(&e);
    let mut results = std::vec![];
    match case {
        "increment" | "errors" | "events" => {
            for _ in 0..6 {
                let value = e.try_invoke_contract::<u32, Error>(
                    &id,
                    &Symbol::new(&e, "increment"),
                    soroban_sdk::vec![&e],
                );
                results.push(format!("{value:?}"));
            }
            if case == "errors" {
                assert!(results[5].contains("Contract"));
            } else {
                assert_eq!(results[5], "Ok(Ok(6))")
            }
        }
        "hello_world" => {
            let v = invoke!(e, id, "hello", Vec<Text>, Text::from_str(&e, "Stellar"));
            assert_eq!(v.len(), 2);
            results.push(format!("{v:?}"));
        }
        "auth" => {
            for v in [1u32, 3, 0] {
                results.push(invoke!(e, id, "increment", u32, &user, v).to_string())
            }
            assert_eq!(results, ["1", "4", "4"]);
        }
        "custom_types" => {
            for v in [1u32, 3, 0] {
                results.push(invoke!(e, id, "increment", u32, v).to_string())
            }
            results.push(format!(
                "{:?}",
                invoke!(e,id,"get_state",soroban_sdk::Map<Symbol,u32>)
            ));
        }
        "ttl" => {
            for op in [
                "setup",
                "extend_persistent",
                "extend_instance",
                "extend_temporary",
            ] {
                invoke!(e, id, op, ());
            }
            // The storage probe below replaces the last invocation's meter.
            meter(&e, &id, case, "extend_temporary", rust, bytes.len());
            let k = (Symbol::new(&e, "MyKey"),);
            results.push(e.as_contract(&id, || {
                format!(
                    "{:?}",
                    (
                        e.storage().instance().get_ttl(),
                        e.storage().persistent().get_ttl(&k),
                        e.storage().temporary().get_ttl(&k)
                    )
                )
            }));
        }
        "contract_b" => {
            let other = e.register(wasm("contract_a", rust).as_slice(), ());
            assert_eq!(invoke!(e, id, "add_with", u32, &other, 17u32, 25u32), 42);
        }
        _ => unreachable!(),
    }
    if case != "ttl" {
        meter(&e, &id, case, "last", rust, bytes.len());
    }
    format!("{results:?} {}", contract_state(&e, &id))
}

fn trading(case: &str, rust: bool) -> String {
    let e = Env::default();
    if case == "atomic_multiswap" {
        e.mock_all_auths_allowing_non_root_auth()
    } else {
        e.mock_all_auths()
    }
    let admin = Address::generate(&e);
    let a = Address::generate(&e);
    let b = Address::generate(&e);
    let mut x = e
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    let mut y = e
        .register_stellar_asset_contract_v2(admin.clone())
        .address();
    if x > y {
        std::mem::swap(&mut x, &mut y)
    }
    let tx = token::StellarAssetClient::new(&e, &x);
    let ty = token::StellarAssetClient::new(&e, &y);
    tx.mint(&a, &10000);
    ty.mint(&b, &10000);
    let bytes = wasm(case, rust);
    let mut values;
    match case {
        "atomic_swap" | "atomic_multiswap" => {
            let market = e.register(wasm("atomic_swap", rust).as_slice(), ());
            if case == "atomic_swap" {
                invoke!(
                    e,
                    market,
                    "swap",
                    (),
                    &a,
                    &b,
                    &x,
                    &y,
                    1000i128,
                    4500i128,
                    5000i128,
                    950i128
                );
                meter(&e, &market, case, "swap", rust, bytes.len());
            } else {
                let id = e.register(bytes.as_slice(), ());
                let asks = soroban_sdk::vec![
                    &e,
                    SwapSpec {
                        address: a.clone(),
                        amount: 1000,
                        min_recv: 4500
                    }
                ];
                let bids = soroban_sdk::vec![
                    &e,
                    SwapSpec {
                        address: b.clone(),
                        amount: 11000,
                        min_recv: 900
                    },
                    SwapSpec {
                        address: b.clone(),
                        amount: 5000,
                        min_recv: 950
                    }
                ];
                invoke!(e, id, "multi_swap", (), &market, &x, &y, asks, bids);
                meter(&e, &id, case, "multi_swap", rust, bytes.len());
            }
            values = format!("{:?} {}", e.events().all().events(), auth_log(&e));
            assert_eq!((tx.balance(&b), ty.balance(&a)), (950, 4500));
        }
        "timelock" => {
            let id = e.register(bytes.as_slice(), ());
            invoke!(
                e,
                id,
                "deposit",
                (),
                &a,
                &x,
                100i128,
                soroban_sdk::vec![&e, b.clone()],
                TimeBound {
                    kind: TimeBoundKind::After,
                    timestamp: 100
                }
            );
            meter(&e, &id, case, "deposit", rust, bytes.len());
            let early = e.try_invoke_contract::<(), Error>(
                &id,
                &Symbol::new(&e, "claim"),
                (&b,).into_val(&e),
            );
            assert!(early.is_err());
            e.ledger().set_timestamp(100);
            invoke!(e, id, "claim", (), &b);
            meter(&e, &id, case, "claim", rust, bytes.len());
            let late = e.try_invoke_contract::<(), Error>(
                &id,
                &Symbol::new(&e, "claim"),
                (&b,).into_val(&e),
            );
            assert!(late.is_err());
            assert_eq!(tx.balance(&b), 100);
            values = format!("{early:?} {late:?} {}", contract_state(&e, &id));
        }
        "liquidity_pool" => {
            let id = e.register(bytes.as_slice(), (&x, &y));
            ty.mint(&a, &10000);
            invoke!(e, id, "deposit", (), &a, 1000i128, 0i128, 2000i128, 0i128);
            meter(&e, &id, case, "deposit", rust, bytes.len());
            assert_eq!(invoke!(e, id, "balance_shares", i128, &a), 1414);
            invoke!(e, id, "swap", (), &a, true, 10i128, 100i128);
            meter(&e, &id, case, "swap", rust, bytes.len());
            let got = invoke!(e, id, "withdraw", (i128, i128), &a, 500i128, 0i128, 0i128);
            meter(&e, &id, case, "withdraw", rust, bytes.len());
            values = format!(
                "{got:?} {:?} {}",
                invoke!(e, id, "get_rsrvs", (i128, i128)),
                contract_state(&e, &id)
            );
        }
        "token" => {
            let id = e.register(
                bytes.as_slice(),
                (
                    &admin,
                    7u32,
                    Text::from_str(&e, "Soro Dollar"),
                    Text::from_str(&e, "SRD"),
                ),
            );
            let client = token::TokenClient::new(&e, &id);
            invoke!(e, id, "mint", (), &a, 200i128);
            meter(&e, &id, case, "mint", rust, bytes.len());
            client.transfer(&a, &b, &50);
            meter(&e, &id, case, "transfer", rust, bytes.len());
            client.approve(&a, &b, &30, &100);
            meter(&e, &id, case, "approve", rust, bytes.len());
            client.burn(&a, &10);
            meter(&e, &id, case, "burn", rust, bytes.len());
            client.burn_from(&b, &a, &5);
            client.transfer_from(&b, &a, &b, &15);
            values = format!(
                "{:?}",
                (
                    client.allowance(&a, &b),
                    client.balance(&a),
                    client.balance(&b)
                )
            );
            meter(&e, &id, case, "balance", rust, bytes.len());
            assert_eq!(values, "(10, 120, 65)");
            values = format!("{values} {}", contract_state(&e, &id));
        }
        _ => unreachable!(),
    }
    format!(
        "{values} {:?}",
        (
            tx.balance(&a),
            ty.balance(&a),
            tx.balance(&b),
            ty.balance(&b)
        )
    )
}

fn lifecycle(case: &str, rust: bool) -> String {
    let e = Env::default();
    e.mock_all_auths();
    let admin = Address::generate(&e);
    let bytes = wasm(case, rust);
    if case == "account" {
        use ed25519_dalek::{Signer, SigningKey};
        let key = SigningKey::from_bytes(&[7; 32]);
        let public_key = BytesN::from_array(&e, &key.verifying_key().to_bytes());
        let second = BytesN::from_array(
            &e,
            &SigningKey::from_bytes(&[9; 32]).verifying_key().to_bytes(),
        );
        let id = e.register(
            bytes.as_slice(),
            (soroban_sdk::vec![&e, public_key.clone(), second],),
        );
        let payload = BytesN::from_array(&e, &[8; 32]);
        let signature = BytesN::from_array(&e, &key.sign(&payload.to_array()).to_bytes());
        let sigs = soroban_sdk::vec![
            &e,
            AccSignature {
                public_key,
                signature
            }
        ];
        invoke!(e, id, "add_limit", (), &admin, 100i128);
        let ctx = Context::Contract(ContractContext {
            contract: admin,
            fn_name: Symbol::new(&e, "transfer"),
            args: ((), (), 60i128).into_val(&e),
        });
        e.try_invoke_contract_check_auth::<Error>(
            &id,
            &payload,
            sigs.clone().into_val(&e),
            &soroban_sdk::vec![&e, ctx.clone()],
        )
        .unwrap();
        let denied = e.try_invoke_contract_check_auth::<Error>(
            &id,
            &payload,
            sigs.into_val(&e),
            &soroban_sdk::vec![&e, ctx.clone(), ctx],
        );
        assert!(denied.is_err());
        return format!("{denied:?} {}", contract_state(&e, &id));
    }
    let id = e.register(bytes.as_slice(), (&admin,));
    if case == "deployer" {
        let hash = e
            .deployer()
            .upload_contract_wasm(wasm("contract", rust).as_slice());
        let args: Vec<Val> = (42u32,).into_val(&e);
        let child = invoke!(
            e,
            id,
            "deploy",
            Address,
            hash,
            BytesN::from_array(&e, &[2; 32]),
            args
        );
        assert_eq!(invoke!(e, child, "value", u32), 42);
        format!(
            "{:?} {} {}",
            child.clone().to_xdr(&e),
            contract_state(&e, &id),
            contract_state(&e, &child)
        )
    } else {
        assert_eq!(invoke!(e, id, "version", u32), 1);
        let hash = e
            .deployer()
            .upload_contract_wasm(wasm("new_contract", rust).as_slice());
        invoke!(e, id, "upgrade", (), hash);
        invoke!(e, id, "handle_upgrade", ());
        assert_eq!(invoke!(e, id, "version", u32), 2);
        assert_eq!(invoke!(e, id, "new_v2_fn", u32), 1010101);
        contract_state(&e, &id)
    }
}

macro_rules! cases {
    ($run:ident:$($case:ident),+)=>{$(
        #[test] fn $case(){
            let result=$run(stringify!($case),false);
            if std::env::var_os("SORO_DIFFERENTIAL").is_some(){
                assert_eq!(result,$run(stringify!($case),true));
            }
        }
    )+}
}
cases!(basic:hello_world,increment,auth,custom_types,errors,events,ttl,contract_b);
cases!(trading:token,atomic_swap,atomic_multiswap,timelock,liquidity_pool);
cases!(lifecycle:deployer,old_contract,account);
