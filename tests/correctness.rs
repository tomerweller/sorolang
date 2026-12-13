use soroban_sdk::{
    Address, Env, Error, IntoVal, Symbol, TryFromVal, Val,
    testutils::{Address as _, EnvTestConfig},
    xdr::{self, LedgerEntryData, ScVal},
};

fn env() -> Env {
    let mut e = Env::default();
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    assert_eq!(e.to_ledger_snapshot().protocol_version, 30);
    e
}

fn paired(name: &str) -> [Vec<u8>; 2] {
    let src = std::fs::read_to_string(format!("target/generated/{name}/pair.soro")).unwrap();
    [
        soro::compile(&src).unwrap(),
        std::fs::read(format!("target/generated/wasm/{name}.wasm")).unwrap(),
    ]
}

fn parallel(n: usize, run: impl Fn(usize) + Sync) {
    std::thread::scope(|s| {
        for worker in 0..16 {
            let run = &run;
            s.spawn(move || {
                for i in (worker..n).step_by(16) {
                    run(i);
                }
            });
        }
    });
}

fn invoke<T: IntoVal<Env, Val> + TryFromVal<Env, Val> + Copy>(
    e: &Env,
    id: &Address,
    name: &str,
    a: T,
    b: T,
) -> Result<T, Error> {
    match e.try_invoke_contract::<T, Error>(id, &Symbol::new(e, name), (a, b).into_val(e)) {
        Ok(Ok(v)) => Ok(v),
        Err(Ok(err)) => Err(err),
        _ => panic!("invalid ABI: {name}"),
    }
}

#[test]
#[ignore = "requires correctness/generate.py"]
fn generated_programs() {
    parallel(100, |batch| {
        let modules = paired(&format!("batch{batch}"));
        let e = env();
        let ids = modules.map(|m| e.register(m.as_slice(), ()));
        for i in 0..100 {
            let seed = batch * 100 + i;
            for (a, b) in [(0, 1), (17, 91), (u32::MAX - 1, u32::MAX), (9, 2)] {
                let [s, r] = ids
                    .each_ref()
                    .map(|id| invoke(&e, id, &format!("p{i}"), a, b));
                assert_eq!(s, r, "seed {seed} ({a},{b})");
            }
        }
    });
}

fn sample(mut n: u64) -> i128 {
    n = n.wrapping_mul(0x9e3779b97f4a7c15);
    n = (n ^ (n >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    n = (n ^ (n >> 27)).wrapping_mul(0x94d049bb133111eb);
    ((n as i128) << 64) | (n ^ (n >> 31)) as i128
}

#[test]
#[ignore = "million generated cases"]
fn primitives() {
    let modules = paired("primitives");
    let edges = [
        0,
        1,
        -1,
        i128::MIN,
        i128::MAX,
        i128::MIN + 1,
        i128::MAX - 1,
        (1 << 55) - 1,
        1 << 55,
        -(1 << 55),
        -(1 << 55) - 1,
        1 << 56,
        1 << 63,
        1 << 64,
        1 << 31,
        u32::MAX as i128,
    ];
    parallel(1000, |batch| {
        let e = env();
        let ids = modules.each_ref().map(|m| e.register(m.as_slice(), ()));
        for j in 0..1000 {
            let seed = batch * 1000 + j;
            let k = seed / 8;
            let a = if k < 256 {
                edges[k / 16]
            } else {
                sample(k as u64)
            };
            let b = if k < 256 || k % 2 == 0 {
                edges[k % 16]
            } else {
                sample(k as u64 + 1)
            };
            macro_rules! check {
                ($ty:ty) => {{
                    let (a, b) = (a as $ty, b as $ty);
                    let (op, expected) = match seed % 4 {
                        0 => ("add", a.checked_add(b)),
                        1 => ("sub", a.checked_sub(b)),
                        2 => ("mul", a.checked_mul(b)),
                        _ => ("div", a.checked_div(b)),
                    };
                    let name = format!("{op}{}", stringify!($ty));
                    let [s, r] = ids.each_ref().map(|id| invoke(&e, id, &name, a, b));
                    assert_eq!(s, r, "seed {seed} {name}({a},{b})");
                    assert_eq!(s.ok(), expected, "seed {seed}");
                }};
            }
            if seed % 8 < 4 {
                check!(u32);
            } else {
                check!(i128);
            }
        }
    });
}

#[derive(Debug, PartialEq)]
struct Trace {
    result: Result<ScVal, xdr::ScError>,
    ledger: Vec<(xdr::LedgerKey, xdr::LedgerEntry, Option<u32>)>,
    auth: Vec<Vec<(xdr::ScAddress, xdr::SorobanAuthorizedInvocation)>>,
    events: Vec<(xdr::ContractEvent, bool)>,
}

fn trace(e: &Env, id: &Address, name: &str, args: soroban_sdk::Vec<Val>) -> Trace {
    let before = e.to_snapshot().auth.0.len();
    let result = match e.try_invoke_contract::<Val, Error>(id, &Symbol::new(e, name), args) {
        Ok(Ok(v)) => Ok(ScVal::try_from_val(e, &v).unwrap()),
        Err(Ok(err)) => Err(err.try_into().unwrap()),
        _ => panic!("invalid outcome"),
    };
    let snapshot = e.to_snapshot();
    let ledger = snapshot
        .ledger
        .ledger_entries
        .into_iter()
        .map(|(k, (mut v, ttl))| {
            // The two implementations have different code hashes, including in the instance.
            let mut key = *k;
            if let xdr::LedgerKey::ContractCode(c) = &mut key {
                c.hash = [0; 32].into();
            }
            match &mut v.data {
                LedgerEntryData::ContractCode(c) => {
                    c.hash = [0; 32].into();
                    c.code = Default::default();
                    c.ext = xdr::ContractCodeEntryExt::V0;
                }
                LedgerEntryData::ContractData(d) => {
                    if let ScVal::ContractInstance(i) = &mut d.val {
                        i.executable = xdr::ContractExecutable::Wasm([0; 32].into());
                    }
                }
                _ => {}
            }
            (key, *v, ttl)
        })
        .collect();
    let events = e.host().get_events().unwrap().0.into_iter().filter_map(|h| {
        let xdr::ContractEventBody::V0(body) = &h.event.body;
        if h.event.type_ == xdr::ContractEventType::Diagnostic &&
            !matches!(body.topics.first(),Some(ScVal::Symbol(s)) if s.to_string()=="fn_call" || s.to_string()=="fn_return") {
            return None;
        }
        Some((h.event,h.failed_call))
    }).collect();
    Trace {
        result,
        ledger,
        auth: snapshot.auth.0.into_iter().skip(before).collect(),
        events,
    }
}

#[test]
#[ignore = "requires pinned auth.wasm"]
fn stateful() {
    let modules = [
        soro::compile(include_str!("../examples/tallies.soro")).unwrap(),
        std::fs::read("target/reference/auth.wasm").unwrap(),
    ];
    parallel(100_000, |seed| {
        let pair = modules.each_ref().map(|m| {
            let e = env();
            e.host().enable_debug().unwrap();
            e.mock_all_auths();
            let id = e.register(m.as_slice(), ());
            let users = [Address::generate(&e), Address::generate(&e)];
            (e, id, users)
        });
        let mut model = [0u32; 2];
        let mut previous = None;
        for (step, (index, n)) in [
            (0, seed as u32 + 1),
            (1, sample(seed as u64) as u32),
            (0, u32::MAX),
            (seed % 2, 7),
        ]
        .into_iter()
        .enumerate()
        {
            let [s, r] = pair
                .each_ref()
                .map(|(e, id, users)| trace(e, id, "increment", (&users[index], n).into_val(e)));
            assert_eq!(s, r, "seed {seed} step {step}");
            assert!(!s.events.is_empty() && !s.auth.is_empty());
            if let Some(next) = model[index].checked_add(n) {
                assert_eq!(s.result, Ok(ScVal::U32(next)));
                model[index] = next;
            } else {
                assert!(s.result.is_err());
                assert_eq!(previous.as_ref(), Some(&s.ledger));
            }
            previous = Some(s.ledger);
        }
    });
}
