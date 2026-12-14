//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
use super::*;

pub(super) type Storage = BTreeMap<LedgerKey, (ScVal, Option<u32>)>;

pub(super) struct Snapshot {
    pub implementation: Option<Hash>,
    pub storage: Storage,
}

pub(super) struct Call {
    pub id: ContractId,
    pub before: Storage,
    pub success: bool,
    pub ledger: u32,
    pub memory: i64,
    pub upgrade: Option<Hash>,
    pub implementation: Option<Hash>,
    pub name: String,
    pub args: Vec<ScVal>,
    pub events: Vec<ScVal>,
    pub storage: Storage,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    pub outcome: ScVal,
    pub cpu: i64,
}

// Inspect the snapshot, not get_ledger_entry: a ledger read could restore
// expired state. Include child contracts and keep upgraded code hashes intact.
pub(super) fn snapshot(h: &Host, id: &ContractId) -> Result<Snapshot> {
    let mut data = BTreeMap::new();
    let mut implementation = None;
    let sequence: u32 = h.get_ledger_sequence().map_err(err)?.into();
    for (key, entry) in h.get_stored_entries().map_err(err)? {
        let Some((entry, ttl)) = entry else { continue };
        let LedgerEntryData::ContractData(d) = &entry.data else {
            continue;
        };
        if d.durability == ContractDataDurability::Temporary
            && ttl.is_some_and(|end| end < sequence)
        {
            continue;
        }
        let mut value = d.val.clone();
        if d.contract == ScAddress::Contract(id.clone())
            && let ScVal::ContractInstance(instance) = &mut value
            && let ContractExecutable::Wasm(hash) = &instance.executable
        {
            implementation = Some(hash.clone());
            instance.executable = ContractExecutable::Wasm([0; 32].into());
        }
        data.insert((*key).clone(), (value, ttl));
    }
    Ok(Snapshot {
        implementation,
        storage: data,
    })
}

#[cfg(test)]
fn measure(
    wasm: &[u8],
    root: &Path,
    protocol: u32,
    case: &str,
    schema: &syntax::Contract,
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut test = Test::new(wasm, schema, root, protocol)?;
    test.paired_meter = true;
    if case == "import_ark_bn254" {
        // The SDK fixture exceeds the default per-invocation budget.
        // Meter both sides without a ceiling, as in its upstream test.
        test.h.set_invocation_resource_limits(None).map_err(err)?;
    }
    for check in checks {
        // Optimized SDK logging is compiled out.
        if check.op == "assert"
            && check.args[0].op == "=="
            && case == "logging"
            && check.args[0].args[0].op == "@env::logs"
        {
            continue;
        }
        test.step(check)?;
    }
    test.verify_mocks()?;
    Ok(test.calls)
}

#[test]
#[ignore = "requires optimized WASMs from conformance/replay.py"]
fn paired_invocations() {
    compare(&["oz", "stellar"], true);
}

#[test]
#[ignore = "requires pinned AMM WASMs from conformance/amm.py"]
fn amm_invocations() {
    compare(&["amm"], false);
}

#[test]
#[ignore = "requires conformance/protocols.py"]
fn protocol_invocations() {
    compare(&["protocol"], false);
}

// SDK 20 loads only protocol-20 modules. Keep this test-only target out of
// the public compiler and check every imported host function as usual.
#[test]
#[ignore = "emits WASMs for upstream protocol SDK tests"]
fn protocol_replay_wasms() {
    let dir = Path::new("target/protocol-replay");
    std::fs::create_dir_all(dir).unwrap();
    for line in include_str!("../../conformance/protocol-tests.txt").lines() {
        let mut fields = line.split('\t');
        let case = fields.next().unwrap();
        let path = Path::new("examples").join(fields.next().unwrap());
        let src = std::fs::read_to_string(&path).unwrap();
        let (contract, _) = syntax::parse_suite(&src, path.parent().unwrap()).unwrap();
        let protocol = if case.starts_with("governor_") {
            20
        } else {
            28
        };
        let program =
            compile_contract(contract, protocol).unwrap_or_else(|err| panic!("{case}: {err}"));
        std::fs::write(dir.join(format!("{case}.wasm")), program.wasm).unwrap();
    }
}

#[cfg(test)]
fn compare(inventories: &[&str], enforce_cost: bool) {
    use std::sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    };
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let mut prepared = vec![];
    let mut work = vec![];
    for inventory in inventories {
        let text = std::fs::read_to_string(format!("conformance/{inventory}-tests.txt")).unwrap();
        for line in text.lines().filter(|l| !l.starts_with(' ')) {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [case, file, count] = fields.as_slice() else {
                continue;
            };
            if *count == "dependency" || !case.contains(&filter) {
                continue;
            }
            let path = Path::new("examples").join(file);
            let (src, protocol) = suite_source(&path).unwrap();
            let (mut contract, _) = syntax::parse_suite(&src, path.parent().unwrap()).unwrap();
            let tests = std::mem::take(&mut contract.tests);
            let soro = compile_contract(contract, protocol).unwrap();
            let rust = std::fs::read(format!("target/reference/matched/{case}/reference.wasm"))
                .unwrap_or_else(|e| panic!("{case}: missing reference WASM: {e}"));
            let case_idx = prepared.len();
            let prefix = format!("{case}::");
            prepared.push((
                (*case).to_string(),
                path.parent().unwrap().to_path_buf(),
                protocol,
                soro,
                rust,
            ));
            let start = work.len();
            for syntax::TestCase {
                name,
                fixture,
                checks,
                params,
            } in tests
            {
                let label = name.trim_matches('"');
                if label.starts_with("local::")
                    || (enforce_cost && !label.starts_with(&prefix))
                    || fixture.is_some()
                    || !params.is_empty()
                {
                    continue;
                }
                work.push((case_idx, name, checks));
            }
            if !enforce_cost {
                assert!(work.len() > start, "{case}: no paired tests");
            }
        }
    }
    let workers = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(16)
        .min(work.len().max(1));
    let next = AtomicUsize::new(0);
    let results = Mutex::new(vec![None; work.len()]);
    std::thread::scope(|s| {
        for _ in 0..workers {
            let prepared = &prepared;
            let work = &work;
            let next = &next;
            let results = &results;
            s.spawn(move || {
                loop {
                    let idx = next.fetch_add(1, Ordering::Relaxed);
                    let Some((case_idx, name, checks)) = work.get(idx) else {
                        break;
                    };
                    let (case, root, protocol, soro, rust) = &prepared[*case_idx];
                    let run =
                        |wasm: &[u8]| measure(wasm, root, *protocol, case, &soro.schema, checks);
                    let a = run(&soro.wasm).unwrap_or_else(|e| panic!("{case} {name}: {e}"));
                    let b = run(rust).unwrap_or_else(|e| panic!("SDK {case} {name}: {e}"));
                    assert_eq!(a.len(), b.len());
                    let mut rows = vec![];
                    let mut regressions = vec![];
                    for (i, (x, y)) in a.iter().zip(&b).enumerate() {
                        assert_eq!(x.events, y.events, "{case} {name} #{i} {}", x.name);
                        assert_eq!(x.upgrade, y.upgrade, "{case} {name} #{i} {}", x.name);
                        assert_eq!(x.auth, y.auth, "{case} {name} #{i} {}", x.name);
                        assert_eq!(x.storage, y.storage, "{case} {name} #{i} {}", x.name);
                        assert_eq!(
                            (&x.name, &x.args, &x.outcome),
                            (&y.name, &y.args, &y.outcome),
                            "{case} {name} #{i}"
                        );
                        // After an upgrade both sides can be running the same
                        // fixture. That is not a Rust/Soro comparison.
                        if x.implementation == y.implementation {
                            continue;
                        }
                        let row = format!("{case} {name} #{i} {} {} {}", x.name, x.cpu, y.cpu);
                        if x.cpu > y.cpu {
                            regressions.push(row.clone());
                        }
                        rows.push(row);
                    }
                    results.lock().unwrap()[idx] = Some((rows, regressions));
                }
            });
        }
    });
    let mut regressions = vec![];
    let mut total = 0;
    for slot in results.into_inner().unwrap() {
        let (rows, bad) = slot.unwrap();
        for row in rows {
            println!("PAIRED {row}");
            total += 1;
        }
        regressions.extend(bad);
    }
    println!("Measured {total} calls, {} regressions", regressions.len());
    assert!(total > 0, "no matching calls");
    if enforce_cost {
        assert!(regressions.is_empty(), "{}", regressions.join("\n"));
    }
}
