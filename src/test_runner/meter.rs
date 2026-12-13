//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
use super::*;

pub(super) struct Call {
    pub implementation: Hash,
    pub name: String,
    pub args: Vec<ScVal>,
    pub events: Vec<ScVal>,
    pub outcome: ScVal,
    pub cpu: i64,
}

pub(super) fn implementation(h: &Host, id: &ContractId) -> Result<Option<Hash>> {
    let key = LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(id.clone()),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    });
    // A ledger lookup would itself restore an expired instance, changing
    // the measured footprint. Inspect the host's snapshot instead.
    if let Some((entry, _)) = h
        .get_stored_entries()
        .map_err(err)?
        .into_iter()
        .find_map(|(k, entry)| if *k == key { entry } else { None })
        && let LedgerEntryData::ContractData(data) = &entry.data
        && let ScVal::ContractInstance(instance) = &data.val
        && let ContractExecutable::Wasm(hash) = &instance.executable
    {
        return Ok(Some(hash.clone()));
    }
    Ok(None)
}

fn measure(
    wasm: &[u8],
    root: &Path,
    protocol: u32,
    case: &str,
    schema: &syntax::Contract,
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut test = Test {
        schema,
        calls: vec![],
        h: fresh()?,
        protocol,
        root,
        wasm,
        current: contract([0xff; 32]),
        vars: BTreeMap::new(),
        mocks: BTreeMap::new(),
        deployed: false,
        events: vec![],
    };
    if case == "import_ark_bn254" {
        // The SDK fixture exceeds the default per-invocation budget.
        // Meter both sides without a ceiling, as in its upstream test.
        test.h.set_invocation_resource_limits(None).map_err(err)?;
    }
    for check in checks {
        // Optimized SDK logging is compiled out. The SDK token only
        // exposes allowance(), not the test's raw storage accessor.
        if check.op == "assert"
            && check.args[0].op == "=="
            && matches!(
                (case, check.args[0].args[0].op.as_str()),
                ("logging", "@env::logs") | ("token", "@get_allowance")
            )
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
            for (name, fixture, checks) in tests {
                if (*inventory != "amm" && !name.trim_matches('"').starts_with(&prefix))
                    || fixture.is_some()
                {
                    continue;
                }
                work.push((case_idx, name, checks));
            }
            if *inventory == "amm" {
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
                        if inventories == ["amm"] {
                            assert_eq!(x.events, y.events, "{case} {name} #{i} {}", x.name);
                        }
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
