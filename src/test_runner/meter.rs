//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
use super::*;

pub(super) type Storage = BTreeMap<LedgerKey, (ScVal, Option<u32>)>;

pub(super) struct Snapshot {
    pub implementation: Option<Hash>,
    pub storage: Storage,
}

pub(super) struct Call {
    #[cfg(test)]
    pub resources: Option<soroban_env_host::InvocationResources>,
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
fn constructor_costs_are_not_upload_costs() {
    let src = "contract Sample { instance n: u32 init() { write n = 7 } }";
    let root = Path::new(".");
    let (contract, _) = syntax::parse_suite(src, root).unwrap();
    let p = compile_contract(contract, 30).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
    t.invoke(&t.current.clone(), "__constructor", &[], CallMode::Normal)
        .unwrap();
    let call = &t.calls[0];
    assert!(call.cpu > 0 && call.memory > 0);
    assert_eq!(call.resources.as_ref().unwrap().write_entries, 1);

    let (contract, _) = syntax::parse_suite("contract Legacy { pub fn ping() {} }", root).unwrap();
    let p = compile_contract(contract, 20).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root, 20).unwrap();
    t.invoke(&t.current.clone(), "__constructor", &[], CallMode::Normal)
        .unwrap();
    assert!(t.calls[0].resources.is_none());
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

#[cfg(test)]
fn spec_entries(wasm: &[u8], label: &str, gaps: &mut Vec<String>) -> Vec<ScSpecEntry> {
    let mut entries = vec![];
    let mut exports = vec![];
    for payload in wasmparser::Parser::new(0).parse_all(wasm) {
        let payload = payload.unwrap();
        if let wasmparser::Payload::ExportSection(section) = &payload {
            for export in section.clone() {
                let export = export.unwrap();
                if export.kind == wasmparser::ExternalKind::Func {
                    exports.push(export.name.as_bytes());
                }
            }
        }
        if let wasmparser::Payload::CustomSection(section) = payload
            && section.name() == "contractspecv0"
        {
            let mut data = section.data();
            while !data.is_empty() {
                entries.push(
                    ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap(),
                );
            }
        }
    }
    if entries.is_empty() {
        gaps.push(format!("{label}: empty contract spec"));
    }
    let mut functions = entries
        .iter()
        .filter_map(|entry| match entry {
            ScSpecEntry::FunctionV0(f) => Some(f.name.0.as_slice()),
            _ => None,
        })
        .collect::<Vec<_>>();
    functions.sort();
    exports.sort();
    if exports != functions {
        let names = |names: Vec<&[u8]>| {
            names
                .into_iter()
                .map(|n| String::from_utf8_lossy(n).into_owned())
                .collect::<Vec<_>>()
        };
        gaps.push(format!(
            "{label}: exports disagree with contract spec: {:?} vs {:?}",
            names(exports),
            names(functions)
        ));
    }
    entries.sort();
    entries
}

#[cfg(test)]
fn costs(r: &soroban_env_host::InvocationResources) -> [i64; 16] {
    // SDK mainnet snapshot (2026-07-10), including conservative rent.
    let fee = r.estimate_fees(
        &soroban_env_host::fees::FeeConfiguration {
            fee_per_instruction_increment: 7,
            fee_per_disk_read_entry: 1563,
            fee_per_write_entry: 2500,
            fee_per_disk_read_1kb: 447,
            fee_per_write_1kb: 875,
            fee_per_historical_1kb: 4059,
            fee_per_contract_event_1kb: 5000,
            fee_per_transaction_size_1kb: 406,
        },
        12000,
        1215,
        2430,
    );
    [
        r.instructions,
        r.mem_bytes,
        r.disk_read_entries.into(),
        r.memory_read_entries.into(),
        r.write_entries.into(),
        r.disk_read_bytes.into(),
        r.write_bytes.into(),
        r.contract_events_size_bytes.into(),
        r.persistent_rent_ledger_bytes,
        r.persistent_entry_rent_bumps.into(),
        r.temporary_rent_ledger_bytes,
        r.temporary_entry_rent_bumps.into(),
        fee.total,
        fee.persistent_entry_rent,
        fee.temporary_entry_rent,
        fee.persistent_entry_rent / 12,
    ]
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
    let strict = std::env::var_os("SORO_STRICT_PARITY").is_some();
    let mut prepared = vec![];
    let mut work = vec![];
    let mut gaps = vec![];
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
            if strict {
                let a = spec_entries(&soro.wasm, &format!("{case} Soro"), &mut gaps);
                let b = spec_entries(&rust, &format!("{case} reference"), &mut gaps);
                if a != b {
                    gaps.push(format!("{case}: contract spec mismatch"));
                }
            }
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
            if work.len() == start && (strict || !enforce_cost) {
                gaps.push(format!("{case}: no paired tests"));
            }
        }
    }
    let workers = std::thread::available_parallelism()
        .map_or(4, usize::from)
        .min(
            std::env::var("RUST_TEST_THREADS")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(16)
                .clamp(1, 16),
        )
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
                    let mut missing = vec![];
                    for (i, (x, y)) in a.iter().zip(&b).enumerate() {
                        assert_eq!(x.success, y.success);
                        assert_eq!(x.before, y.before);
                        assert_eq!(x.ledger, y.ledger);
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
                        if x.name == "__constructor" {
                            if !strict {
                                continue;
                            }
                            if x.resources.is_none() || y.resources.is_none() {
                                missing.push(format!("{case} {name} #{i} unmetered constructor"));
                                continue;
                            }
                        } else if x.implementation == y.implementation {
                            if strict {
                                missing.push(format!(
                                    "{case} {name} #{i} {} expected distinct WASMs",
                                    x.name
                                ));
                            }
                            continue;
                        }
                        let mut row = format!("{case} {name} #{i} {} {} {}", x.name, x.cpu, y.cpu);
                        let higher = if strict {
                            let a = costs(x.resources.as_ref().unwrap());
                            let b = costs(y.resources.as_ref().unwrap());
                            row.push_str(&format!(" {a:?} {b:?}"));
                            a.iter().zip(b).any(|(&v, limit)| v > limit)
                        } else {
                            x.cpu > y.cpu
                        };
                        if higher {
                            regressions.push(row.clone());
                        }
                        // Keep method inventory counts independent of setup.
                        rows.push((x.name == "__constructor", row));
                    }
                    results.lock().unwrap()[idx] = Some((rows, regressions, missing));
                }
            });
        }
    });
    let mut regressions = vec![];
    let mut total = 0;
    let mut constructors = 0;
    for slot in results.into_inner().unwrap() {
        let (rows, bad, missing) = slot.unwrap();
        gaps.extend(missing);
        for (deployment, row) in rows {
            if deployment {
                println!("CONSTRUCTOR {row}");
                constructors += 1;
            } else {
                println!("PAIRED {row}");
            }
            total += 1;
        }
        regressions.extend(bad);
    }
    println!("Measured {total} calls, {} regressions", regressions.len());
    assert!(total > constructors, "no matching method calls");
    if enforce_cost || strict {
        gaps.extend(regressions);
    }
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}
