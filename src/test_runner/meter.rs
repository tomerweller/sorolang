//! Run production entry points on isolated hosts with the same native
//! test setup. Fixture profiles have no corresponding upstream artifact.
use super::*;

pub(super) struct Call {
    pub implementation: Hash,
    pub name: String,
    pub args: Vec<ScVal>,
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
    checks: &[Expr],
) -> Result<Vec<Call>> {
    let mut test = Test {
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
                ("logging", "@logs") | ("token", "@get_allowance")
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
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let mut regressions = vec![];
    let mut total = 0;
    for inventory in ["oz", "stellar"] {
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
            let src = std::fs::read_to_string(&path).unwrap();
            let companion =
                std::fs::read_to_string(path.with_extension("test.soro")).unwrap_or_default();
            let (protocol, tests) = companion
                .strip_prefix("protocol 28\n")
                .map_or((30, companion.as_str()), |tests| (28, tests));
            let tests = tests.split("\nfixture ").next().unwrap();
            let contract =
                syntax::parse(&format!("{src}\n{tests}"), path.parent().unwrap()).unwrap();
            let soro = Source::new(&src, path.parent().unwrap())
                .compile(protocol)
                .unwrap();
            let rust = std::fs::read(format!("target/reference/matched/{case}/reference.wasm"))
                .unwrap_or_else(|e| panic!("{case}: run conformance/replay.py first: {e}"));
            for (name, checks) in contract.tests {
                if !name.trim_matches('"').starts_with(&format!("{case}::")) {
                    continue;
                }
                if checks[0].op == "do" && checks[0].args[0].op == "@profile" {
                    continue;
                }
                let run =
                    |wasm: &[u8]| measure(wasm, path.parent().unwrap(), protocol, case, &checks);
                let a = run(&soro).unwrap_or_else(|e| panic!("{case} {name}: {e}"));
                let b = run(&rust).unwrap_or_else(|e| panic!("SDK {case} {name}: {e}"));
                assert_eq!(a.len(), b.len());
                for (i, (x, y)) in a.iter().zip(&b).enumerate() {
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
                    println!("PAIRED {row}");
                    total += 1;
                    if x.cpu > y.cpu {
                        regressions.push(row);
                    }
                }
            }
        }
    }
    println!("Measured {total} calls, {} regressions", regressions.len());
    assert!(total > 0, "no matching calls");
    assert!(regressions.is_empty(), "{}", regressions.join("\n"));
}
