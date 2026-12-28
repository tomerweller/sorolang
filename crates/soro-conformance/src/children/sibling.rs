//! Check the matched graph's physical deployments and retain the numbered
//! implementation as an independent control and cost comparison.
use super::*;

const CHILD: &str = "../atomic_swap/sdk_swap.soro";
const MULTI: &str = "examples/soroban-examples/atomic_multiswap/atomic_multiswap.soro";
const MULTI_CASE: &str = "atomic_multiswap::test::test_atomic_multi_swap";

fn workload(path: &Path, label: &str) -> syntax::TestCase {
    let suite = read_suite(path)
        .unwrap()
        .parse(path.parent().unwrap())
        .unwrap();
    let mut matches = suite.tests.into_iter().filter(|t| t.label() == label);
    let test = matches
        .next()
        .unwrap_or_else(|| panic!("missing {label} in {path:?}"));
    assert!(matches.next().is_none(), "duplicate {label}");
    assert!(test.fixture.is_none() && test.params.is_empty(), "{label}");
    test
}

fn compile(path: &Path) -> Program {
    let src = std::fs::read_to_string(path).unwrap();
    let contract = syntax::parse(&src, path.parent().unwrap()).unwrap();
    compile_contract(contract).unwrap()
}

// Check the physical executable on each ledger before role normalization.
// Both imported workloads must actually fill twice against the supplied child.
fn check_fills(call: &Call, expected: &Hash) -> Result<()> {
    let Some(ScVal::Address(ScAddress::Contract(id))) = call.args.first() else {
        return Err("missing swap address".into());
    };
    let key = instance_key(id);
    for storage in [&call.before, &call.storage] {
        if !matches!(storage.get(key.as_ref()), Some((ScVal::ContractInstance(i), _))
            if matches!(&i.executable, ContractExecutable::Wasm(hash) if hash == expected))
        {
            return Err("wrong swap executable".into());
        }
    }
    let mut fills = 0;
    for node in call.nested.iter().filter(|n| n.depth == 1) {
        if node.caller.as_ref() != Some(&call.id)
            || &node.identity.0 != id
            || node.identity.1.0.as_slice() != b"swap"
            || node.rolled_back
            || node.outcome != ScVal::Void
        {
            return Err("unexpected multiswap child".into());
        }
        fills += 1;
    }
    if !call.success || fills != 2 {
        return Err("expected two successful fills".into());
    }
    Ok(())
}

fn compare_numbered(
    sibling: &Implementations,
    root: &Path,
    success: &syntax::TestCase,
    gaps: &mut Vec<String>,
) {
    let control = compile(&repo_path(NUMBERED_SWAP));
    assert_ne!(abi::sha256(&control.wasm), abi::sha256(&sibling.soro.wasm));
    println!("CONTROL numbered_swap {}", abi::sha256(&control.wasm));
    let run = |wasm: &[u8]| {
        measure(
            wasm,
            root,
            "numbered_swap",
            &control.schema,
            &success.checks,
        )
        .unwrap()
    };
    let (rows, regressions, missing) = compare_trace(
        "numbered_swap",
        &success.name,
        &run(&control.wasm),
        &run(&sibling.sdk),
    );
    gaps.extend(regressions);
    gaps.extend(missing);
    assert_eq!(
        rows.iter()
            .map(|row| row.method.as_str())
            .collect::<Vec<_>>(),
        ["__constructor", "swap"]
    );
    for row in rows {
        println!("NUMBERED {row:?}");
    }
}

#[test]
#[ignore = "requires pinned Stellar atomic_swap and atomic_multiswap references"]
fn paired_sdk_sibling() {
    let mut expected = inventory("sibling", "");
    let mut gaps = vec![];
    let path = repo_path(SDK_SWAP);
    let root = path.parent().unwrap();
    let sibling = Implementations::load("atomic_swap", &path, &mut gaps).role("sdk_swap");
    sibling.report();
    let direct = Graph {
        root: &sibling,
        dependencies: BTreeMap::new(),
    };
    let mut total = 0;
    for (label, success) in [
        ("atomic_swap::test::test_atomic_swap", true),
        ("local::sdk_swap_low_a", false),
        ("local::sdk_swap_low_b", false),
        ("local::sdk_swap_both_low", false),
    ] {
        independently(label, &mut gaps, |gaps| {
            let test = workload(&path, label);
            // Compare both implementations on the same pinned inputs. The
            // numbered example's own companion can evolve independently.
            if success {
                independently("numbered_swap", gaps, |gaps| {
                    compare_numbered(&sibling, root, &test, gaps)
                });
            }
            let run = |side| {
                let trace = direct.run(root, &test.checks, side).unwrap();
                let mut calls = trace.calls.iter().filter(|c| c.name == "swap");
                assert_eq!(calls.next().unwrap().success, success, "{label}");
                assert!(calls.next().is_none());
                trace
            };
            total += compare_graph(&direct, &test, run, &mut expected, gaps);
        });
    }

    independently("atomic_multiswap", &mut gaps, |gaps| {
        total += compare_multiswap(&sibling, &mut expected, gaps);
    });
    println!("Measured {total} graph calls");
    gaps.extend(
        expected
            .keys()
            .map(|label| format!("missing sibling scenario: {label}")),
    );
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
    assert_eq!(total, 14);
}

fn compare_multiswap(
    sibling: &Implementations,
    expected: &mut Inventory,
    gaps: &mut Vec<String>,
) -> usize {
    let mut total = 0;
    let path = repo_path(MULTI);
    assert_eq!(edges("atomic_multiswap"), &[(CHILD, "atomic_swap")]);
    println!("BIND atomic_multiswap {CHILD} => {SDK_SWAP} sdk_swap");
    let parent = Implementations::load("atomic_multiswap", &path, gaps);
    parent.report();
    let graph = Graph {
        root: &parent,
        dependencies: BTreeMap::from([(CHILD, sibling)]),
    };
    for label in [
        MULTI_CASE,
        "atomic_multiswap::test::test_multi_swap_with_duplicate_account",
        "local::order_validation",
    ] {
        independently(label, gaps, |gaps| {
            let test = workload(&path, label);
            let order_control = label == "local::order_validation";
            let run = |side| {
                let trace = graph
                    .run(path.parent().unwrap(), &test.checks, side)
                    .unwrap();
                if !order_control {
                    let child = &graph.dependencies[CHILD];
                    let mut calls = trace.calls.iter().filter(|c| c.name == "multi_swap");
                    check_fills(calls.next().unwrap(), child.hash(side)).unwrap();
                    assert!(calls.next().is_none());
                }
                trace
            };
            let calls = compare_graph(&graph, &test, run, expected, gaps);
            if order_control {
                assert_eq!(calls, 16);
            } else {
                total += calls;
            }
        });
    }
    total
}

fn multiswap(label: &str, child: &Program) -> Vec<Call> {
    let path = repo_path(MULTI);
    let root = path.parent().unwrap();
    let parent = compile(&path);
    let bindings = BTreeMap::from([(CHILD, child.wasm.as_slice())]);
    let mut t = Test::new(&parent.wasm, &parent.schema, root).unwrap();
    t.paired_children = Some(&bindings);
    t.h.enable_debug().unwrap();
    let test = workload(&path, label);
    for check in &test.checks {
        t.step(check).unwrap();
    }
    t.calls
}

#[test]
fn graph_inventory_detects_shared_omissions_and_reordering() {
    // The Swap workloads use the same physical arguments on both hosts, so a
    // local trace can exercise the independent SDK pin without SDK artifacts.
    let mut calls = multiswap(MULTI_CASE, &compile(&repo_path(SDK_SWAP)));
    let expected = inventory("sibling", "")[MULTI_CASE];
    let identity = |calls: &[Call]| {
        let mut coverage = Coverage::default();
        for (i, call) in calls.iter().enumerate() {
            let role = match i {
                8 | 10 => "atomic_multiswap",
                9 => "sdk_swap",
                _ => "stellar-asset",
            };
            let children = call
                .nested
                .iter()
                .map(|n| {
                    if n.depth == 1 {
                        "sdk_swap"
                    } else {
                        "stellar-asset"
                    }
                })
                .collect::<Vec<_>>();
            coverage.record(role, call, &children);
        }
        coverage.identity()
    };
    assert_eq!(identity(&calls), expected);
    calls[10].nested.swap(1, 2);
    assert_ne!(identity(&calls), expected);
    calls[10].nested.swap(1, 2);
    calls[10].nested.remove(1);
    assert_ne!(identity(&calls), expected);
    assert_ne!(identity(&calls[..calls.len() - 1]), identity(&calls));
}

#[test]
fn swap_returns_and_enclosing_rollbacks_are_independent() {
    let calls = multiswap("local::order_validation", &compile(&repo_path(SDK_SWAP)));
    let attempts: Vec<_> = calls
        .iter()
        .filter(|c| c.name == "multi_swap")
        .flat_map(|c| c.nested.iter().filter(|n| n.depth == 1))
        .map(|n| (n.outcome.clone(), n.rolled_back))
        .collect();
    let filled = (ScVal::Void, false);
    let reverted = (ScVal::Void, true);
    let unfunded = (ScVal::Error(ScError::Contract(10)), false);
    assert_eq!(
        attempts,
        [
            reverted.clone(),
            reverted.clone(),
            reverted,
            filled.clone(),
            unfunded.clone(),
            filled.clone(),
            unfunded,
            filled
        ]
    );
}

#[test]
fn numbered_swap_cannot_supply_sibling_fills() {
    let numbered = compile(&repo_path(NUMBERED_SWAP));
    let sibling = compile(&repo_path(SDK_SWAP));
    let mut calls = multiswap(MULTI_CASE, &numbered);
    let call = calls.iter_mut().find(|c| c.name == "multi_swap").unwrap();
    let actual = Hash(Sha256::digest(&numbered.wasm).into());
    check_fills(call, &actual).unwrap();
    assert!(check_fills(call, &Hash(Sha256::digest(&sibling.wasm).into())).is_err());
    let first = call.nested.iter().position(|n| n.depth == 1).unwrap();
    for outcome in [ScVal::Error(ScError::Contract(10)), ScVal::Bool(false)] {
        call.nested[first].outcome = outcome;
        assert!(check_fills(call, &actual).is_err());
    }
    call.nested[first].outcome = ScVal::Void;
    call.nested[first].caller = None;
    assert!(check_fills(call, &actual).is_err());
    call.nested.remove(first);
    assert!(check_fills(call, &actual).is_err());
}
