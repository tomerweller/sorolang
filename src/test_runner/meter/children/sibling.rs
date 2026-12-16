//! Check the matched graph's physical deployments and retain the numbered
//! implementation as an independent control and cost comparison.
use super::*;

const CHILD: &str = "../swap/sdk_swap.soro";
const MULTI: &str = "examples/atomic_multiswap/atomic_multiswap.soro";
const SDK_SWAP: &str = "examples/swap/sdk_swap.soro";
const MULTI_CASE: &str = "atomic_multiswap::test::test_atomic_multi_swap";

fn workload(path: &Path, label: &str) -> syntax::TestCase {
    let (src, _) = suite_source(path).unwrap();
    let (contract, _) = syntax::parse_suite(&src, path.parent().unwrap()).unwrap();
    let mut matches = contract
        .tests
        .into_iter()
        .filter(|t| t.name.trim_matches('"') == label);
    let test = matches
        .next()
        .unwrap_or_else(|| panic!("missing {label} in {path:?}"));
    assert!(matches.next().is_none(), "duplicate {label}");
    assert!(test.fixture.is_none() && test.params.is_empty(), "{label}");
    test
}

fn compile(path: &Path, protocol: u32) -> Program {
    let src = std::fs::read_to_string(path).unwrap();
    let (contract, _) = syntax::parse_suite(&src, path.parent().unwrap()).unwrap();
    compile_contract(contract, protocol).unwrap()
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
            || node.failed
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

#[test]
#[ignore = "requires pinned Stellar atomic_swap and atomic_multiswap references"]
fn paired_sdk_sibling() {
    let mut gaps = vec![];
    let path = Path::new(SDK_SWAP);
    let root = path.parent().unwrap();
    let sibling = Pair::load_as("atomic_swap", "sdk_swap", path, &mut gaps).unwrap();
    let numbered = root.join("swap.soro");
    let control = compile(&numbered, sibling.protocol);
    assert_ne!(
        abi::sha256(&control.wasm),
        abi::sha256(&sibling.program.wasm)
    );
    println!("CONTROL numbered_swap {}", abi::sha256(&control.wasm));
    let success = workload(&numbered, "atomic_swap::test::test_atomic_swap");
    let run = |wasm: &[u8]| {
        measure(
            wasm,
            root,
            sibling.protocol,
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
        true,
    );
    assert!(rows.iter().any(|(_, row)| row.contains(" swap ")));
    for (_, row) in rows {
        println!("NUMBERED {row}");
    }
    gaps.extend(regressions);
    gaps.extend(missing);
    let direct = Graph {
        root: sibling,
        dependencies: BTreeMap::new(),
    };
    let mut total = 0;
    for (source, label, success) in [
        (path, "atomic_swap::test::test_atomic_swap", true),
        (path, "local::sdk_swap_low_a", false),
        (path, "local::sdk_swap_low_b", false),
        (path, "local::sdk_swap_both_low", false),
    ] {
        let test = workload(source, label);
        let name = &test.name;
        let run = |sdk| {
            let trace = direct.run(root, &test.checks, sdk).unwrap();
            let mut calls = trace.calls.iter().filter(|c| c.name == "swap");
            assert_eq!(calls.next().unwrap().success, success, "{name}");
            assert!(calls.next().is_none());
            trace
        };
        total += compare_graph(&direct, name, run(false), run(true), &mut gaps);
    }

    let path = Path::new(MULTI);
    assert_eq!(edges("atomic_multiswap"), &[(CHILD, "atomic_swap")]);
    println!("BIND atomic_multiswap {CHILD} => {SDK_SWAP} sdk_swap");
    let graph = Graph {
        root: Pair::load("atomic_multiswap", path, &mut gaps).unwrap(),
        dependencies: BTreeMap::from([(CHILD, direct.root)]),
    };
    for label in [
        MULTI_CASE,
        "atomic_multiswap::test::test_multi_swap_with_duplicate_account",
    ] {
        let test = workload(path, label);
        let name = &test.name;
        let run = |sdk| {
            let trace = graph
                .run(path.parent().unwrap(), &test.checks, sdk)
                .unwrap();
            let child = &graph.dependencies[CHILD];
            let mut calls = trace.calls.iter().filter(|c| c.name == "multi_swap");
            check_fills(
                calls.next().unwrap(),
                if sdk { &child.right } else { &child.left },
            )
            .unwrap();
            assert!(calls.next().is_none());
            trace
        };
        total += compare_graph(&graph, name, run(false), run(true), &mut gaps);
    }
    println!("Measured {total} graph calls");
    assert_eq!(total, 14);
    let test = workload(path, "local::order_validation");
    let run = |sdk| {
        graph
            .run(path.parent().unwrap(), &test.checks, sdk)
            .unwrap()
    };
    let reference = run(true);
    let actual = run(false);
    assert_eq!(
        compare_graph(&graph, &test.name, actual, reference, &mut gaps),
        16
    );
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

#[test]
fn numbered_swap_cannot_supply_sibling_fills() {
    let path = Path::new(MULTI);
    let root = path.parent().unwrap();
    let parent = compile(path, 30);
    let numbered = compile(&root.join("../swap/swap.soro"), 30);
    let sibling = compile(Path::new(SDK_SWAP), 30);
    let bindings = BTreeMap::from([(CHILD, numbered.wasm.as_slice())]);
    let mut t = Test::new(&parent.wasm, &parent.schema, root, 30).unwrap();
    t.paired_children = Some(&bindings);
    t.h.enable_debug().unwrap();
    let test = workload(path, MULTI_CASE);
    for check in &test.checks {
        t.step(check).unwrap();
    }
    let call = t.calls.iter_mut().find(|c| c.name == "multi_swap").unwrap();
    let actual = Hash(Sha256::digest(&numbered.wasm).into());
    check_fills(call, &actual).unwrap();
    assert!(check_fills(call, &Hash(Sha256::digest(&sibling.wasm).into())).is_err());
    let first = call.nested.iter().position(|n| n.depth == 1).unwrap();
    call.nested[first].caller = None;
    assert!(check_fills(call, &actual).is_err());
    call.nested.remove(first);
    assert!(check_fills(call, &actual).is_err());
}
