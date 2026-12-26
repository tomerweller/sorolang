//! Only the ten locked Aquarius builds have characterized SDK 22.0.6 markers.
use super::*;

const CASES: &[&str] = &[
    "aquarius_locker_feed",
    "aquarius_plane",
    "aquarius_token",
    "aquarius_fees_collector",
    "aquarius_provider",
    "aquarius_provider_factory",
    "aquarius_calculator",
    "aquarius_pool",
    "aquarius_stableswap",
    "aquarius_router",
];

pub(super) fn policy() -> MarkerPolicy<'static> {
    MarkerPolicy {
        label: "Aquarius SDK 22.0.6",
        revision: pins::revision("aquarius"),
        sdk: "22.0.6",
        manifest: include_str!("../../../../conformance/aquarius-markers.txt"),
        cases: CASES,
        setup,
    }
}

fn setup(case: &str, test: &mut Test) -> Result<ProbeSetup> {
    let addr = |n| {
        let mut bytes = [0; 32];
        bytes[31] = n;
        address(&contract(bytes))
    };
    // Match env::address and env::wasm_hash in the adjacent deployment tests.
    let args = match case {
        "aquarius_locker_feed" => vec![addr(1), addr(2), addr(3)],
        "aquarius_provider" => vec![addr(1), addr(2), addr(3), ScVal::U32(100)],
        "aquarius_provider_factory" => vec![
            addr(1),
            addr(2),
            addr(1),
            test.upload_dependency("liquidity_pool_provider_swap_fee.soro")?,
        ],
        _ if CASES.contains(&case) => vec![],
        _ => return Err(format!("unknown Aquarius marker case {case}")),
    };
    Ok(ProbeSetup {
        args,
        mock_auth: false,
    })
}

#[test]
fn aquarius_rejects_wrong_builds_and_missing_markers() {
    let policies = policies();
    let pins = policy().parse_manifest().unwrap();
    assert_eq!(pins.len(), 10);
    let root = repo_path("examples/aquarius");
    for line in include_str!("../../../../conformance/amm-tests.txt")
        .lines()
        .filter(|line| line.starts_with("aquarius_"))
    {
        let mut fields = line.split('\t');
        let case = fields.next().unwrap();
        let file = repo_path("examples").join(fields.next().unwrap());
        let source = std::fs::read_to_string(&file).unwrap();
        let compile = |remove_marker| {
            let mut schema = syntax::parse(&source, &root).unwrap();
            if remove_marker {
                schema.sdk_linker = false;
            }
            compile_contract(schema, 22).unwrap()
        };
        let program = compile(false);
        let marked = Interface::read(&program.wasm).unwrap();
        let plain = compile(true);
        let unmarked = Interface::read(&plain.wasm).unwrap();
        assert!(marked.marker() && !unmarked.marker(), "{case}");
        assert_eq!(marked.spec, unmarked.spec);
        let other = pins.iter().find(|(name, _)| **name != case).unwrap().1;
        assert!(lookup_policy(&policies, case, other).is_err());
        let error = compare_interfaces(&policies, case, &unmarked, &marked, pins[case], |_| {
            panic!("unmarked build reached probe")
        })
        .unwrap_err();
        assert!(error.contains("raw function export mismatch"), "{error}");
        let mut host = Test::new(&program.wasm, &program.schema, &root, 22).unwrap();
        let args = setup(case, &mut host).unwrap().args;
        if case == "aquarius_provider_factory" {
            let provider = host
                .dependency("liquidity_pool_provider_swap_fee.soro")
                .unwrap();
            let digest = ScVal::Bytes(Sha256::digest(provider).to_vec().try_into().unwrap());
            assert_eq!(args[3], digest);
        }
        if matches!(
            case,
            "aquarius_locker_feed" | "aquarius_provider" | "aquarius_provider_factory"
        ) {
            let suite = read_suite(&file).unwrap().parse(&root).unwrap();
            let deploy = measure(
                &program.wasm,
                &root,
                22,
                case,
                &program.schema,
                &suite.tests[0].checks,
            )
            .unwrap()
            .remove(0);
            assert!(deploy.deployment);
            assert_eq!(deploy.name, "__constructor");
            assert_eq!(args, deploy.args, "{case} deployment input mismatch");
            assert!(probe(&program.wasm, &program.schema, &root, 22, case, empty_setup).is_err());
        } else {
            assert!(args.is_empty());
        }
    }
}
