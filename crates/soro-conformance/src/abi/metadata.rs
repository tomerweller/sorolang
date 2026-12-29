//! Independent of invocation selection: include dependencies and cases with
//! no executable production test. Use the same pinned probes as strict runs.
use super::*;

fn program(path: &Path) -> Program {
    let src = std::fs::read_to_string(path).unwrap();
    let contract = syntax::parse(&src, path.parent().unwrap()).unwrap();
    let soro = compile_contract(contract).unwrap();
    assert_eq!(wasm_protocol(&soro.wasm), Ok(30), "{path:?}");
    soro
}

fn interface(path: &Path) -> Interface {
    Interface::read(&program(path).wasm).unwrap()
}

fn compare(case: &str, a: &Interface, b: &Interface) -> Result<()> {
    compare_interfaces(&[], case, a, b, "", |_| unreachable!())
}

fn audit(case: &str, path: &Path, wasm: &str) -> String {
    let sdk = std::fs::read(wasm).unwrap_or_else(|e| panic!("{wasm}: {e}"));
    let protocol = wasm_protocol(&sdk).unwrap();
    assert_eq!(protocol, 30, "{case}");
    let soro = program(path);
    if case == "deep_contract_auth" {
        // Each split example must implement exactly its own method. None
        // alone implements the single published three-function interface.
        let b = Interface::read(&sdk).unwrap();
        for (file, name) in [
            ("a.soro", "call_b"),
            ("b.soro", "authorized_fn_b"),
            ("c.soro", "authorized_fn_c"),
        ] {
            let child = interface(&path.with_file_name(file));
            let mismatch = compare(case, &child, &b).unwrap_err();
            assert!(
                mismatch.contains("raw function export mismatch")
                    && mismatch.contains("contract spec mismatch")
            );
            let expected = b
                .spec
                .iter()
                .find(|e| match e {
                    ScSpecEntry::FunctionV0(f) => f.name.0.as_slice() == name.as_bytes(),
                    _ => false,
                })
                .unwrap();
            assert_eq!(child.spec, std::slice::from_ref(expected));
            assert_eq!(
                child.exports,
                BTreeMap::from([(name.into(), b.exports[name].clone())])
            );
        }
    }
    let hash = sha256(&sdk);
    let original = upstream_wasm(case, "reference", &sdk);
    let digest = sha256(&original);
    crate::children::oz_upgrade::check_pair(case, &digest, &soro.wasm);
    match check_references(
        case,
        &soro,
        &original,
        &sdk,
        path.parent().unwrap(),
        "reference",
    ) {
        Ok(_) => String::new(),
        Err(diff) => format!(
            "UNRESOLVED {case} {} sdk_protocol={protocol} sdk={hash}\n{diff}\n\n",
            path.display()
        ),
    }
}

fn inventory(text: &str) -> BTreeMap<&str, &str> {
    let mut rows = BTreeMap::new();
    for line in text.lines().filter(|l| !l.starts_with(' ')) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [case, file, _] = fields.as_slice() else {
            panic!("invalid inventory row {line}")
        };
        assert!(rows.insert(*case, *file).is_none(), "duplicate {case}");
    }
    rows
}

const STELLAR: &str = include_str!("../../../../conformance/stellar-tests.txt");

#[test]
fn strict_jobs_cover_all_amm_and_protocol_rows() {
    // These jobs run the full invocation and linker checks, filtered by
    // family. A new row outside the checked sets must not be silently skipped.
    let manifests = soroswap::manifests(soroswap::PINS, "reference").unwrap();
    let amm = inventory(include_str!("../../../../conformance/amm-tests.txt"));
    let protocol = inventory(include_str!("../../../../conformance/protocol-tests.txt"));
    let mut expected = BTreeSet::<&str>::new();
    let aquarius = aquarius::policy();
    for policy in soroswap::policies(&manifests).iter().chain([&aquarius]) {
        expected.extend(policy.cases);
    }
    assert_eq!(amm.into_keys().collect::<BTreeSet<_>>(), expected);
    let mut expected = BTreeSet::from(["reflector_beam", "reflector_pulse"]);
    expected.extend(GOVERNOR_CASES);
    assert_eq!(protocol.into_keys().collect::<BTreeSet<_>>(), expected);
}

#[test]
fn timing_reference_requires_the_same_callable_exports_on_protocol_30() {
    let p = program(&repo_path("examples/soroban-examples/alloc/alloc.soro"));
    let other = program(&repo_path("examples/blend/factory.soro"));
    assert!(check_sdk30("alloc", &p, &p.wasm).is_ok());
    assert!(check_sdk30("alloc", &p, &other.wasm).is_err());
    assert!(
        check_sdk30("alloc", &p, &pre22_reference())
            .unwrap_err()
            .contains("expected SDK 30")
    );
}

#[test]
fn doc_and_signature_drift_fail_independently() {
    let path = repo_path("examples/soroban-examples/alloc/alloc.soro");
    let mut a = interface(&path);
    let mut b = interface(&path);
    assert!(compare("alloc", &a, &b).is_ok());
    let ScSpecEntry::FunctionV0(sum) = &mut b.spec[0] else {
        unreachable!()
    };
    sum.doc = "SDK documentation".try_into().unwrap();
    assert!(
        compare("alloc", &a, &b)
            .unwrap_err()
            .contains("SDK documentation")
    );
    let ScSpecEntry::FunctionV0(sum) = &mut a.spec[0] else {
        unreachable!()
    };
    sum.inputs.iter_mut().next().unwrap().type_ = ScSpecTypeDef::I32;
    let combined = compare("alloc", &a, &b).unwrap_err();
    assert!(combined.contains("SDK documentation") && combined.contains("i32"));
    let b = interface(&path);
    assert!(compare("alloc", &a, &b).unwrap_err().contains("i32"));
    a = interface(&path);
    a.exports.insert("sum".into(), FuncType::new([], []));
    assert!(
        compare("alloc", &a, &b)
            .unwrap_err()
            .contains("raw function export mismatch")
    );
}

#[test]
fn missing_duplicate_and_malformed_metadata_fail() {
    use wasm_encoder::{CustomSection, Module};
    let empty = Module::new().finish();
    let a = Interface::read(&empty).unwrap();
    assert!(
        compare("absent", &a, &a)
            .unwrap_err()
            .contains("empty contract spec")
    );
    assert!(wasm_protocol(&empty).is_err());
    let mut module = Module::new();
    let data = ScSpecEntry::UdtStructV0(Default::default())
        .to_xdr(Limits::none())
        .unwrap();
    let section = CustomSection {
        name: "contractspecv0".into(),
        data: data.into(),
    };
    module.section(&section);
    let b = Interface::read(module.as_slice()).unwrap();
    assert!(
        compare("missing", &a, &b)
            .unwrap_err()
            .contains("contract spec mismatch")
    );
    module.section(&section);
    assert!(Interface::read(module.as_slice()).is_err());
    let mut invalid = Module::new();
    invalid.section(&CustomSection {
        name: "contractspecv0".into(),
        data: vec![0].into(),
    });
    assert!(Interface::read(invalid.as_slice()).is_err());
}

#[test]
fn blend_error_type_marker_and_event_drift_fail_independently() {
    let factory = || interface(&repo_path("examples/blend/factory.soro"));
    let original = factory();
    let reject = |a: Interface| compare("blend/factory", &a, &original).unwrap_err();
    let mut errors = factory();
    for entry in &mut errors.spec {
        if let ScSpecEntry::UdtErrorEnumV0(e) = entry {
            e.cases.iter_mut().next().unwrap().value += 1;
        }
    }
    assert!(reject(errors).contains("udt_error_enum_v0"));
    let mut missing = factory();
    missing
        .spec
        .retain(|e| !matches!(e, ScSpecEntry::UdtStructV0(_)));
    assert!(reject(missing).contains("PoolInitMeta"));
    let mut marker = factory();
    marker
        .exports
        .insert("_".into(), FuncType::new([], [wasmparser::ValType::I64]));
    assert!(reject(marker).contains("export \"_\""));
    let mut extra = factory();
    extra.spec.push(ScSpecEntry::EventV0(Default::default()));
    extra.spec.sort();
    assert!(reject(extra).contains("event_v0"));
}

const OZ: &str = include_str!("../../../../conformance/oz-tests.txt");

#[test]
#[ignore = "requires Stellar replay"]
fn matched_stellar_metadata() {
    matched_metadata(STELLAR, 42);
}

#[test]
#[ignore = "requires OpenZeppelin replay"]
fn matched_oz_metadata() {
    matched_metadata(OZ, 55);
}

#[test]
#[ignore = "requires the pinned Votes facade"]
fn matched_votes_metadata() {
    let case = "examples/fungible-votes";
    let path = repo_path("examples").join(inventory(OZ)[case]);
    let mut gaps = vec![];
    roles::votes(case, path.parent().unwrap(), &mut gaps).unwrap();
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

fn matched_metadata(text: &str, count: usize) {
    let mut differences = String::new();
    let rows = inventory(text);
    assert_eq!(rows.len(), count);
    for (case, file) in rows {
        let path = repo_path("examples").join(file);
        let wasm = repo_path(format!("target/reference/matched/{case}/reference.wasm"));
        let wasm_str = wasm.to_str().unwrap();
        differences += &audit(case, &path, wasm_str);
        if case == "atomic_swap" {
            assert_eq!(path, repo_path(SDK_SWAP));
            let sdk = std::fs::read(&wasm).unwrap();
            let numbered = interface(&repo_path(NUMBERED_SWAP));
            let reference = Interface::read(&sdk).unwrap();
            assert_eq!(numbered.exports, reference.exports);
            let mismatch = compare("numbered_swap", &numbered, &reference).unwrap_err();
            assert!(mismatch.contains("TooLittleA") && mismatch.contains("TooLittleB"));
        }
    }
    assert!(differences.is_empty(), "{differences}");
}

#[test]
#[ignore = "requires Stellar benchmark artifacts"]
fn stellar_metadata() {
    let rows = inventory(STELLAR);
    let cases = std::env::var("SORO_STELLAR_MODULES").unwrap();
    let cases: BTreeSet<_> = cases.split_whitespace().collect();
    assert_eq!(cases.len(), 19);
    let mut differences = String::new();
    for case in &cases {
        let path = repo_path("examples").join(rows[case]);
        let name = case.rsplit('/').next().unwrap();
        let wasm = repo_path(format!("target/reference/{name}.wasm"));
        differences += &audit(case, &path, wasm.to_str().unwrap());
    }
    assert!(differences.is_empty(), "{differences}");
}

#[test]
#[ignore = "requires Blend releases"]
fn blend_metadata() {
    let mut differences = String::new();
    for case in blend::policy().cases {
        let name = case.strip_prefix("blend/").unwrap();
        let wasm = repo_path(format!("target/reference/blend_{name}.wasm"));
        differences += &audit(
            case,
            &repo_path(format!("examples/blend/{name}.soro")),
            wasm.to_str().unwrap(),
        );
    }
    assert!(differences.is_empty(), "{differences}");
}

#[test]
#[ignore = "requires generated programs"]
fn generated_metadata() {
    let mut differences = String::new();
    for name in (0..100)
        .map(|i| format!("batch{i}"))
        .chain(["primitives".into()])
    {
        let wasm = repo_path(format!("target/generated/wasm/{name}.wasm"));
        differences += &audit(
            &name,
            &repo_path(format!("target/generated/{name}/pair.soro")),
            wasm.to_str().unwrap(),
        );
    }
    assert!(differences.is_empty(), "{differences}");
}
