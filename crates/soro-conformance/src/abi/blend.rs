//! Locked SDK 30 rebuilds of Blend v2.0.0, optimized with CLI 30.0.1.
use super::*;

pub(super) fn policy() -> MarkerPolicy<'static> {
    MarkerPolicy {
        label: "Blend SDK 30.0.0",
        revision: pins::revision("blend"),
        sdk: "30.0.0",
        manifest: include_str!("../../../../conformance/blend-markers.txt"),
        cases: &["blend/factory", "blend/pool", "blend/backstop"],
        setup,
    }
}

fn setup(case: &str, test: &mut Test) -> Result<ProbeSetup> {
    let addr = |n| address(&contract([n; 32]));
    let args = match case {
        "blend/factory" => {
            // Both constructors receive the same uploaded pool implementation.
            let fields = vec![
                ScMapEntry {
                    key: symbol("backstop")?,
                    val: addr(1),
                },
                ScMapEntry {
                    key: symbol("blnd_id")?,
                    val: addr(2),
                },
                ScMapEntry {
                    key: symbol("pool_hash")?,
                    val: test.upload_dependency("pool.soro")?,
                },
            ];
            vec![ScVal::Map(Some(fields.try_into().map_err(err)?))]
        }
        "blend/pool" => vec![
            addr(1),
            ScVal::String(ScString("Pool".try_into().map_err(err)?)),
            addr(2),
            ScVal::U32(1),
            ScVal::U32(5),
            ScVal::I128(Default::default()),
            addr(3),
            addr(4),
        ],
        "blend/backstop" => vec![
            addr(1),
            addr(2),
            addr(3),
            addr(4),
            addr(5),
            vector(vec![vector(vec![
                addr(6),
                ScVal::I128(Int128Parts { hi: 0, lo: 55 }),
            ])?])?,
        ],
        _ => return Err(format!("unknown Blend marker case {case}")),
    };
    Ok(ProbeSetup {
        args,
        mock_auth: case == "blend/pool",
    })
}

#[test]
#[ignore = "requires python3 conformance/blend.py"]
fn blend_sdk30_preserves_release_interfaces() {
    let mut release = policy();
    release.label = "Blend SDK 22.0.7";
    release.sdk = "22.0.7";
    release.manifest = include_str!("../../../../conformance/blend-release.txt");
    let original = release.parse_manifest().unwrap();
    let rebuilt = policy().parse_manifest().unwrap();
    let root = repo_path("examples/blend");
    let mut gaps = vec![];
    for &case in release.cases {
        let name = case.strip_prefix("blend/").unwrap();
        let path = root.join(format!("{name}.soro"));
        let src = std::fs::read_to_string(path).unwrap();
        let soro = compile_contract(syntax::parse(&src, &root).unwrap()).unwrap();
        for (prefix, protocol, manifest, policy) in [
            ("blend_release", 22, &original, &release),
            ("blend", 30, &rebuilt, &self::policy()),
        ] {
            let sdk =
                std::fs::read(repo_path(format!("target/reference/{prefix}_{name}.wasm"))).unwrap();
            assert_eq!(wasm_protocol(&sdk), Ok(protocol), "{case}");
            let digest = sha256(&sdk);
            assert_eq!(digest, manifest[case]);
            let a = Interface::read(&soro.wasm).unwrap();
            let b = Interface::read(&sdk).unwrap();
            if let Err(diff) =
                compare_interfaces(std::slice::from_ref(policy), case, &a, &b, &digest, |p| {
                    probe_pair(p, case, &soro, &sdk, &root).map(|_| ())
                })
            {
                gaps.push(format!("{case} protocol {protocol}: {diff}"));
            }
        }
    }
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

#[test]
fn blend_rejects_wrong_pins_and_unmatched_markers_before_probing() {
    let root = repo_path("examples/blend");
    let policies = policies();
    let pins = policy().parse_manifest().unwrap();
    for (&case, &pin) in &pins {
        let name = case.strip_prefix("blend/").unwrap();
        let src = std::fs::read_to_string(root.join(format!("{name}.soro"))).unwrap();
        let variant = |marked| {
            let mut c = syntax::parse(&src, &root).unwrap();
            c.sdk_linker = marked;
            Interface::read(&compile_contract(c).unwrap().wasm).unwrap()
        };
        let marked = variant(true);
        let plain = variant(false);
        assert!(marked.marker() && !plain.marker());
        let wrong = pins.iter().find(|(other, _)| **other != case).unwrap().1;
        for (a, b, digest) in [
            (&marked, &marked, *wrong),
            (&plain, &marked, pin),
            (&marked, &plain, pin),
            (&plain, &plain, pin),
        ] {
            assert!(
                compare_interfaces(&policies, case, a, b, digest, |_| panic!(
                    "invalid pair reached linker probe"
                ))
                .is_err()
            );
        }
    }
}
