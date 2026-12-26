//! Official Blend v2.0.0 release binaries, built with CLI 22.0.1.
use super::*;

pub(super) fn policy() -> MarkerPolicy<'static> {
    MarkerPolicy {
        label: "Blend SDK 22.0.7",
        revision: pins::revision("blend"),
        sdk: "22.0.7",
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
            Interface::read(&compile_contract(c, 22).unwrap().wasm).unwrap()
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
