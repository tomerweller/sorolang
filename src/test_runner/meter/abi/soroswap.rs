//! Project one complete reference inventory into the two SDK policies.
use super::*;
use std::fmt::Write;

pub(super) const PINS: &str = include_str!("../../../../conformance/soroswap-markers.txt");
const REVISION: &str = "2adfed2e30cdc37a9d783509be3f89c84b7a1186";

pub(super) fn manifests(pins: &str, profile: &str) -> Result<[String; 2]> {
    let mut out = [String::new(), String::new()];
    for line in pins.lines().filter(|l| !l.starts_with('#')) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [case, revision, sdk, lock, legacy, first, second] = fields.as_slice() else {
            return Err("malformed Soroswap pin".into());
        };
        if ![lock, legacy, first, second]
            .into_iter()
            .all(|h| is_sha256_hex(h))
        {
            return Err(format!("invalid Soroswap digest for {case}"));
        }
        let digest = match profile {
            "reference" => legacy,
            "first" => first,
            "second" => second,
            _ => return Err(format!("unknown Soroswap inventory {profile}")),
        };
        let group = usize::from(*case == "soroswap_library");
        writeln!(out[group], "{case}\t{revision}\t{sdk}\t{digest}").unwrap();
    }
    Ok(out)
}

pub(super) fn policies(manifests: &[String; 2]) -> [MarkerPolicy<'_>; 2] {
    [
        MarkerPolicy {
            label: "Soroswap SDK 20.2.0",
            revision: REVISION,
            sdk: "20.2.0",
            manifest: &manifests[0],
            cases: &[
                "soroswap_token",
                "soroswap_pair",
                "soroswap_factory",
                "soroswap_router",
            ],
            setup: empty_setup,
        },
        MarkerPolicy {
            label: "Soroswap SDK 22.0.3",
            revision: REVISION,
            sdk: "22.0.3",
            manifest: &manifests[1],
            cases: &["soroswap_library"],
            setup: empty_setup,
        },
    ]
}

#[test]
fn soroswap_unmarked_contracts_fail_raw_comparison() {
    let root = Path::new("examples/soroswap");
    let manifest = manifests(PINS, "reference").unwrap();
    let policies = policies(&manifest);
    for policy in &policies {
        let protocol = if policy.sdk == "22.0.3" { 22 } else { 20 };
        for (case, hash) in policy.parse_manifest().unwrap() {
            let name = case.strip_prefix("soroswap_").unwrap();
            let source = std::fs::read_to_string(root.join(format!("{name}.soro"))).unwrap();
            let interface = |remove_marker| {
                let (mut contract, _) = syntax::parse_suite(&source, root).unwrap();
                if remove_marker {
                    contract.sdk_linker = false;
                }
                let program = compile_contract(contract, protocol).unwrap();
                Interface::read(&program.wasm).unwrap()
            };
            let marked = interface(false);
            let plain = interface(true);
            assert!(marked.marker() && !plain.marker(), "{case}");
            assert_eq!(marked.spec, plain.spec);
            let err = compare_interfaces(&policies, case, &plain, &marked, hash, |_| {
                panic!("unmarked build reached probe")
            })
            .unwrap_err();
            assert!(err.contains("raw function export mismatch"), "{err}");
        }
    }
}

#[test]
fn soroswap_rejects_unknown_mixed_and_incomplete_inventories() {
    let pair = PINS
        .lines()
        .find(|l| l.starts_with("soroswap_pair\t"))
        .unwrap();
    let hashes = pair.split('\t').skip(4).collect::<Vec<_>>();
    for (i, profile) in ["reference", "first", "second"].into_iter().enumerate() {
        let manifest = manifests(PINS, profile).unwrap();
        let policies = policies(&manifest);
        let case = "soroswap_pair";
        assert!(lookup_policy(&policies, case, hashes[i]).unwrap().is_some());
        assert!(lookup_policy(&policies, case, hashes[(i + 1) % 3]).is_err());
        assert!(lookup_policy(&policies, case, &"0".repeat(64)).is_err());
    }
    assert!(manifests(PINS, "other").is_err());
    for bad in [
        PINS.replace(&format!("{pair}\n"), ""),
        format!("{PINS}{pair}\n"),
        PINS.replace("22.0.3", "20.2.0"),
        PINS.replacen(REVISION, "other", 1),
    ] {
        let manifest = manifests(&bad, "reference").unwrap();
        assert!(lookup_policy(&policies(&manifest), "soroswap_pair", hashes[0]).is_err());
    }
}
