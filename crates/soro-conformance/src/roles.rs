//! The package tests run against governance::votes, not the token facade.
//! Keep the production pair and the package pair separately attributable.
use super::*;

pub(super) const VOTES: &str = "packages/governance/votes";
const SOURCE: &str = "../../../packages/openzeppelin/votes.soro";

pub(super) struct Package {
    pub soro: Program,
    pub sdk: Vec<u8>,
    pub upstream: Vec<u8>,
}

impl Package {
    pub fn load(case: &str, root: &Path, gaps: &mut Vec<String>) -> Option<Self> {
        if case != "examples/fungible-votes" {
            return None;
        }
        let sdk = std::fs::read(repo_path(format!(
            "target/reference/matched/{VOTES}/reference.wasm"
        )))
        .expect("build the pinned governance package with python3 conformance/votes.py");
        let path = root.join(SOURCE);
        let src = std::fs::read_to_string(&path).unwrap();
        let contract = syntax::parse(&src, path.parent().unwrap()).unwrap();
        let soro = compile_contract(contract).unwrap();
        let upstream = upstream_wasm(VOTES, "reference", &sdk);
        assert_eq!(wasm_protocol(&soro.wasm), Ok(30));
        let hash = abi::sha256(&sdk);
        assert_eq!(
            abi::sha256(&upstream),
            include_str!("../../../conformance/votes.sha256").trim()
        );
        if let Err(message) = abi::check(VOTES, &soro, &sdk, &hash, root) {
            gaps.push(format!("{VOTES}: {message}"));
        }
        if let Err(e) = abi::check(VOTES, &soro, &upstream, &abi::sha256(&upstream), root) {
            gaps.push(format!("{VOTES} upstream: {e}"));
        }
        Some(Self {
            soro,
            sdk,
            upstream,
        })
    }

    pub fn applies(&self, name: &str) -> bool {
        name.trim_matches('"')
            .starts_with("examples/fungible-votes::package_votes::")
    }

    pub fn check(&self, a: &[Call], b: &[Call]) {
        let left = Hash(Sha256::digest(&self.soro.wasm).into());
        let right = Hash(Sha256::digest(&self.sdk).into());
        assert_ne!(left, right);
        assert!(a.len() > 1 && b.len() > 1);
        for (calls, expected) in [(a, left), (b, right)] {
            assert!(calls[0].deployment);
            assert_eq!(calls[0].name, "__constructor");
            for call in calls {
                assert_eq!(call.id, calls[0].id);
                assert_eq!(call.implementation.as_ref(), Some(&expected));
            }
        }
    }
}

pub(super) fn deployment(case: &str) -> Option<&'static str> {
    (case == VOTES).then_some(SOURCE)
}
