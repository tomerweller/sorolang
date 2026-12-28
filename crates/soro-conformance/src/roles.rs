//! Keep each contract's production WASM and the two Rust releases together.
use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) enum Side {
    Soro,
    Sdk,
    Upstream,
}

pub(super) struct Implementations {
    pub case: String,
    pub soro: Program,
    pub sdk: Vec<u8>,
    pub upstream: Vec<u8>,
    hashes: [Hash; 3],
}

impl Implementations {
    pub fn new(case: &str, soro: Program, sdk: Vec<u8>, upstream: Vec<u8>) -> Self {
        let hashes = [&soro.wasm, &sdk, &upstream].map(|wasm| Hash(Sha256::digest(wasm).into()));
        Self {
            case: case.into(),
            soro,
            sdk,
            upstream,
            hashes,
        }
    }

    pub fn hash(&self, side: Side) -> &Hash {
        &self.hashes[side as usize]
    }

    pub fn bytes(&self, side: Side) -> &[u8] {
        match side {
            Side::Soro => &self.soro.wasm,
            Side::Sdk => &self.sdk,
            Side::Upstream => &self.upstream,
        }
    }

    pub fn load(case: &str, path: &Path, gaps: &mut Vec<String>) -> Self {
        let sdk = std::fs::read(repo_path(format!(
            "target/reference/matched/{case}/reference.wasm"
        )))
        .unwrap_or_else(|e| panic!("{case}: {e}"));
        let root = path.parent().unwrap();
        let src = std::fs::read_to_string(path).unwrap();
        let soro = syntax::parse(&src, root)
            .and_then(compile_contract)
            .unwrap_or_else(|(at, msg)| panic!("{case}: {}", format_error(&src, at, msg)));
        let upstream = upstream_wasm(case, "reference", &sdk);
        assert_eq!(wasm_protocol(&soro.wasm), Ok(30), "{case}");
        if let Err(e) = abi::check_references(case, &soro, &upstream, &sdk, root, "reference") {
            gaps.push(format!("{case}: {e}"));
        }
        let modules = Self::new(case, soro, sdk, upstream);
        assert_ne!(
            modules.hash(Side::Soro),
            modules.hash(Side::Sdk),
            "{case}: identical implementations"
        );
        modules
    }

    pub fn role(mut self, name: &str) -> Self {
        self.case = name.into();
        self
    }

    pub fn report(&self) {
        println!(
            "ROLE {} protocol=30 sdk_protocol=30 {} {}",
            self.case,
            self.hash(Side::Soro),
            self.hash(Side::Sdk)
        );
    }
}

// Package tests exercise governance::votes independently of the token facade.
pub(super) const VOTES: &str = "packages/governance/votes";
const SOURCE: &str = "../../../packages/openzeppelin/votes.soro";

pub(super) fn votes(case: &str, root: &Path, gaps: &mut Vec<String>) -> Option<Implementations> {
    if case != "examples/fungible-votes" {
        return None;
    }
    let modules = Implementations::load(VOTES, &root.join(SOURCE), gaps);
    assert_eq!(
        modules.hash(Side::Upstream).to_string(),
        include_str!("../../../conformance/votes.sha256").trim()
    );
    Some(modules)
}

pub(super) fn check_votes(modules: &Implementations, a: &[Call], b: &[Call]) {
    assert!(a.len() > 1 && b.len() > 1);
    for (calls, side) in [(a, Side::Soro), (b, Side::Sdk)] {
        assert!(calls[0].deployment);
        assert_eq!(calls[0].name, "__constructor");
        for call in calls {
            assert_eq!(call.id, calls[0].id);
            assert_eq!(call.implementation.as_ref(), Some(modules.hash(side)));
        }
    }
}

pub(super) fn deployment(case: &str) -> Option<&'static str> {
    (case == VOTES).then_some(SOURCE)
}
