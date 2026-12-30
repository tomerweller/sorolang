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
        let root = path.parent().unwrap();
        let src = std::fs::read_to_string(path).unwrap();
        let soro = syntax::parse(&src, root)
            .and_then(compile_contract)
            .unwrap_or_else(|(at, msg)| panic!("{case}: {}", format_location(&src, at, &msg)));
        Self::paired(case, root, "reference", soro, gaps).0
    }

    fn paired(
        case: &str,
        root: &Path,
        profile: &str,
        soro: Program,
        gaps: &mut Vec<String>,
    ) -> (Self, Option<evidence::Linker>) {
        assert_eq!(wasm_protocol(&soro.wasm), Ok(30), "{case}");
        let sdk = std::fs::read(repo_path(format!(
            "target/reference/matched/{case}/{profile}.wasm"
        )))
        .unwrap_or_else(|e| panic!("{case}: missing reference WASM: {e}"));
        let upstream = upstream_wasm(case, profile, &sdk);
        let linker = abi::check_references(case, &soro, &upstream, &sdk, root, profile)
            .unwrap_or_else(|e| {
                gaps.push(format!("{case}: {e}"));
                None
            });
        let modules = Self::new(case, soro, sdk, upstream);
        assert_ne!(
            modules.hash(Side::Soro),
            modules.hash(Side::Sdk),
            "{case}: identical implementations"
        );
        (modules, linker)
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

/// A single production module and the other programs its tests can execute.
pub(super) struct Prepared {
    contract: Implementations,
    root: PathBuf,
    package: Option<Implementations>,
    upgrade: Option<upgrades::Upgrade>,
}

impl Prepared {
    pub fn load(
        inventory: &str,
        case: &str,
        path: &Path,
        profile: &str,
        gaps: &mut Vec<String>,
    ) -> (Self, evidence::Module, Vec<syntax::TestCase>) {
        let root = path.parent().unwrap();
        let input = read_suite(path).unwrap();
        let suite = input.parse(root).unwrap();
        let soro = compile_contract(suite.contract).unwrap_or_else(|error| {
            panic!(
                "cannot compile for protocol 30: {}",
                input.diagnostic(error)
            )
        });
        let (contract, linker) = Implementations::paired(case, root, profile, soro, gaps);
        let original = contract.hash(Side::Upstream).to_string();
        children::oz_upgrade::check_pair(case, &original, &contract.soro.wasm);
        let mut module = evidence::Module {
            suite: inventory.into(),
            case: case.into(),
            revision: evidence::revision(inventory, case),
            protocol: 30,
            sdk_protocol: 30,
            upstream: original,
            soro: contract.hash(Side::Soro).to_string(),
            sdk: contract.hash(Side::Sdk).to_string(),
            full: None,
            core: None,
            linker,
            companion: None,
        };
        if !NATIVE.contains(&inventory) {
            let a = wasm_bytes::measure(&contract.soro.wasm).unwrap();
            let b = wasm_bytes::measure(&contract.sdk).unwrap();
            module.full = Some([a.full, b.full]);
            module.core = Some([a.core, b.core]);
            if a.full > b.full || a.core > b.core {
                gaps.push(format!(
                    "Soro exceeds SDK: full={}/{} core={}/{} sha256={}/{}",
                    a.full, b.full, a.core, b.core, a.sha256, b.sha256
                ));
            }
        }
        let package = votes(case, root, gaps);
        let upgrade = upgrades::Upgrade::load(case, root, gaps);
        module.companion = package
            .as_ref()
            .map(Implementations::companion)
            .or_else(|| upgrade.as_ref().map(upgrades::Upgrade::companion));
        let prepared = Self {
            contract,
            root: root.to_path_buf(),
            package,
            upgrade,
        };
        (prepared, module, suite.tests)
    }

    pub fn run(&self, test: &syntax::TestCase) -> Comparison {
        let (name, checks) = (&test.name, &test.checks);
        let root = &self.root;
        let package = self.package.as_ref().filter(|_| {
            test.label()
                .starts_with("examples/fungible-votes::package_votes::")
        });
        let contract = package.unwrap_or(&self.contract);
        let case = contract.case.as_str();
        let (soro, sdk, upstream) = (&contract.soro, &contract.sdk, &contract.upstream);
        if liquidity::applies(case, name) {
            return liquidity::compare(soro, upstream, sdk, root, checks);
        }
        if deposits::applies(case, name) {
            return deposits::compare(soro, upstream, sdk, root, checks);
        }
        if let Some(upgrade) = &self.upgrade {
            return upgrade
                .compare(root, name, checks, contract)
                .unwrap_or_else(|e| panic!("{case} {name}: {e}"));
        }
        let run = |side| {
            let wasm = contract.bytes(side);
            if case == "modular_account" {
                callback::measure_account(wasm, root, &soro.schema, checks)
            } else {
                measure(wasm, root, case, &soro.schema, checks)
            }
            .unwrap_or_else(|e| panic!("{side:?} {case} {name}: {e}"))
        };
        let (a, b) = if case == "deep_contract_auth" {
            children::deep_auth(root, checks, contract)
                .unwrap_or_else(|e| panic!("{case} {name}: {e}"))
        } else {
            let a = run(Side::Soro);
            let b = run(Side::Sdk);
            if sdk != upstream {
                check_rebuild(case, name, &run(Side::Upstream), &b);
            }
            (a, b)
        };
        if let Some(p) = package {
            check_votes(p, &a, &b);
        }
        let mut comparison = compare_trace(case, name, &a, &b);
        if case == "soroswap_factory" {
            factory::check(root, name, &a, &b, &mut comparison.0);
        }
        comparison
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

fn check_votes(modules: &Implementations, a: &[Call], b: &[Call]) {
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
