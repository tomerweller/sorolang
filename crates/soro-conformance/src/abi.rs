//! Strict comparisons of the raw WASM interface, published XDR and pinned SDK linker probes.
use super::*;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use wasmparser::{ExternalKind, FuncType, Parser, Payload, TypeRef};

mod aquarius;
mod blend;
mod metadata;
mod soroswap;

const GOVERNOR_PINS: &str = include_str!("../../../conformance/sdk20-markers.txt");
const GOVERNOR_CASES: &[&str] = &[
    "governor_admin",
    "governor_token",
    "governor_bonding",
    "governor_core",
    "governor_subcall",
];

/// Isolated deployment inputs prepared identically on both probe hosts.
#[derive(Default)]
pub(super) struct ProbeSetup {
    /// Typed `ScVal` arguments passed to `__constructor` on both isolated hosts.
    pub args: Vec<ScVal>,
    /// Enable recording auth during constructor setup only; enforcing auth is
    /// always restored before probing `_`.
    pub mock_auth: bool,
}

/// Static pin policy for a single upstream SDK linker-marker manifest.
#[derive(Clone, Copy)]
pub(super) struct MarkerPolicy<'a> {
    pub label: &'static str,
    pub revision: &'static str,
    pub sdk: &'static str,
    pub manifest: &'a str,
    pub cases: &'static [&'static str],
    pub setup: fn(&str, &mut Test) -> Result<ProbeSetup>,
}

fn empty_setup(_case: &str, _test: &mut Test) -> Result<ProbeSetup> {
    Ok(ProbeSetup::default())
}

fn policies() -> [MarkerPolicy<'static>; 3] {
    [
        MarkerPolicy {
            label: "SDK 20.5.0",
            revision: pins::revision("governor"),
            sdk: "20.5.0",
            manifest: GOVERNOR_PINS,
            cases: GOVERNOR_CASES,
            setup: empty_setup,
        },
        aquarius::policy(),
        blend::policy(),
    ]
}

pub(super) fn sha256(wasm: &[u8]) -> String {
    format!("{:x}", Sha256::digest(wasm))
}

fn is_sha256_hex(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

impl<'a> MarkerPolicy<'a> {
    fn parse_manifest(&self) -> Result<BTreeMap<&'a str, &'a str>> {
        let mut expected = BTreeSet::new();
        for &case in self.cases {
            if !expected.insert(case) {
                return Err(format!("duplicate policy case {case} in {}", self.label));
            }
        }
        let mut pinned = BTreeMap::new();
        for line in self
            .manifest
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
        {
            let fields = line.split('\t').collect::<Vec<_>>();
            let [name, revision, sdk, digest] = fields.as_slice() else {
                return Err(format!("malformed {} SDK marker pin", self.label));
            };
            if *revision != self.revision || *sdk != self.sdk || !is_sha256_hex(digest) {
                return Err(format!(
                    "invalid {} SDK marker metadata for {name}",
                    self.label
                ));
            }
            if pinned.insert(*name, *digest).is_some() {
                return Err(format!(
                    "duplicate {} SDK marker pin for {name}",
                    self.label
                ));
            }
        }
        let actual: BTreeSet<&str> = pinned.keys().copied().collect();
        if actual != expected {
            return Err(format!(
                "{} SDK marker pin inventory mismatch: expected {:?}, found {:?}",
                self.label, expected, actual
            ));
        }
        Ok(pinned)
    }
}

fn lookup_policy<'a>(
    policies: &'a [MarkerPolicy<'a>],
    case: &str,
    hash: &str,
) -> Result<Option<&'a MarkerPolicy<'a>>> {
    let mut seen_cases = BTreeSet::new();
    let mut matched = None;
    for policy in policies {
        let pinned = policy.parse_manifest()?;
        for &name in pinned.keys() {
            if !seen_cases.insert(name) {
                return Err(format!("overlapping linker marker policy for {name}"));
            }
        }
        if let Some(&digest) = pinned.get(case) {
            if digest != hash {
                return Err(format!(
                    "unrecognized {} linker reference {case} {hash}",
                    policy.label
                ));
            }
            matched = Some(policy);
        }
    }
    Ok(matched)
}

struct Interface {
    exports: BTreeMap<String, FuncType>,
    spec: Vec<ScSpecEntry>,
    declared: Vec<String>,
    local_noop: bool,
}

impl Interface {
    fn read(wasm: &[u8]) -> Result<Self> {
        let mut types = vec![];
        let mut functions = vec![];
        let mut imported = 0;
        let mut names = vec![];
        let mut bodies = vec![];
        let mut spec = vec![];
        for payload in Parser::new(0).parse_all(wasm) {
            match payload.map_err(err)? {
                Payload::TypeSection(section) => {
                    for ty in section.into_iter_err_on_gc_types() {
                        types.push(ty.map_err(err)?);
                    }
                }
                Payload::ImportSection(section) => {
                    for import in section.into_imports() {
                        if let TypeRef::Func(index) | TypeRef::FuncExact(index) =
                            import.map_err(err)?.ty
                        {
                            functions.push(index);
                            imported += 1;
                        }
                    }
                }
                Payload::FunctionSection(section) => {
                    for index in section {
                        functions.push(index.map_err(err)?);
                    }
                }
                Payload::ExportSection(section) => {
                    for item in section {
                        let export = item.map_err(err)?;
                        if export.kind == ExternalKind::Func {
                            names.push((export.name, export.index as usize));
                        }
                    }
                }
                Payload::CodeSectionEntry(body) => {
                    bodies.push(
                        body.as_bytes() == [0, 0x0b] && wasm[body.range().start as usize - 1] == 2,
                    );
                }
                Payload::CustomSection(section) if section.name() == "contractspecv0" => {
                    let mut data = section.data();
                    while !data.is_empty() {
                        spec.push(
                            ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none()))
                                .map_err(err)?,
                        );
                    }
                }
                _ => (),
            }
        }
        let mut exports = BTreeMap::new();
        let mut local_noop = false;
        for (name, index) in names {
            let ty = functions
                .get(index)
                .and_then(|i| types.get(*i as usize))
                .ok_or("invalid function index")?;
            if exports.insert(name.to_owned(), ty.clone()).is_some() {
                return Err(format!("duplicate export {name}"));
            }
            if name == "_" {
                local_noop = ty.params().is_empty()
                    && ty.results().is_empty()
                    && index.checked_sub(imported).and_then(|i| bodies.get(i)) == Some(&true);
            }
        }
        spec.sort();
        if let Some(pair) = spec.windows(2).find(|p| p[0] == p[1]) {
            return Err(format!("duplicate contract spec entry: {:?}", pair[0]));
        }
        let mut declared = spec
            .iter()
            .filter_map(|entry| match entry {
                ScSpecEntry::FunctionV0(f) => Some(f.name.to_utf8_string_lossy()),
                _ => None,
            })
            .collect::<Vec<_>>();
        declared.sort();
        Ok(Self {
            exports,
            spec,
            declared,
            local_noop,
        })
    }

    fn marker(&self) -> bool {
        self.local_noop && !self.declared.iter().any(|name| name == "_")
    }

    fn internal(&self, label: &str, marker: bool, gaps: &mut Vec<String>) {
        if self.spec.is_empty() {
            gaps.push(format!("{label}: empty contract spec"));
        }
        let mut expected = self.declared.clone();
        if marker {
            println!(
                "LINKER {label}: extra raw export _ () -> (), local body 02 00 0b, absent from spec"
            );
            expected.push("_".into());
            expected.sort();
        }
        if self.exports.keys().ne(&expected) {
            gaps.push(format!(
                "{label}: exports disagree with contract spec: {:?} vs {:?}",
                self.exports.keys(),
                self.declared
            ));
        }
    }
}

fn probe(
    wasm: &[u8],
    schema: &ir::Contract,
    root: &Path,
    case: &str,
    setup: fn(&str, &mut Test) -> Result<ProbeSetup>,
) -> Result<Call> {
    let mut t = Test::new(wasm, schema, root)?;
    t.paired_meter = true;
    let cfg = setup(case, &mut t)?;
    if cfg.mock_auth {
        t.mock_auth()?;
    }
    let id = t.current.clone();
    t.invoke(&id, None, &cfg.args, CallMode::Normal)?;
    let deploy = t.calls.pop().ok_or("missing probe deployment")?;
    if !deploy.deployment || deploy.resources.is_none() {
        return Err("unmetered probe deployment".into());
    }
    // Always restore strict enforcing auth before probing `_` so the probe
    // cannot silently satisfy or mask any authorization requirement.
    t.enforce_auth(vec![])?;
    let before = t.h.get_stored_entries().map_err(err)?;
    t.invoke(&id, Some("_"), &[], CallMode::Try)?;
    let mut call = t.calls.pop().ok_or("missing linker probe")?;
    call.expectation.1 = xdr(&ScVal::Error(ScError::WasmVm(ScErrorCode::UnexpectedSize)));
    let expected = Hash(Sha256::digest(wasm).into());
    if deploy.implementation.as_ref() != Some(&expected)
        || call.implementation.as_ref() != Some(&expected)
        || deploy.id != id
        || call.id != id
    {
        return Err("linker probe ran a different target".into());
    }
    if call.deployment
        || call.success
        || call.outcome != ScVal::Error(ScError::WasmVm(ScErrorCode::UnexpectedSize))
        || !call.events.is_empty()
        || !call.auth.is_empty()
        || call.upgrade.is_some()
        || before != t.h.get_stored_entries().map_err(err)?
    {
        return Err(format!(
            "unexpected linker outcome or effects: {:?}",
            call.outcome
        ));
    }
    Ok(call)
}

fn probe_pair(
    policy: &MarkerPolicy,
    case: &str,
    soro: &Program,
    rust: &[u8],
    root: &Path,
) -> Result<evidence::Linker> {
    let a = probe(&soro.wasm, &soro.schema, root, case, policy.setup)?;
    let b = probe(rust, &soro.schema, root, case, policy.setup)?;
    if a.inputs.protocol != 30
        || a.before != b.before
        || a.inputs != b.inputs
        || a.storage != b.storage
        || a.before_code != b.before_code
        || a.code != b.code
        || a.ledger != b.ledger
        || a.id != b.id
    {
        return Err("linker probe state mismatch".into());
    }
    if a.implementation == b.implementation {
        return Err("linker probe expected distinct WASMs".into());
    }
    let x = evidence::measured(a.resources.as_ref().ok_or("missing Soro linker meter")?);
    let y = evidence::measured(
        b.resources
            .as_ref()
            .ok_or("missing reference linker meter")?,
    );
    if x.iter().zip(y).any(|(&v, limit)| v > limit) {
        return Err(format!("linker cost regression {x:?} vs {y:?}"));
    }
    Ok(evidence::Linker {
        method: "_",
        outcome: "WasmVm(UnexpectedSize)",
        costs: Costs { soro: x, sdk: y },
        soro: evidence::Observation::new(&a),
        sdk: evidence::Observation::new(&b),
    })
}

pub(super) fn check(
    case: &str,
    soro: &Program,
    rust: &[u8],
    hash: &str,
    root: &Path,
) -> Result<()> {
    check_inventory(case, soro, rust, hash, root, "reference").map(|_| ())
}

pub(super) fn check_inventory(
    case: &str,
    soro: &Program,
    rust: &[u8],
    hash: &str,
    root: &Path,
    profile: &str,
) -> Result<Option<evidence::Linker>> {
    let a = Interface::read(&soro.wasm)?;
    let b = Interface::read(rust)?;
    let manifests = soroswap::manifests(soroswap::PINS, profile)?;
    let mut policies = policies().to_vec();
    policies.extend(soroswap::policies(&manifests));
    let mut linker = None;
    compare_interfaces(&policies, case, &a, &b, hash, |policy| {
        linker = Some(probe_pair(policy, case, soro, rust, root)?);
        Ok(())
    })?;
    Ok(linker)
}

pub(super) fn check_references(
    case: &str,
    soro: &Program,
    upstream: &[u8],
    sdk: &[u8],
    root: &Path,
    profile: &str,
) -> Result<Option<evidence::Linker>> {
    let linker = check_inventory(case, soro, upstream, &sha256(upstream), root, profile)?;
    if upstream != sdk {
        check_sdk30(case, soro, sdk)?;
    } else if wasm_protocol(sdk)? != 30 {
        return Err(format!("{case}: expected SDK 30"));
    }
    Ok(linker)
}

pub(super) fn check_sdk30(case: &str, soro: &Program, sdk: &[u8]) -> Result<()> {
    // The original release owns the published spec and linker probe.
    // SDK 30 retains its sections with a global, not the old no-op function.
    if wasm_protocol(sdk)? != 30 {
        return Err(format!("{case}: expected SDK 30"));
    }
    let mut a = Interface::read(&soro.wasm)?;
    let b = Interface::read(sdk)?;
    if a.marker() {
        a.exports.remove("_");
    }
    let mut gaps = vec![];
    b.internal(case, false, &mut gaps);
    if a.exports != b.exports || a.declared != b.declared {
        gaps.push(format!("{case}: SDK 30 callable exports differ"));
    }
    if gaps.is_empty() {
        Ok(())
    } else {
        Err(gaps.join("\n"))
    }
}

fn compare_interfaces(
    policies: &[MarkerPolicy],
    case: &str,
    a: &Interface,
    b: &Interface,
    hash: &str,
    probe: impl FnOnce(&MarkerPolicy) -> Result<()>,
) -> Result<()> {
    let mut gaps = vec![];
    if a.exports != b.exports {
        gaps.push("raw function export mismatch".into());
        for (side, x, y) in [("Soro", a, b), ("SDK", b, a)] {
            for (name, ty) in &x.exports {
                if y.exports.get(name) != Some(ty) {
                    gaps.push(format!("{side} export {name:?}: {ty:?}"));
                }
            }
        }
    }
    if a.spec != b.spec {
        gaps.push("contract spec mismatch".into());
        for (side, x, y) in [("Soro", a, b), ("SDK", b, a)] {
            for entry in &x.spec {
                if y.spec.binary_search(entry).is_err() {
                    // Keep the diagnostic lossless, even for nested fields.
                    let json = serde_json::to_string(entry).map_err(err)?;
                    assert_eq!(&serde_json::from_str::<ScSpecEntry>(&json).unwrap(), entry);
                    gaps.push(format!("{side} {json}"));
                }
            }
        }
    }
    let marker = match lookup_policy(policies, case, hash) {
        Ok(Some(policy)) if a.marker() && b.marker() => match probe(policy) {
            Ok(()) => true,
            Err(e) => {
                gaps.push(e);
                false
            }
        },
        Ok(Some(policy)) => {
            gaps.push(format!("expected matching {} linker markers", policy.label));
            false
        }
        Ok(None) => false,
        Err(e) => {
            gaps.push(e);
            false
        }
    };
    a.internal(&format!("{case} Soro"), marker, &mut gaps);
    b.internal(&format!("{case} reference"), marker, &mut gaps);
    if gaps.is_empty() {
        Ok(())
    } else {
        Err(gaps.join("\n"))
    }
}

#[test]
fn only_paired_pinned_local_noops_can_be_linker_markers() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, FunctionSection, ImportSection, Module,
        TypeSection, ValType,
    };
    fn module(name: &str, params: &[ValType], body: Option<&[u8]>) -> Interface {
        let mut m = Module::new();
        let mut types = TypeSection::new();
        types.ty().function(params.iter().copied(), []);
        m.section(&types);
        if body.is_some() {
            m.section(FunctionSection::new().function(0));
        } else {
            m.section(ImportSection::new().import(
                "env",
                "_",
                wasm_encoder::EntityType::Function(0),
            ));
        }
        m.section(ExportSection::new().export(name, ExportKind::Func, 0));
        if let Some(bytes) = body {
            m.section(CodeSection::new().raw(bytes));
        }
        let mut interface = Interface::read(&m.finish()).unwrap();
        interface
            .spec
            .push(ScSpecEntry::UdtStructV0(Default::default()));
        interface
    }
    let case = "governor_admin";
    let hash = GOVERNOR_PINS
        .lines()
        .find(|l| l.starts_with("governor_admin\t"))
        .unwrap()
        .rsplit('\t')
        .next()
        .unwrap();
    let policies = policies();
    let noop = Some([0, 0x0b].as_slice());
    let good = module("_", &[], noop);
    let accept = |_: &MarkerPolicy| Ok(());
    compare_interfaces(&policies, case, &good, &good, hash, accept).unwrap();
    assert!(
        compare_interfaces(&policies, case, &good, &good, hash, |_| {
            Err("higher cost".into())
        })
        .is_err()
    );
    assert!(compare_interfaces(&policies, case, &good, &good, "unknown", accept).is_err());
    assert!(compare_interfaces(&policies, "other", &good, &good, hash, accept).is_err());
    let mut declared = module("_", &[], noop);
    declared.declared.push("_".into());
    for bad in [
        module("other", &[], noop),
        module("_", &[ValType::I64], noop),
        module("_", &[], Some(&[0, 1, 0x0b])),
        module("_", &[], Some(&[0, 0, 0x0b])),
        module("_", &[], None),
        declared,
    ] {
        for (a, b) in [(&bad, &good), (&good, &bad), (&bad, &bad)] {
            assert!(
                compare_interfaces(&policies, case, a, b, hash, |_| {
                    panic!("invalid marker reached host")
                })
                .is_err()
            );
        }
    }
}

#[test]
fn manifest_bijection_rejects_missing_extra_duplicate_and_mismatched_rows() {
    let valid_digest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let alt_digest = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";
    // Committed Governor manifest satisfies exact 5-case bijection.
    assert_eq!(policies()[0].parse_manifest().unwrap().len(), 5);

    let mk = |manifest: &'static str, cases: &'static [&'static str]| MarkerPolicy {
        label: "test",
        revision: "rev1",
        sdk: "22.0.6",
        manifest,
        cases,
        setup: empty_setup,
    };

    let good = mk(
        "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
         case_b\trev1\t22.0.6\tfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210\n",
        &["case_a", "case_b"],
    );
    assert!(
        lookup_policy(&[good], "case_a", valid_digest)
            .unwrap()
            .is_some()
    );
    assert!(lookup_policy(
        &[mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        )],
        "unlisted",
        valid_digest,
    )
    .unwrap()
    .is_none());
    // Wrong hash for a listed case fails closed.
    assert!(lookup_policy(
        &[mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        )],
        "case_a",
        alt_digest,
    )
    .is_err());

    // Missing case, extra case, duplicate manifest row, duplicate policy case,
    // wrong revision, wrong SDK, bad digest, malformed row must all fail.
    let bad_policies = [
        mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a", "case_b"],
        ),
        mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
             case_b\trev1\t22.0.6\tfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210\n",
            &["case_a"],
        ),
        mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\
             case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        ),
        mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a", "case_a"],
        ),
        mk(
            "case_a\trev2\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        ),
        mk(
            "case_a\trev1\t20.5.0\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        ),
        mk("case_a\trev1\t22.0.6\tnot-a-sha256\n", &["case_a"]),
        mk("case_a\trev1\t22.0.6\n", &["case_a"]),
    ];
    for bad in bad_policies {
        assert!(bad.parse_manifest().is_err());
    }
    // Overlapping cases across policies must fail closed.
    let overlap = [
        mk(
            "case_a\trev1\t22.0.6\t0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n",
            &["case_a"],
        ),
        mk(
            "case_a\trev1\t22.0.6\tfedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210\n",
            &["case_a"],
        ),
    ];
    assert!(lookup_policy(&overlap, "case_a", valid_digest).is_err());
}

#[test]
fn probe_pair_supports_typed_constructor_args_and_dependencies_and_enforces_checks() {
    let dir = std::env::temp_dir().join(format!("soro-abi-probe-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("dep.soro"),
        "contract Dep { pub fn id() -> u32 { return 7 } }",
    )
    .unwrap();

    std::fs::write(
        dir.join("soro.build.json"),
        r#"{"linker_marker":["Sample"]}"#,
    )
    .unwrap();
    let light_src = "contract Sample {
        instance owner: Address
        instance fee: u32
        instance dep_hash: Bytes
        init(admin: Address, bps: u32, hash: Bytes) {
            auth admin
            write owner = admin
            write fee = bps
            write dep_hash = hash
        }
        pub fn ping() -> u32 { return read fee ?? 0 }
    }";
    let heavy_src = "contract Sample {
        instance owner: Address
        instance fee: u32
        instance dep_hash: Bytes
        init(admin: Address, bps: u32, hash: Bytes) {
            auth admin
            write owner = admin
            write fee = bps
            write dep_hash = hash
        }
        pub fn ping() -> u32 { return read fee ?? 0 }
        pub fn extra(a: u32, b: u32, c: u32, d: u32) -> u32 {
            return a + b + c + d + a * 3 + b * 5 + c * 7 + d * 11
        }
    }";
    let diff_state_src = "contract Sample {
        instance owner: Address
        instance fee: u32
        instance dep_hash: Bytes
        init(admin: Address, bps: u32, hash: Bytes) {
            auth admin
            write owner = admin
            write fee = bps + 1
            write dep_hash = hash
        }
        pub fn ping() -> u32 { return read fee ?? 0 }
    }";

    let compile = |src: &str| {
        let c = syntax::parse(src, &dir).unwrap();
        compile_contract(c).unwrap()
    };
    let light = compile(light_src);
    let heavy = compile(heavy_src);
    let diff_state = compile(diff_state_src);

    fn typed_setup(_case: &str, test: &mut Test) -> Result<ProbeSetup> {
        let dep_id = contract([9; 32]);
        let dep = test.dependency("dep.soro")?;
        test.deploy_dependency(&dep_id, &dep, &[], CallMode::Normal)?;
        let dep_hash = test.upload_dependency("dep.soro")?;
        Ok(ProbeSetup {
            args: vec![address(&contract([1; 32])), ScVal::U32(100), dep_hash],
            mock_auth: true,
        })
    }
    fn no_auth_setup(_case: &str, test: &mut Test) -> Result<ProbeSetup> {
        let dep_hash = test.upload_dependency("dep.soro")?;
        Ok(ProbeSetup {
            args: vec![address(&contract([1; 32])), ScVal::U32(100), dep_hash],
            mock_auth: false,
        })
    }
    fn wrong_args_setup(_case: &str, _test: &mut Test) -> Result<ProbeSetup> {
        Ok(ProbeSetup {
            args: vec![ScVal::U32(1)],
            mock_auth: true,
        })
    }

    let policy = |setup| MarkerPolicy {
        label: "test",
        revision: "rev1",
        sdk: "22.0.6",
        manifest: "",
        cases: &[],
        setup,
    };

    // A dependency upload can lose observations before the next invocation
    // clears the counters. The marker gate must already be active in setup.
    let failure = probe(&light.wasm, &light.schema, &dir, "sample", |case, t| {
        t.h.set_shadow_budget_limits(1, 40 * 1024 * 1024)
            .map_err(err)?;
        no_auth_setup(case, t)
    })
    .err()
    .expect("shadow-exhausted marker setup passed");
    assert!(
        failure.contains("dep.soro: incomplete host observations"),
        "{failure}"
    );

    // Lighter Soro vs heavier Reference with typed constructor args + dependencies passes.
    probe_pair(&policy(typed_setup), "sample", &light, &heavy.wasm, &dir).unwrap();
    // Reversed (heavier Soro vs lighter Reference) fails cost gate.
    assert!(
        probe_pair(&policy(typed_setup), "sample", &heavy, &light.wasm, &dir)
            .unwrap_err()
            .contains("linker cost regression")
    );
    // Identical WASMs fail distinct-WASM gate.
    assert!(
        probe_pair(&policy(typed_setup), "sample", &light, &light.wasm, &dir)
            .unwrap_err()
            .contains("distinct WASMs")
    );
    // Divergent post-constructor state fails state check.
    assert!(
        probe_pair(
            &policy(typed_setup),
            "sample",
            &light,
            &diff_state.wasm,
            &dir,
        )
        .unwrap_err()
        .contains("state mismatch")
    );
    // Missing mock_auth fails constructor auth check.
    assert!(probe_pair(&policy(no_auth_setup), "sample", &light, &heavy.wasm, &dir).is_err());
    // Wrong constructor args fail deployment.
    assert!(
        probe_pair(
            &policy(wrong_args_setup),
            "sample",
            &light,
            &heavy.wasm,
            &dir,
        )
        .is_err()
    );

    let _ = std::fs::remove_dir_all(&dir);
}
