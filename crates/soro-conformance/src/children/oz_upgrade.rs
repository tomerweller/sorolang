//! Pinned OZ registry: canonical comparison and separate historical diagnostics.
use super::*;
mod boundaries;
mod coverage;
mod evidence;

const ROLES: [&str; 4] = ["0.1.0", "0.1.1", "soro", "sdk30"];
const TIMING: usize = 3;
const CANONICAL: usize = 1;

fn registry_pins() -> [&'static str; 4] {
    [
        pins::sha256("oz_verifier_0_1_0"),
        pins::sha256("oz_verifier_0_1_1"),
        pins::sha256("oz_verifier_soro"),
        pins::sha256("oz_verifier_sdk30"),
    ]
}
const REGISTER: &str = "register_verification_key";
const UPDATE: &str = "update_verification_key";
const GET: &str = "get_verification_key";
const VERIFY: &str = "verify_proof";
const CIRCUIT: ScVal = ScVal::U32(0);
const LIMITS: [u64; 2] = [100_000_000, 40 * 1024 * 1024];

pub(crate) fn check_pair(case: &str, sdk_hash: &str, soro: &[u8]) {
    if case != "examples/confidential/verifier" {
        return;
    }
    let root = repo_path("target/reference/matched").join(case);
    let pins = registry_pins();
    assert_eq!(sdk_hash, pins[CANONICAL]);
    assert_eq!(
        abi::sha256(&std::fs::read(root.join("upstream.wasm")).unwrap()),
        sdk_hash
    );
    assert_eq!(abi::sha256(soro), pins[2]);
    assert_eq!(
        abi::sha256(&std::fs::read(root.join("historical/0.1.0/reference.wasm")).unwrap()),
        pins[0]
    );
    assert_eq!(
        abi::sha256(&std::fs::read(root.join("provenance.json")).unwrap()),
        pins::sha256("oz_verifier_provenance")
    );
}

fn stock(host: &Host) {
    host.with_budget(|b| b.reset_default()).unwrap();
    let b = host.budget_cloned();
    assert_eq!(
        [
            b.get_cpu_insns_remaining().unwrap(),
            b.get_mem_bytes_remaining().unwrap()
        ],
        LIMITS
    );
}

fn artifact(path: &str) -> Vec<u8> {
    let root = std::env::var_os("OZ_OUT").unwrap_or_else(|| "target/oz-upgrade".into());
    std::fs::read(repo_path(root).join(path)).unwrap()
}

fn fixture(name: &str, file: &str) -> Vec<u8> {
    let output = std::process::Command::new("git")
        .arg("--no-replace-objects")
        .arg("-C")
        .arg(repo_path("target/nethermind"))
        .args([
            "show",
            &format!(
                "{}:circuits/{name}/fixtures/{file}",
                pins::revision("nethermind")
            ),
        ])
        .output()
        .unwrap();
    assert!(output.status.success());
    output.stdout
}

fn bytes(data: &[u8]) -> ScVal {
    ScVal::Bytes(data.to_vec().try_into().unwrap())
}

fn addr(n: u8) -> ScVal {
    address(&contract([n; 32]))
}

struct Audit {
    program: Program,
    historical: Vec<u8>,
    canonical: Vec<u8>,
    timing: Vec<u8>,
    scenario: RefCell<String>,
    failures: RefCell<Findings>,
    evidence: RefCell<evidence::Journal>,
}

#[derive(Default, serde::Serialize)]
struct Findings {
    canonical: Vec<String>,
    historical: Vec<String>,
}

impl Findings {
    fn for_reference(&mut self, index: usize) -> &mut Vec<String> {
        if index == 0 {
            &mut self.historical
        } else {
            &mut self.canonical
        }
    }
}

impl Audit {
    fn new(suite: &str) -> Self {
        let root = work_root();
        let src = include_str!("../../../../examples/openzeppelin/confidential/verifier.soro");
        let schema = syntax::parse(src, root).unwrap();
        let program = compile_contract(schema).unwrap();
        let reference = repo_path("target/reference/matched/examples/confidential/verifier");
        let load = |version: &str, path: &str| {
            let matched = std::fs::read(reference.join(path)).unwrap();
            let built = artifact(&format!(
                "{version}/wasm/confidential_verifier_example.wasm"
            ));
            assert!(matched == built, "mismatched {version} reference");
            matched
        };
        println!("REFERENCE canonical=0.1.1 (local upgrade) historical=0.1.0");
        let audit = Self {
            program,
            historical: load(ROLES[0], "historical/0.1.0/reference.wasm"),
            canonical: load(ROLES[CANONICAL], "upstream.wasm"),
            timing: std::fs::read(reference.join("reference.wasm")).unwrap(),
            scenario: RefCell::default(),
            failures: RefCell::default(),
            evidence: RefCell::new(evidence::Journal::new(suite)),
        };
        let sizes = audit
            .modules()
            .map(|wasm| wasm_bytes::measure(wasm).unwrap());
        check_pair(
            "examples/confidential/verifier",
            &sizes[CANONICAL].sha256,
            &audit.program.wasm,
        );
        println!("OZ_BYTES {sizes:?}");
        assert!(sizes[2].full <= sizes[CANONICAL].full);
        assert!(sizes[2].core <= sizes[CANONICAL].core);
        assert!(sizes[2].full <= sizes[TIMING].full && sizes[2].core <= sizes[TIMING].core);
        let pins = registry_pins();
        for (i, wasm) in audit.modules().into_iter().enumerate() {
            let hash = abi::sha256(wasm);
            assert_eq!(hash, pins[i]);
            assert_eq!(wasm_protocol(wasm).unwrap(), if i < 2 { 28 } else { 30 });
            if i == TIMING {
                abi::check("oz_upgrade", &audit.program, wasm, pins[i], root).unwrap();
                continue;
            }
            audit.evidence.borrow_mut().modules.push((ROLES[i], hash));
            if i < 2 {
                let comparison = abi::check("oz_upgrade", &audit.program, wasm, pins[i], root);
                if comparison.is_ok() {
                    audit.evidence.borrow_mut().abi_matches.push(ROLES[i]);
                }
                if let Err(e) = comparison {
                    audit
                        .failures
                        .borrow_mut()
                        .for_reference(i)
                        .push(format!("{} {e}", ROLES[i]));
                }
            }
        }
        audit
    }

    fn modules(&self) -> [&[u8]; 4] {
        [
            &self.historical,
            &self.canonical,
            &self.program.wasm,
            &self.timing,
        ]
    }

    fn fresh_hosts(&self) -> RegistryHosts<'_> {
        let hosts = self.modules().map(|wasm| {
            let mut t = Test::new(wasm, &self.program.schema, Path::new(".")).unwrap();
            t.paired_meter = true;
            t.raw = Some(Default::default());
            t.h.enable_debug().unwrap();
            t.mock_auth().unwrap();
            t
        });
        RegistryHosts { audit: self, hosts }
    }

    fn deploy(&self, label: &str) -> RegistryHosts<'_> {
        let mut hosts = self.fresh_hosts();
        hosts.call(label, "", &[addr(1), addr(2)], Some(ScVal::Void));
        hosts
    }

    fn finish(self, scenario: &str) {
        // Pin the ordered canonical scenario independently of the cost counters.
        // Omitting even one diagnostic frame or changing its target must fail.
        assert_eq!(
            abi::sha256(self.scenario.borrow().as_bytes()),
            scenario,
            "incomplete or altered canonical scenario"
        );
        self.check_gaps();
    }

    fn check_gaps(&self) {
        self.evidence.borrow_mut().finish();
        let gaps = self.failures.borrow();
        // The original lock remains a diagnostic control, never a fallback.
        // Preserve every finding for the separate historical comparison.
        println!("OZ_FINDINGS {}", serde_json::to_string(&*gaps).unwrap());
        assert!(
            gaps.canonical.is_empty(),
            "{} canonical gaps, {} historical gaps",
            gaps.canonical.len(),
            gaps.historical.len()
        );
    }
}

struct RegistryHosts<'a> {
    audit: &'a Audit,
    hosts: [Test<'a>; 4],
}

fn summary(v: &ScVal) -> String {
    match v {
        ScVal::Bytes(b) => abi::sha256(b.0.as_slice()),
        _ => format!("{v:?}"),
    }
}

impl RegistryHosts<'_> {
    fn call(&mut self, label: &str, method: &str, args: &[ScVal], expected: Option<ScVal>) {
        let calls = self.invoke_registry(method, args);
        self.compare(label, calls, expected);
    }

    fn invoke_registry(&mut self, method: &str, args: &[ScVal]) -> [Call; 4] {
        self.hosts.each_mut().map(|t| {
            stock(&t.h);
            let id = t.current.clone();
            t.invoke(
                &id,
                (!method.is_empty()).then_some(method),
                args,
                CallMode::Try,
            )
            .unwrap();
            let mut c = t.calls.pop().unwrap();
            coverage::check_frames(t, &mut c);
            assert_eq!(c.implementation, Some(Hash(Sha256::digest(t.wasm).into())));
            assert_eq!(c.id, id);
            assert_eq!(c.deployment, method.is_empty());
            assert_eq!(
                c.name,
                if method.is_empty() {
                    "__constructor"
                } else {
                    method
                }
            );
            assert_eq!(c.args, args);
            assert!(c.upgrade.is_none());
            coverage::registry_effects(&c);
            c
        })
    }

    fn compare(&self, label: &str, calls: [Call; 4], expected: Option<ScVal>) {
        let mut findings = Findings::default();
        let want = expected.as_ref().expect("missing expected result");
        let outcomes = self
            .audit
            .evidence
            .borrow()
            .expectations(label, &calls, want);
        let counters = calls
            .each_ref()
            .map(|c| costs(c.resources.as_ref().unwrap()));
        for (i, c) in calls[..TIMING].iter().enumerate() {
            let role = ROLES[i];
            let name = &c.name;
            let result = summary(&c.outcome);
            let row = format!(
                "ROW\t{label}\t{name}\t{role}\t{result}\t{}\t{}\t{}",
                c.success,
                c.auth.len(),
                c.events.len(),
            );
            println!("{row}\t{:?}", counters[i]);
            if i == CANONICAL {
                self.audit
                    .scenario
                    .borrow_mut()
                    .push_str(&format!("{row}\n"));
            }
            assert!(counters[i][0] > 0 && counters[i][1] > 0);
            for (j, frame) in c.nested.iter().enumerate() {
                let method = frame.identity.1.to_utf8_string_lossy();
                let input = abi::sha256(&frame.data.to_xdr(Limits::none()).unwrap());
                let row = format!(
                    "FRAME\t{label}/{j}\t{method}\t{role}\t{input}\t{}\t{}\t{}",
                    !frame.failed, frame.depth, frame.identity.0
                );
                println!("{row}\t{:?}", frame.counters);
                // The original ordered row digest predates deployment children.
                // Check every such child independently in check_frames, and
                // include it in the evidence and the per-dimension gate below.
                if i == CANONICAL && !c.deployment {
                    self.audit
                        .scenario
                        .borrow_mut()
                        .push_str(&format!("{row}\n"));
                }
            }
            let want = &outcomes[i];
            if want != &c.outcome || c.success == matches!(want, ScVal::Error(_)) {
                findings.for_reference(i).push(format!(
                    "{label}/{name} {role} expected {} got {result}",
                    summary(want)
                ));
            }
            if !c.success {
                assert_eq!(c.before, c.storage);
                assert_eq!(c.before_code, c.code);
            }
        }
        for (a, b) in [(0, 1), (0, 2), (1, 2), (CANONICAL, TIMING)] {
            let gaps = findings.for_reference(a);
            let (x, y) = (&calls[a], &calls[b]);
            let tag = format!("{label}/{} {}→{}", x.name, ROLES[a], ROLES[b]);
            macro_rules! same {
                ($($field:ident),+) => {$(
                    if x.$field != y.$field {
                        gaps.push(format!("{tag} {}", stringify!($field)));
                    }
                )+};
            }
            same!(
                deployment,
                id,
                ledger,
                name,
                args,
                before,
                before_code,
                storage,
                code,
                auth,
                events,
                upgrade
            );
            // Distinct role expectations were checked individually above.
            // Even agreement is a mismatch if one side changed its result.
            if b == TIMING || outcomes[a] == outcomes[b] {
                same!(success, outcome);
            }
            if x.nested.len() != y.nested.len() {
                gaps.push(format!("{tag} nested count"));
            }
            for (j, (l, r)) in x.nested.iter().zip(&y.nested).enumerate() {
                if (&l.identity, l.depth, &l.caller, l.failed, &l.data)
                    != (&r.identity, r.depth, &r.caller, r.failed, &r.data)
                {
                    gaps.push(format!("{tag} nested {j} invocation"));
                }
                // Only the exact dual vectors in PARITY.md are admissible.
                // Journal::write also checks the full three-role record,
                // even on unexpected agreement or a decrease.
                if b == TIMING {
                    // The two Rust builds must agree on behavior. The SDK 30
                    // cost comparison against Soro is gated in oz_gate.py.
                    continue;
                }
                if a == CANONICAL && j == 2 && self.audit.evidence.borrow().clawback() {
                    assert_eq!(l.counters, evidence::OZ_TRANSFER);
                    assert_eq!(r.counters, evidence::SORO_TRANSFER);
                    continue;
                }
                let over: Vec<_> = (0..16).filter(|&k| r.counters[k] > l.counters[k]).collect();
                if !over.is_empty() {
                    gaps.push(format!("{tag} nested {j} higher dimensions {over:?}"));
                }
            }
            if b == TIMING {
                continue;
            }
            let over: Vec<_> = (0..16)
                .filter(|&k| counters[b][k] > counters[a][k])
                .collect();
            if !over.is_empty() {
                gaps.push(format!("{tag} higher dimensions {over:?}"));
            }
        }
        self.audit
            .evidence
            .borrow_mut()
            .write(label, &self.hosts, &calls, &outcomes, &findings);
        let mut all = self.audit.failures.borrow_mut();
        all.canonical.extend(findings.canonical);
        all.historical.extend(findings.historical);
    }

    fn key(&mut self, label: &str, method: &str, vk: &[u8]) {
        self.call(
            label,
            method,
            &[CIRCUIT, bytes(vk), addr(2)],
            Some(ScVal::Void),
        );
        self.call(label, GET, &[CIRCUIT], Some(bytes(vk)));
    }

    fn verify(&mut self, label: &str, pi: &[u8], proof: &[u8], expected: ScVal) {
        self.call(
            label,
            VERIFY,
            &[CIRCUIT, bytes(pi), bytes(proof)],
            Some(expected),
        );
    }
}

#[test]
#[ignore = "requires locked OZ builds and committed registry keys"]
fn registry_coverage() {
    coverage::run();
}

#[test]
#[ignore = "requires separate locked OZ builds and pinned fixture Git objects"]
fn registry_vectors() {
    vectors("registry_vectors");
}

// The control workload includes an independent occurrence of every vector.
// Preserve both deployments and their measured constructor children.
#[test]
#[ignore = "requires separate locked OZ builds and pinned fixture Git objects"]
fn registry_control_vectors() {
    vectors("registry_control_vectors");
}

fn vectors(suite: &str) {
    let audit = Audit::new(suite);
    for name in [
        "simple_circuit",
        "small_circuit",
        "fib_chain",
        "identity",
        "many_pubs",
        "lookup_heavy",
        "range_heavy",
        "tornado",
        "recursive",
    ] {
        let mut t = audit.deploy(name);
        let key = fixture(name, "vk");
        let pi = fixture(name, "public_inputs");
        let proof = fixture(name, "non_zk.proof");
        println!(
            "FIXTURE {name} {} {} {}",
            abi::sha256(&key),
            abi::sha256(&pi),
            abi::sha256(&proof)
        );
        t.key(name, REGISTER, &key);
        t.verify(name, &pi, &proof, ScVal::Bool(name != "recursive"));
    }
    audit.finish("07f04389d18485497ef2dff2f21d9df562f4f9de723a9748d88a1573e53f057e");
}

fn error(n: u32) -> ScVal {
    ScVal::Error(ScError::Contract(n))
}

#[test]
#[ignore = "local three-way peer fixture, empty and zero32 controls"]
fn registry_infinity_short_inputs() {
    let audit = Audit::new("registry_infinity_short_inputs");
    let mut t = audit.deploy("peer-infinity");
    let mut vk = fixture("simple_circuit", "vk");
    for (method, fill) in [(REGISTER, 0), (UPDATE, 255)] {
        vk[32..96].fill(fill);
        let label = format!("peer-infinity-{fill:02x}");
        t.key(&label, method, &vk);
        t.verify(&format!("{label}/empty"), &[], &[], error(3403));
        t.verify(&format!("{label}/zero32"), &[0; 32], &[0; 32], error(3403));
    }
    audit.finish("44e9a914a6e1bcb83f265679c9eec85599c93a633ab9128dcb01036e01b997dc");
}

#[test]
#[ignore = "requires separate locked OZ builds and pinned fixture Git objects"]
fn registry_lifecycle() {
    let audit = Audit::new("registry_lifecycle");
    let mut t = audit.deploy("roles");
    let key = fixture("simple_circuit", "vk");
    let next = fixture("tornado", "vk");
    let args = [CIRCUIT, bytes(&key), addr(2)];
    t.call("absent", GET, &[CIRCUIT], Some(error(3401)));
    t.verify("absent", &[], &[], error(3401));
    t.call("absent", UPDATE, &args, Some(error(3401)));
    for method in [REGISTER, UPDATE] {
        t.call(
            "not-manager",
            method,
            &[CIRCUIT, bytes(&next), addr(1)],
            Some(error(2000)),
        );
        for h in &t.hosts {
            h.enforce_auth(vec![]).unwrap();
        }
        t.call(
            "unsigned",
            method,
            &[CIRCUIT, bytes(&next), addr(2)],
            Some(ScVal::Error(ScError::Auth(ScErrorCode::InvalidAction))),
        );
        for h in &t.hosts {
            h.mock_auth().unwrap();
        }
        t.key(
            "manager",
            method,
            if method == REGISTER { &key } else { &next },
        );
        t.call("duplicate", REGISTER, &args, Some(error(3400)));
    }
    t.verify(
        "replacement",
        &fixture("tornado", "public_inputs"),
        &fixture("tornado", "non_zk.proof"),
        ScVal::Bool(true),
    );
    let invalid = ScVal::Error(ScError::WasmVm(ScErrorCode::InvalidAction));
    t.call(
        "invalid-type",
        GET,
        &[ScVal::U32(99)],
        Some(invalid.clone()),
    );
    t.call("bad-argument", GET, &[ScVal::Void], Some(invalid));
    audit.finish("e47561199c33672b7ebfff514c6754125616931e2ac26f40e33424e3f53d3f22");
}

#[test]
#[ignore = "requires separate locked OZ builds and pinned fixture Git objects"]
fn registry_controls() {
    let audit = Audit::new("registry_controls");
    let mut t = audit.deploy("controls");
    let key = fixture("simple_circuit", "vk");
    let pi = fixture("simple_circuit", "public_inputs");
    let proof = fixture("simple_circuit", "non_zk.proof");
    assert_eq!((key.len(), pi.len(), proof.len()), (1760, 32, 14592));
    t.key("controls", REGISTER, &key);
    let reject = ScVal::Bool(false);
    t.verify("short", &pi, &proof[..14591], reject.clone());
    t.verify("long", &pi, &[&proof[..], &[0]].concat(), reject.clone());
    let modulus = hex("30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001").unwrap();
    let mut changed = pi.clone();
    changed[31] ^= 1;
    for (name, input) in [
        ("missing", &[][..]),
        ("unaligned", &pi[1..]),
        ("extra", &[0; 64]),
        ("modulus", &modulus),
        ("changed", &changed),
    ] {
        t.verify(name, input, &proof, reject.clone());
    }
    for at in [511, 526, 561, 1567, 8735, 13471, 14335] {
        let mut bad = proof.clone();
        bad[at] ^= 128;
        t.verify(&format!("mutation-{at}"), &pi, &bad, reject.clone());
    }
    for at in [0, 1536, 8448, 8704, 13440, 14304] {
        let mut bad = proof.clone();
        bad[at..at + 32].copy_from_slice(&modulus);
        t.verify(&format!("modulus-{at}"), &pi, &bad, reject.clone());
    }
    for at in (512..1536)
        .chain(9984..13440)
        .chain(14336..14592)
        .step_by(128)
    {
        for fill in [0, 255] {
            let mut bad = proof.clone();
            bad[at..at + 128].fill(fill);
            t.verify(
                &format!("proof-infinity-{at}-{fill}"),
                &pi,
                &bad,
                reject.clone(),
            );
        }
    }
    for at in [512, 9984, 13312, 14336, 14464] {
        let mut bad = proof.clone();
        bad[at..at + 128].copy_from_slice(&proof[640..768]);
        t.verify(&format!("wrong-point-{at}"), &pi, &bad, reject.clone());
    }
    let mut invalid = |label: &str, bad: &[u8]| {
        t.key(label, UPDATE, bad);
        t.verify(label, &pi, &proof, error(3403));
    };
    invalid("key-short", &key[..1759]);
    invalid("key-long", &[&key[..], &[0]].concat());
    for (at, value) in [(0, 0u64), (8, 0), (8, 29), (16, 15), (24, u64::MAX)] {
        let mut bad = key.clone();
        bad[at..at + 8].copy_from_slice(&value.to_be_bytes());
        invalid(&format!("header-{at}-{value}"), &bad);
    }
    for at in (32..1760).step_by(64) {
        for fill in [0, 255, 1] {
            let mut bad = key.clone();
            bad[at..at + 64].fill(fill);
            invalid(&format!("key-point-{at}-{fill}"), &bad);
        }
    }
    let mut wrong = key.clone();
    wrong.copy_within(96..160, 32);
    t.key("substitute", UPDATE, &wrong);
    t.verify("substitute", &pi, &proof, reject);
    audit.finish("a3e8449847c495d34ef43f468dfc7853d8ee98545a12f3cefe9f96630b9eb6cb");
}

#[test]
#[ignore = "requires separate locked OZ builds and pinned fixture Git objects"]
fn registry_stock_depths() {
    let audit = Audit::new("registry_stock_depths");
    // Same late-rejection construction as the direct verifier owner's gate.
    let mut proof = fixture("simple_circuit", "non_zk.proof");
    proof[1536..9984].fill(0);
    proof[13440..14336].fill(0);
    for (log, count, offset) in [
        (1, 0, 2),
        (24, 0, 1),
        (25, 0, 1),
        (26, 0, 1),
        (27, 0, 1),
        (28, 0, 1),
        (28, 0, 1 << 28),
        (28, 128, 1),
    ] {
        let label = format!("depth-{log}-{count}-{offset}");
        let mut t = audit.deploy(&label);
        let mut key = fixture("simple_circuit", "vk");
        for (slot, value) in key
            .chunks_exact_mut(8)
            .zip([1u64 << log, log, 16 + count, offset])
        {
            slot.copy_from_slice(&value.to_be_bytes());
        }
        let pi = vec![0; count as usize * 32];
        assert_eq!((key.len(), proof.len()), (1760, 14592));
        t.key(&label, REGISTER, &key);
        t.verify(&label, &pi, &proof, ScVal::Bool(false));
        t.call(
            &format!("{label}-after"),
            GET,
            &[CIRCUIT],
            Some(bytes(&key)),
        );
    }
    audit.finish("5b732ec1e0f125b45f165fc5f8ac86637af33c9d2b0c6cee86e18e818c62c4ea");
}

fn oz_vk_committed(name: &str) -> Vec<u8> {
    artifact(&format!(
        "0.1.0/packages/confidential/circuits/vks/{name}.vk.bin"
    ))
}

fn oz_vk_json_committed(name: &str) -> Vec<u8> {
    artifact(&format!(
        "0.1.0/packages/confidential/circuits/vks/{name}.vk.json"
    ))
}

fn verify_independent_oz_vks() {
    let mut cases = vec!["register_operator".to_owned()];
    let mut keys = Vec::new();
    for name in [
        "register",
        "withdraw",
        "transfer",
        "set_spender",
        "spender_transfer",
        "clawback",
    ] {
        let committed_bin = oz_vk_committed(name);
        keys.extend_from_slice(&committed_bin);
        cases.extend([format!("{name}_fixture"), format!("{name}_token")]);
        let generated_bin = std::fs::read(repo_path(format!(
            "conformance/oz-fixtures/gen/{name}/{name}.vk.bin"
        )))
        .unwrap();
        let keccak_bin = std::fs::read(repo_path(format!(
            "conformance/oz-fixtures/gen/{name}_keccak/vk"
        )))
        .unwrap();
        assert_eq!(committed_bin.len(), 1760, "{name} vk.bin length");
        assert_eq!(
            committed_bin, generated_bin,
            "{name} independently generated vk.bin mismatch"
        );
        assert_eq!(
            committed_bin, keccak_bin,
            "{name} independently generated keccak vk mismatch"
        );
        let committed_json = oz_vk_json_committed(name);
        let generated_json = std::fs::read(repo_path(format!(
            "conformance/oz-fixtures/gen/{name}/vk_fields.json"
        )))
        .unwrap();
        assert_eq!(
            committed_json, generated_json,
            "{name} independently generated vk.json mismatch"
        );
        println!(
            "VK_VERIFIED\t{name}\t{}\t{}",
            abi::sha256(&committed_bin),
            abi::sha256(&committed_json)
        );
    }
    assert_eq!(
        abi::sha256(&keys),
        "1d1aa9bda27b6850130c342b6d49e701f269ec3241854dfa107e8da583aef6a0"
    );
    cases.sort();
    let mut hash = Sha256::new();
    for case in cases {
        let (pi, proof) = oz_proof(&case);
        hash.update(case.as_bytes());
        hash.update([0]);
        hash.update(pi);
        hash.update(proof);
    }
    assert_eq!(
        format!("{:x}", hash.finalize()),
        "dcf9b79f403bf9acc0114f42bc1b14402ce1e187bf53e3beec90194160cef09f"
    );
}

fn oz_proof(case: &str) -> (Vec<u8>, Vec<u8>) {
    let dir = repo_path("conformance/oz-fixtures/proofs").join(case);
    let pi = std::fs::read(dir.join("public_inputs")).unwrap();
    let proof = std::fs::read(dir.join("proof")).unwrap();
    assert_eq!(proof.len(), 14592);
    (pi, proof)
}

fn sc_map(entries: Vec<(&str, ScVal)>) -> ScVal {
    let mut items: Vec<_> = entries
        .into_iter()
        .map(|(k, v)| ScMapEntry {
            key: symbol(k).unwrap(),
            val: v,
        })
        .collect();
    items.sort_by(|a, b| a.key.cmp(&b.key));
    ScVal::Map(Some(ScMap(items.try_into().unwrap())))
}

fn xdr_bytes(val: &ScVal) -> ScVal {
    bytes(&val.to_xdr(Limits::none()).unwrap())
}

fn account_addr(pk: [u8; 32]) -> ScVal {
    ScVal::Address(ScAddress::Account(AccountId(
        PublicKey::PublicKeyTypeEd25519(Uint256(pk)),
    )))
}

fn normalize_verifier_snapshot(
    storage: &mut Storage,
    code: &mut Code,
    verifier_id: &ContractId,
    expected_hash: &Hash,
) {
    let key = LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(verifier_id.clone()),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    });
    if let Some((ScVal::ContractInstance(instance), Some(_))) = storage.get_mut(&key) {
        let ContractExecutable::Wasm(hash) = &mut instance.executable else {
            panic!("verifier instance not wasm");
        };
        assert_eq!(hash, expected_hash, "verifier executable hash mismatch");
        *hash = [0; 32].into();
    } else {
        panic!("missing verifier instance or TTL");
    }
    // The sole varying code key has already been authenticated. Preserve
    // its own TTL independently of every child, including the current root.
    let ttl = code
        .remove(&Some(expected_hash.clone()))
        .expect("missing verifier code");
    assert!(ttl.is_some());
    assert!(code.insert(Some(Hash([0; 32])), ttl).is_none());
}

#[test]
#[ignore = "requires isolated nargo beta.11 / bb 0.87.0 proofs and locked OZ builds"]
fn oz_circuits_direct() {
    verify_independent_oz_vks();
    let audit = Audit::new("oz_circuits_direct");
    let mut t = audit.deploy("oz-direct");
    let circuits: [(&str, u32, usize, u32); 6] = [
        ("register", 0, 6, 1),
        ("withdraw", 1, 16, 0),
        ("transfer", 2, 25, 0),
        ("spender_transfer", 3, 25, 0),
        ("set_spender", 4, 26, 0),
        ("clawback", 100, 11, 0),
    ];
    for (name, ctype, _, _) in circuits {
        let vk = oz_vk_committed(name);
        t.call(
            &format!("oz-{name}-vk"),
            REGISTER,
            &[ScVal::U32(ctype), bytes(&vk), addr(2)],
            Some(ScVal::Void),
        );
    }
    for (name, ctype, pi_fields, wrong_ctype) in circuits {
        let (pi, proof) = oz_proof(&format!("{name}_fixture"));
        assert_eq!(pi.len(), pi_fields * 32, "{name} public input byte length");
        println!(
            "OZ_PROOF\t{name}_fixture\t{}\t{}",
            abi::sha256(&pi),
            abi::sha256(&proof)
        );
        t.call(
            &format!("oz-{name}-valid"),
            VERIFY,
            &[ScVal::U32(ctype), bytes(&pi), bytes(&proof)],
            Some(ScVal::Bool(true)),
        );
        let mut bad_proof = proof.clone();
        bad_proof[0] ^= 1;
        t.call(
            &format!("oz-{name}-tampered-proof"),
            VERIFY,
            &[ScVal::U32(ctype), bytes(&pi), bytes(&bad_proof)],
            Some(ScVal::Bool(false)),
        );
        let mut bad_pi = pi.clone();
        bad_pi[31] ^= 1;
        t.call(
            &format!("oz-{name}-tampered-pi"),
            VERIFY,
            &[ScVal::U32(ctype), bytes(&bad_pi), bytes(&proof)],
            Some(ScVal::Bool(false)),
        );
        t.call(
            &format!("oz-{name}-wrong-circuit"),
            VERIFY,
            &[ScVal::U32(wrong_ctype), bytes(&pi), bytes(&proof)],
            Some(ScVal::Bool(false)),
        );
    }
    audit.finish("35350a47627a1c11ee2651870e366fa045a428a05091bf1f6d1c2c09a3c2d177");
}

// meter::snapshot covers contract data and code. SAC transfers to/from
// classic accounts also change ledger entries outside those two classes.
fn classic(h: &Host) -> BTreeMap<Rc<LedgerKey>, (Rc<LedgerEntry>, Option<u32>)> {
    h.get_stored_entries()
        .unwrap()
        .into_iter()
        .filter_map(|(key, entry)| {
            if matches!(
                &*key,
                LedgerKey::ContractData(_) | LedgerKey::ContractCode(_)
            ) {
                return None;
            }
            entry.map(|e| (key, e))
        })
        .collect()
}

fn amount(lo: u64) -> ScVal {
    ScVal::I128(Int128Parts { hi: 0, lo })
}

fn account_state(keys: &[u8], spend: &[u8], receive: &[u8]) -> ScVal {
    sc_map(vec![
        ("spending_public_key", bytes(&keys[..64])),
        ("viewing_public_key", bytes(&keys[64..128])),
        ("auditor_id", ScVal::U32(0)),
        ("spendable_commitment", bytes(spend)),
        ("receiving_commitment", bytes(receive)),
    ])
}

// Decode payload fields in Noir public-input order, after the token's
// state-derived prefix. Reject missing or surplus fields.
fn token_data(pi: &[u8], prefix: usize, layout: &[(&str, usize)], proof: &[u8]) -> ScVal {
    let mut tail = &pi[prefix * 32..];
    let mut fields = vec![];
    for &(name, size) in layout {
        let (v, rest) = tail.split_at(size * 32);
        fields.push((name, bytes(v)));
        tail = rest;
    }
    assert!(tail.is_empty());
    let mut data = vec![("proof", bytes(proof))];
    if !fields.is_empty() {
        data.push(("payload", sc_map(fields)));
    }
    xdr_bytes(&sc_map(data))
}

#[test]
#[ignore = "requires isolated nargo beta.11 / bb 0.87.0 proofs and locked OZ builds"]
fn oz_token_auditor_integration() {
    token_graph(true);
}

#[test]
#[ignore = "requires isolated nargo beta.11 / bb 0.87.0 proofs and locked OZ builds"]
fn oz_two_key_integration() {
    token_graph(false);
}

fn token_graph(expanded: bool) {
    verify_independent_oz_vks();
    let auditor_wasm = artifact("integration/confidential_auditor_example.wasm");
    let token_wasm = artifact("integration/confidential_compliant_token_example.wasm");
    assert_eq!(abi::sha256(&auditor_wasm), pins::sha256("oz_auditor"));
    assert_eq!(abi::sha256(&token_wasm), pins::sha256("oz_compliant_token"));
    for wasm in [&auditor_wasm, &token_wasm] {
        assert_eq!(wasm_protocol(wasm).unwrap(), 28);
    }
    let audit = Audit::new(if expanded {
        "oz_token_auditor_integration"
    } else {
        "oz_two_key_integration"
    });
    println!("INTEGRATION_WASM\tauditor\t{}", abi::sha256(&auditor_wasm));
    println!("INTEGRATION_WASM\ttoken\t{}", abi::sha256(&token_wasm));

    let reg_vk = oz_vk_committed("register");
    let wd_vk = oz_vk_committed("withdraw");
    let (reg_pi, reg_proof) = oz_proof("register_token");
    let (wd_pi, wd_proof) = oz_proof("withdraw_token");
    println!(
        "OZ_PROOF\tregister_token\t{}\t{}",
        abi::sha256(&reg_pi),
        abi::sha256(&reg_proof)
    );
    println!(
        "OZ_PROOF\twithdraw_token\t{}\t{}",
        abi::sha256(&wd_pi),
        abi::sha256(&wd_proof)
    );

    // Pinned contract ID [0; 32] = CAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABSC4
    // Pinned account ID [0; 32] = GAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAWHF
    let token_id = contract([0; 32]);
    let auditor_id_contract = contract([10; 32]);
    let user_pk = [0u8; 32];
    let other_pk = [1u8; 32];
    let issuer_pk = [9u8; 32];
    let user = account_addr(user_pk);
    let other_user = account_addr(other_pk);
    let admin = addr(1);
    let manager = addr(2);

    let asset = Asset::CreditAlphanum4(AlphaNum4 {
        asset_code: AssetCode4(*b"USD\0"),
        issuer: AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(issuer_pk))),
    });
    let asset_xdr = asset.to_xdr(Limits::none()).unwrap();

    let mut t = audit.deploy("integration-verifier");
    let verifier_id = t.hosts[0].current.clone();
    let verifier_hashes = audit.modules().map(|w| Hash(Sha256::digest(w).into()));
    let token_hash = Hash(Sha256::digest(&token_wasm).into());
    let auditor_hash = Hash(Sha256::digest(&auditor_wasm).into());

    // Register verified committed OZ VKs on all verifier implementations.
    t.call(
        "verifier-register-vk-0",
        REGISTER,
        &[ScVal::U32(0), bytes(&reg_vk), manager.clone()],
        Some(ScVal::Void),
    );
    t.call(
        "verifier-register-vk-1",
        REGISTER,
        &[ScVal::U32(1), bytes(&wd_vk), manager.clone()],
        Some(ScVal::Void),
    );
    let extra = [
        ("transfer", 2),
        ("spender_transfer", 3),
        ("set_spender", 4),
        ("clawback", 100),
    ];
    for &(name, circuit) in if expanded { &extra[..] } else { &[] } {
        t.call(
            &format!("verifier-register-vk-{circuit}"),
            REGISTER,
            &[
                ScVal::U32(circuit),
                bytes(&oz_vk_committed(name)),
                manager.clone(),
            ],
            Some(ScVal::Void),
        );
    }

    // Set up SAC, real ConfidentialAuditor, and real ConfidentialCompliantToken on all hosts.
    let mut sac_id = None;
    for host in &mut t.hosts {
        let h = &host.h;
        h.with_budget(|b| b.reset_unlimited()).unwrap();
        // Add issuer and user account entries + trustline for real SAC transfers.
        for pk in [issuer_pk, user_pk] {
            let account_id = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(pk)));
            let key = Rc::new(LedgerKey::Account(LedgerKeyAccount {
                account_id: account_id.clone(),
            }));
            let entry = Rc::new(LedgerEntry {
                last_modified_ledger_seq: 0,
                data: LedgerEntryData::Account(AccountEntry {
                    account_id,
                    balance: 10_000_000,
                    seq_num: SequenceNumber(0),
                    num_sub_entries: 0,
                    inflation_dest: None,
                    flags: 0,
                    home_domain: Default::default(),
                    thresholds: Thresholds([1; 4]),
                    signers: Default::default(),
                    ext: AccountEntryExt::V0,
                }),
                ext: LedgerEntryExt::V0,
            });
            h.add_ledger_entry(&key, &entry, None).unwrap();
        }
        let tl_asset = TrustLineAsset::CreditAlphanum4(AlphaNum4 {
            asset_code: AssetCode4(*b"USD\0"),
            issuer: AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(issuer_pk))),
        });
        let user_account_id = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(user_pk)));
        let tl_key = Rc::new(LedgerKey::Trustline(LedgerKeyTrustLine {
            account_id: user_account_id.clone(),
            asset: tl_asset.clone(),
        }));
        let tl_entry = Rc::new(LedgerEntry {
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::Trustline(TrustLineEntry {
                account_id: user_account_id,
                asset: tl_asset,
                balance: 1000,
                limit: i64::MAX,
                flags: TrustLineFlags::AuthorizedFlag as u32,
                ext: TrustLineEntryExt::V0,
            }),
            ext: LedgerEntryExt::V0,
        });
        h.add_ledger_entry(&tl_key, &tl_entry, None).unwrap();

        let sac_addr_obj = h
            .create_asset_contract(h.bytes_new_from_slice(&asset_xdr).unwrap())
            .unwrap();
        let ScVal::Address(ScAddress::Contract(cid)) =
            ScVal::try_from_val(h, &sac_addr_obj.to_val()).unwrap()
        else {
            panic!("sac not contract");
        };
        assert_eq!(sac_id.get_or_insert(cid.clone()), &cid);
        host.h.enable_debug().unwrap();
        host.h.with_budget(|b| b.reset_default()).unwrap();
    }
    let sac_id = sac_id.unwrap();

    // Invoke any contract on all hosts and compare every field + 16 metered counters.
    let mut run_op = |label: &str,
                      target: &ContractId,
                      expected_impl: Option<&Hash>,
                      method: &str,
                      args: &[ScVal],
                      expected: Option<ScVal>| {
        let before = t.hosts.each_ref().map(|h| classic(&h.h));
        let mut calls = std::array::from_fn(|i| {
            let host = &mut t.hosts[i];
            host.current = target.clone();
            host.root_hash = None;
            if method.is_empty() {
                host.wasm = if target == &token_id {
                    &token_wasm
                } else {
                    &auditor_wasm
                };
            }
            stock(&host.h);
            host.invoke(
                target,
                (!method.is_empty()).then_some(method),
                args,
                CallMode::Try,
            )
            .unwrap();
            let mut c = host.calls.pop().unwrap();
            let raw = host.raw.as_mut().unwrap();
            c.nested = nested_observed(&host.h, |event, failed| {
                raw.diagnostics.push((event.clone(), failed));
            })
            .unwrap();
            c
        });
        let after = t.hosts.each_ref().map(|h| classic(&h.h));
        for (i, c) in calls.iter_mut().enumerate() {
            assert_eq!(
                c.implementation.as_ref(),
                expected_impl,
                "{label} impl mismatch"
            );
            assert_eq!(before[0], before[i], "{label} classic state before");
            assert_eq!(after[0], after[i], "{label} classic state after");
            if !c.success {
                assert_eq!(before[i], after[i], "{label} classic rollback");
                assert!(c.events.is_empty());
            } else if !c.deployment && c.outcome == ScVal::Void {
                let signer = match method {
                    "grant_role" | "register_key" | "freeze" | "clawback" => args.last().unwrap(),
                    _ => &args[0],
                };
                assert_eq!(c.auth.len(), 1, "{label} signer count");
                assert_eq!(
                    &ScVal::Address(c.auth[0].0.clone()),
                    signer,
                    "{label} signer"
                );
                assert!(!c.events.is_empty(), "{label} event");
                if matches!(
                    method,
                    "register"
                        | "withdraw"
                        | "confidential_transfer"
                        | "confidential_transfer_from"
                        | "set_spender"
                        | "clawback"
                ) {
                    let verifications: Vec<_> = c
                        .nested
                        .iter()
                        .filter(|n| n.identity.0 == verifier_id)
                        .collect();
                    assert_eq!(verifications.len(), 1, "{label} verifier calls");
                    assert_eq!(verifications[0].identity.1.to_utf8_string_lossy(), VERIFY);
                    assert!(!verifications[0].failed);
                    assert!(
                        c.nested
                            .iter()
                            .any(|n| n.identity.0 == auditor_id_contract && !n.failed)
                    );
                }
            }
            normalize_verifier_snapshot(
                &mut c.before,
                &mut c.before_code,
                &verifier_id,
                &verifier_hashes[i],
            );
            normalize_verifier_snapshot(
                &mut c.storage,
                &mut c.code,
                &verifier_id,
                &verifier_hashes[i],
            );
        }
        t.compare(label, calls, expected);
    };

    // Verify auditor key is registered in the real ConfidentialAuditor.
    let k_aud_s = [
        hex("22502c7b20b64aeaaaa4d4fa5f2f8600f9734e828f7284a8d1431da36b33803a").unwrap(),
        hex("0419089353d24334f03f4a1c9c9b19282e32f6879c5c69b9cdffba6a13a7c5ed").unwrap(),
    ]
    .concat();
    run_op(
        "auditor-install",
        &auditor_id_contract,
        Some(&auditor_hash),
        "",
        &[admin.clone(), manager.clone()],
        Some(ScVal::Void),
    );
    run_op(
        "auditor-register",
        &auditor_id_contract,
        Some(&auditor_hash),
        "register_key",
        &[ScVal::U32(0), bytes(&k_aud_s), manager.clone()],
        Some(ScVal::Void),
    );
    let compliance = sc_map(vec![
        ("policy", ScVal::Void),
        ("sac_passthrough", ScVal::Bool(false)),
    ]);
    run_op(
        "token-install",
        &token_id,
        Some(&token_hash),
        "",
        &[
            admin.clone(),
            address(&sac_id),
            address(&verifier_id),
            address(&auditor_id_contract),
            compliance,
        ],
        Some(ScVal::Void),
    );
    run_op(
        "auditor-get-key",
        &auditor_id_contract,
        Some(&auditor_hash),
        "get_key",
        &[ScVal::U32(0)],
        Some(bytes(&k_aud_s)),
    );

    // Build real RegisterData XDR from register_token public_inputs (Y = [0..64], PVK = [64..128]).
    let y_bytes = &reg_pi[0..64];
    let pvk_bytes = &reg_pi[64..128];
    let reg_payload = sc_map(vec![("y", bytes(y_bytes)), ("pvk", bytes(pvk_bytes))]);
    let reg_data = xdr_bytes(&sc_map(vec![
        ("payload", reg_payload.clone()),
        ("proof", bytes(&reg_proof)),
    ]));
    let mut bad_reg_proof = reg_proof.clone();
    bad_reg_proof[0] ^= 1;
    let bad_reg_data = xdr_bytes(&sc_map(vec![
        ("payload", reg_payload),
        ("proof", bytes(&bad_reg_proof)),
    ]));

    // Negative controls through real token + auditor + verifier (ConfidentialTokenError::InvalidProof = 3506).
    run_op(
        "token-register-tampered-proof",
        &token_id,
        Some(&token_hash),
        "register",
        &[user.clone(), ScVal::U32(0), bad_reg_data],
        Some(error(3506)),
    );
    run_op(
        "token-register-replay-other-account",
        &token_id,
        Some(&token_hash),
        "register",
        &[other_user.clone(), ScVal::U32(0), reg_data.clone()],
        Some(error(3506)),
    );
    run_op(
        "token-register-missing-auditor",
        &token_id,
        Some(&token_hash),
        "register",
        &[user.clone(), ScVal::U32(99), reg_data.clone()],
        Some(error(3301)),
    );

    // Genuine OZ register proof through real ConfidentialCompliantToken -> real Auditor -> real Verifier!
    run_op(
        "token-register-valid",
        &token_id,
        Some(&token_hash),
        "register",
        &[user.clone(), ScVal::U32(0), reg_data],
        Some(ScVal::Void),
    );

    // Deposit 1000 real SAC tokens and merge into spendable commitment = 1000 * G.
    run_op(
        "token-deposit",
        &token_id,
        Some(&token_hash),
        "deposit",
        &[
            user.clone(),
            user.clone(),
            ScVal::I128(Int128Parts { hi: 0, lo: 1000 }),
        ],
        Some(ScVal::Void),
    );
    run_op(
        "token-merge",
        &token_id,
        Some(&token_hash),
        "merge",
        std::slice::from_ref(&user),
        Some(ScVal::Void),
    );

    // Build real WithdrawData XDR from withdraw_token public_inputs:
    //   [0..64]   C_spend
    //   [64..128] Y
    //   [128..160] addr_f
    //   [160..224] K_aud_s
    //   [224..256] a (= 300)
    //   [256..320] C_spend_new
    //   [320..352] sigma
    //   [352..384] b_tilde
    //   [384..448] R_e
    //   [448..480] b_tilde_aud_s
    //   [480..512] r_tilde_aud_s
    let wd_payload = sc_map(vec![
        ("c_spend_new", bytes(&wd_pi[256..320])),
        ("sigma", bytes(&wd_pi[320..352])),
        ("b_tilde", bytes(&wd_pi[352..384])),
        ("r_e_point", bytes(&wd_pi[384..448])),
        ("b_tilde_aud_s", bytes(&wd_pi[448..480])),
        ("r_tilde_aud_s", bytes(&wd_pi[480..512])),
    ]);
    let wd_data = xdr_bytes(&sc_map(vec![
        ("payload", wd_payload.clone()),
        ("proof", bytes(&wd_proof)),
    ]));
    let mut bad_wd_proof = wd_proof.clone();
    bad_wd_proof[0] ^= 1;
    let bad_wd_data = xdr_bytes(&sc_map(vec![
        ("payload", wd_payload),
        ("proof", bytes(&bad_wd_proof)),
    ]));

    // Tampered withdraw proof must fail with ConfidentialTokenError::InvalidProof (3506) and roll back.
    run_op(
        "token-withdraw-tampered-proof",
        &token_id,
        Some(&token_hash),
        "withdraw",
        &[
            user.clone(),
            user.clone(),
            ScVal::I128(Int128Parts { hi: 0, lo: 300 }),
            bad_wd_data,
        ],
        Some(error(3506)),
    );

    // Genuine OZ withdraw proof through real ConfidentialCompliantToken -> real Auditor -> real Verifier -> real SAC!
    run_op(
        "token-withdraw-valid",
        &token_id,
        Some(&token_hash),
        "withdraw",
        &[
            user.clone(),
            user.clone(),
            ScVal::I128(Int128Parts { hi: 0, lo: 300 }),
            wd_data,
        ],
        Some(ScVal::Void),
    );

    // Check post-withdraw SAC balances (user = 300, token contract = 700).
    run_op(
        "sac-balance-user",
        &sac_id,
        None,
        "balance",
        std::slice::from_ref(&user),
        Some(ScVal::I128(Int128Parts { hi: 0, lo: 300 })),
    );
    run_op(
        "sac-balance-token",
        &sac_id,
        None,
        "balance",
        &[address(&token_id)],
        Some(ScVal::I128(Int128Parts { hi: 0, lo: 700 })),
    );
    if !expanded {
        // Fourteen original roots, plus auditor deployment/registration and
        // token deployment. These three setup calls are also metered.
        assert_eq!(audit.evidence.borrow().ordinal, 17);
        assert_eq!(audit.evidence.borrow().frames, 14);
        audit.check_gaps();
        return;
    }

    let zero = &[0; 64];
    let mut token = |label: &str, method: &str, args: &[ScVal], expected: ScVal| {
        run_op(
            label,
            &token_id,
            Some(&token_hash),
            method,
            args,
            Some(expected),
        );
    };
    let owner = std::slice::from_ref(&user);
    token(
        "after-withdraw",
        "confidential_balance",
        owner,
        account_state(&reg_pi, &wd_pi[256..320], zero),
    );
    let (op, op_proof) = oz_proof("register_operator");
    let op_data = xdr_bytes(&sc_map(vec![
        (
            "payload",
            sc_map(vec![("y", bytes(&op[..64])), ("pvk", bytes(&op[64..128]))]),
        ),
        ("proof", bytes(&op_proof)),
    ]));
    token(
        "operator-register",
        "register",
        &[other_user.clone(), ScVal::U32(0), op_data],
        ScVal::Void,
    );

    let pair = [user.clone(), other_user.clone()];
    let expiry = ScVal::U32(1_000_000);
    let mut submit =
        |case: &str, method: &str, prefix: usize, layout: &[(&str, usize)], args: &[ScVal]| {
            let (pi, proof) = oz_proof(case);
            println!(
                "OZ_PROOF\t{case}\t{}\t{}",
                abi::sha256(&pi),
                abi::sha256(&proof)
            );
            let mut bad = proof.clone();
            bad[0] ^= 1;
            for (suffix, proof, want) in [
                ("tampered", bad, error(3506)),
                ("valid", proof, ScVal::Void),
            ] {
                let mut call = args.to_vec();
                call.push(token_data(&pi, prefix, layout, &proof));
                token(&format!("{case}-{suffix}"), method, &call, want);
            }
            pi
        };
    let transfer = submit(
        "transfer_token",
        "confidential_transfer",
        11,
        &[
            ("c_spend_new", 2),
            ("c_transfer", 2),
            ("r_e_point", 2),
            ("v_tilde", 1),
            ("b_tilde", 1),
            ("sigma", 1),
            ("v_tilde_aud_r", 1),
            ("r_tilde_aud_r", 1),
            ("v_tilde_aud_s", 1),
            ("b_tilde_aud_s", 1),
            ("r_tilde_aud_s", 1),
        ],
        &pair,
    );
    let set = submit(
        "set_spender_token",
        "set_spender",
        10,
        &[
            ("c_spend_new", 2),
            ("c_a", 2),
            ("escrowed_dvk", 2),
            ("b_tilde", 1),
            ("a_tilde", 1),
            ("sigma", 1),
            ("sigma_a", 1),
            ("r_e_point", 2),
            ("v_tilde_aud_s", 1),
            ("b_tilde_aud_s", 1),
            ("r_tilde_aud_s", 1),
            ("r_a_tilde_aud_s", 1),
        ],
        &[user.clone(), other_user.clone(), expiry.clone()],
    );
    let delegated = submit(
        "spender_transfer_token",
        "confidential_transfer_from",
        11,
        &[
            ("c_a_new", 2),
            ("c_transfer", 2),
            ("r_e_point", 2),
            ("v_tilde", 1),
            ("a_tilde_new", 1),
            ("sigma_a_new", 1),
            ("v_tilde_aud_r", 1),
            ("r_tilde_aud_r", 1),
            ("v_tilde_aud_s", 1),
            ("a_tilde_aud_s", 1),
            ("r_tilde_aud_s", 1),
        ],
        &[other_user.clone(), user.clone(), user.clone()],
    );
    token(
        "operator-received",
        "confidential_balance",
        std::slice::from_ref(&other_user),
        account_state(&op, zero, &transfer[416..480]),
    );
    token(
        "owner-received",
        "confidential_balance",
        owner,
        account_state(&reg_pi, &set[320..384], &delegated[416..480]),
    );
    token(
        "delegation-after-spend",
        "get_spender_delegation",
        &pair,
        sc_map(vec![
            ("allowance_commitment", bytes(&delegated[352..416])),
            ("a_tilde", bytes(&delegated[576..608])),
            ("escrowed_dvk", bytes(&set[448..512])),
            ("allowance_salt", bytes(&delegated[608..640])),
            ("live_until_ledger", expiry),
        ]),
    );

    for role in ["freezer", "clawback"] {
        token(
            &format!("grant-{role}"),
            "grant_role",
            &[manager.clone(), symbol(role).unwrap(), admin.clone()],
            ScVal::Void,
        );
    }
    let (pi, proof) = oz_proof("clawback_token");
    println!(
        "OZ_PROOF\tclawback_token\t{}\t{}",
        abi::sha256(&pi),
        abi::sha256(&proof)
    );
    let claw = |proof: &[u8]| {
        [
            user.clone(),
            amount(200),
            user.clone(),
            token_data(&pi, 11, &[], proof),
            manager.clone(),
        ]
    };
    token("claw-unfrozen", "clawback", &claw(&proof), error(3604));
    token(
        "freeze-owner",
        "freeze",
        &[user.clone(), manager.clone()],
        ScVal::Void,
    );
    let mut bad = proof.clone();
    bad[0] ^= 1;
    token("claw-tampered", "clawback", &claw(&bad), error(3506));
    token("claw-valid", "clawback", &claw(&proof), ScVal::Void);
    token("claw-replay", "clawback", &claw(&proof), error(3506));
    token("claw-nonce", "clawback_nonce", owner, ScVal::U32(1));
    // Independently computed by oz_witness.nr: commit(100, owner_r) + cr.
    let final_point = hex(concat!(
        "01a4ddcd3239af5ea5e64cac4bb68d19a501e7f8a83a0be0808677c1305f09f9",
        "28bec4b25b81d3f23801b4048d4fe3fd9a6344ff10fd518771b03ec72ebc4900"
    ))
    .unwrap();
    token(
        "owner-after-claw",
        "confidential_balance",
        owner,
        account_state(&reg_pi, &final_point, zero),
    );
    run_op(
        "final-user",
        &sac_id,
        None,
        "balance",
        owner,
        Some(amount(500)),
    );
    run_op(
        "final-token",
        &sac_id,
        None,
        "balance",
        &[address(&token_id)],
        Some(amount(500)),
    );
    audit.finish("1e9a88f811bcc39a8808170801b74827ca9f9d560f8f6b425d02034612855b1a");
}
