//! Pinned UltraKeccak differential checks. See examples/ultrahonk/README.md.
use super::*;

const LATEST: &str = "6bd583d3e403b43bafd0194247bd1dab8ce7311622a5b8cc02c0e762131502c4";
const CIRCUITS: &[&str] = &[
    "simple_circuit",
    "small_circuit",
    "fib_chain",
    "identity",
    "many_pubs",
    "lookup_heavy",
    "range_heavy",
    "tornado",
    "recursive",
];

fn fixture(circuit: &str, file: &str) -> Vec<u8> {
    // Read the pinned objects, never a local prover's modified working tree.
    let output = std::process::Command::new("git")
        .args([
            "-C",
            "target/nethermind",
            "show",
            &format!("f512c202db5cadf564e79cb07319aea43f3aac8b:circuits/{circuit}/fixtures/{file}"),
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "missing pinned {circuit}/{file}");
    output.stdout
}

fn bytes(b: &[u8]) -> ScVal {
    ScVal::Bytes(b.to_vec().try_into().unwrap())
}

fn pair(src: &str, artifact: &str, digest: &str) -> (Program, Vec<u8>) {
    let root = Path::new(".");
    let (contract, _) = syntax::parse_suite(src, root).unwrap();
    let p = compile_contract(contract, 28).unwrap();
    let reference = std::fs::read(artifact).unwrap();
    let a = wasm_bytes::measure(&p.wasm).unwrap();
    let b = wasm_bytes::measure(&reference).unwrap();
    let sizes = format!(
        "ultrahonk full={}/{} core={}/{} sha256={}/{}",
        a.full, b.full, a.core, b.core, a.sha256, b.sha256
    );
    println!("WASM_BYTES {sizes}");
    assert_eq!(b.sha256, digest);
    assert!(
        a.full <= b.full && a.core <= b.core,
        "Soro exceeds SDK: {sizes}"
    );
    assert_eq!(wasm_protocol(&reference).unwrap(), 28);
    assert_eq!(wasm_protocol(&p.wasm).unwrap(), 28);
    abi::check("ultrahonk", &p, &reference, digest, root, 28).unwrap();
    (p, reference)
}

fn latest() -> (Program, Vec<u8>) {
    pair(
        include_str!("../../../examples/ultrahonk/ultrahonk.soro"),
        "target/nethermind-reference/rs_soroban_ultrahonk.wasm",
        LATEST,
    )
}

struct Pair<'a> {
    soro: Test<'a>,
    reference: Test<'a>,
    gaps: Vec<String>,
}

impl<'a> Pair<'a> {
    fn new(p: &'a Program, reference: &'a [u8]) -> Self {
        let host = |wasm| {
            let mut t = Test::new(wasm, &p.schema, Path::new("."), 28).unwrap();
            t.paired_meter = true;
            t
        };
        Self {
            soro: host(&p.wasm),
            reference: host(reference),
            gaps: vec![],
        }
    }
    fn call(&mut self, label: &str, method: Option<&str>, args: &[ScVal]) -> ScVal {
        for t in [&mut self.reference, &mut self.soro] {
            t.h.with_budget(|b| b.reset_default()).unwrap();
            t.invoke(&t.current.clone(), method, args, CallMode::Try)
                .unwrap();
        }
        let x = self.soro.calls.pop().unwrap();
        let y = self.reference.calls.pop().unwrap();
        let a = costs(x.resources.as_ref().unwrap());
        let b = costs(y.resources.as_ref().unwrap());
        assert_eq!(
            x.implementation,
            Some(Hash(Sha256::digest(self.soro.wasm).into()))
        );
        assert_eq!(
            y.implementation,
            Some(Hash(Sha256::digest(self.reference.wasm).into()))
        );
        println!("HONK {label} {} soro={a:?} reference={b:?}", x.name);
        if !x.success || !y.success {
            println!(
                "OUTCOME {label} {} Soro {:?} reference {:?}",
                x.name, x.outcome, y.outcome
            );
        }
        if x.outcome != y.outcome || x.success != y.success {
            self.gaps.push(format!(
                "{label} {}: Soro {:?} vs reference {:?}",
                x.name, x.outcome, y.outcome
            ));
        }
        if a.iter().zip(b).any(|(v, limit)| *v > limit) {
            self.gaps.push(format!("{label} {}: {a:?} > {b:?}", x.name));
        }
        assert!(a[0] > 0 && b[0] > 0 && a[1] > 0 && b[1] > 0);
        // Report distinct results without dumping entire proofs. All remaining
        // fields are still compared on failures and on successes.
        assert_eq!(x.deployment, y.deployment);
        assert_eq!(x.id, y.id);
        assert_eq!(x.ledger, y.ledger);
        assert_eq!(x.name, y.name);
        assert_eq!(x.args, y.args);
        assert_eq!(x.before, y.before);
        assert_eq!(x.before_code, y.before_code);
        assert_eq!(x.storage, y.storage);
        assert_eq!(x.code, y.code);
        assert_eq!(x.events, y.events);
        assert_eq!(x.auth, y.auth);
        assert_eq!(x.upgrade, y.upgrade);
        x.outcome
    }
    fn finish(self) {
        assert!(
            self.gaps.is_empty(),
            "parity failures:\n{}",
            self.gaps.join("\n")
        );
    }
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_vectors() {
    let (p, reference) = latest();
    let mut gaps = vec![];
    for &circuit in CIRCUITS {
        let mut t = Pair::new(&p, &reference);
        let vk = bytes(&fixture(circuit, "vk"));
        assert_eq!(
            t.call(circuit, None, std::slice::from_ref(&vk)),
            ScVal::Void
        );
        assert_eq!(t.call(circuit, Some("vk_bytes"), &[]), vk);
        let args = [
            bytes(&fixture(circuit, "public_inputs")),
            bytes(&fixture(circuit, "non_zk.proof")),
        ];
        let expected = if circuit == "recursive" {
            ScVal::Error(ScError::Contract(4))
        } else {
            ScVal::Void
        };
        assert_eq!(t.call(circuit, Some("verify_proof"), &args), expected);
        gaps.extend(t.gaps);
    }
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_proof_controls() {
    let (p, reference) = latest();
    let mut t = Pair::new(&p, &reference);
    let vk = fixture("simple_circuit", "vk");
    let proof = fixture("simple_circuit", "non_zk.proof");
    let inputs = fixture("simple_circuit", "public_inputs");
    assert_eq!(t.call("deploy", None, &[bytes(&vk)]), ScVal::Void);
    let mut check = |label, pi: &[u8], b: &[u8]| {
        let got = t.call(label, Some("verify_proof"), &[bytes(pi), bytes(b)]);
        assert_eq!(
            got,
            ScVal::Error(ScError::Contract(if b.len() == 14592 { 4 } else { 3 })),
            "{label}"
        );
    };
    check("short", &inputs, &proof[..14591]);
    check("long", &inputs, &[&proof[..], &[0]].concat());
    check("misaligned", &inputs[1..], &proof);
    check("missing", &[], &proof);
    check("extra", &[0; 64], &proof);
    let modulus = hex("30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001").unwrap();
    check("public modulus", &modulus, &proof);
    let mut changed = inputs.clone();
    changed[31] ^= 1;
    check("public mutation", &changed, &proof);
    for (label, at) in [
        ("ppo", 511),
        ("low limb", 526),
        ("high limb", 561),
        ("round", 1567),
        ("evaluation", 8735),
        ("gemini", 13471),
        ("padding", 14335),
    ] {
        let mut bad = proof.clone();
        bad[at] ^= 0x80;
        check(label, &inputs, &bad);
    }
    for at in [0, 1536, 8448, 8704, 13440, 14304] {
        let mut bad = proof.clone();
        bad[at..at + 32].copy_from_slice(&modulus);
        check("scalar modulus", &inputs, &bad);
    }
    for at in [512, 9984, 13312, 14336, 14464] {
        let mut bad = proof.clone();
        bad[at..at + 128].fill(0);
        check("infinity", &inputs, &bad);
        // A real point in the wrong position exercises the transcript and,
        // at the tail, a failing final pairing rather than a decoder error.
        bad[at..at + 128].copy_from_slice(&proof[640..768]);
        check("wrong commitment", &inputs, &bad);
    }
    t.finish();
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_key_controls() {
    let (p, reference) = latest();
    let vk = fixture("simple_circuit", "vk");
    let mut gaps = vec![];
    let mut reject = |label, key: &[u8]| {
        let mut t = Pair::new(&p, &reference);
        let got = t.call(label, None, &[bytes(key)]);
        // CreateContractV2 reports failed constructors as Context/InvalidAction.
        assert_eq!(
            got,
            ScVal::Error(ScError::Context(ScErrorCode::InvalidAction)),
            "{label}"
        );
        println!("REJECT {label}: {got:?}");
        gaps.extend(t.gaps);
    };
    reject("short key", &vk[..1759]);
    reject("long key", &[&vk[..], &[0]].concat());
    for (pos, value) in [(0, 0u64), (8, 0), (8, 29), (16, 15), (24, u64::MAX)] {
        let mut bad = vk.clone();
        bad[pos..pos + 8].copy_from_slice(&value.to_be_bytes());
        reject("bad header", &bad);
    }
    for pos in [32, 1696] {
        for fill in [0, 255, 1] {
            let mut bad = vk.clone();
            bad[pos..pos + 64].fill(fill);
            reject("invalid key point", &bad);
        }
    }
    let mut wrong = vk;
    wrong.copy_within(96..160, 32);
    let mut t = Pair::new(&p, &reference);
    assert_eq!(
        t.call("substituted key", None, &[bytes(&wrong)]),
        ScVal::Void
    );
    let args = [
        bytes(&fixture("simple_circuit", "public_inputs")),
        bytes(&fixture("simple_circuit", "non_zk.proof")),
    ];
    assert_eq!(
        t.call("substituted key", Some("verify_proof"), &args),
        ScVal::Error(ScError::Contract(4))
    );
    gaps.extend(t.gaps);
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

fn depth_case(log: u32, count: usize, offset: u64) -> (ScVal, [ScVal; 2]) {
    assert!((1..=28).contains(&log) && offset <= 1u64 << log);
    let mut vk = fixture("simple_circuit", "vk");
    assert_eq!(vk.len(), 1760);
    vk[..8].copy_from_slice(&(1u64 << log).to_be_bytes());
    vk[8..16].copy_from_slice(&u64::from(log).to_be_bytes());
    vk[16..24].copy_from_slice(&(16 + count as u64).to_be_bytes());
    vk[24..32].copy_from_slice(&offset.to_be_bytes());
    // Zero univariates and evaluations satisfy every sumcheck round and
    // all subrelations. The inconsistent commitments fail only at KZG.
    let mut proof = fixture("simple_circuit", "non_zk.proof");
    assert_eq!(proof.len(), 14592);
    proof[1536..9984].fill(0);
    proof[13440..14336].fill(0);
    (bytes(&vk), [bytes(&vec![0; count * 32]), bytes(&proof)])
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_round_limits() {
    let (p, reference) = latest();
    let mut gaps = vec![];
    for (log, count, offset) in [
        (1, 0, 2),
        (25, 0, 1),
        (26, 0, 1),
        (27, 0, 1),
        (28, 0, 1),
        (28, 0, 1 << 28),
        (28, 128, 1),
    ] {
        let label = format!("log={log}/public={count}/offset={offset}");
        let mut t = Pair::new(&p, &reference);
        let (key, args) = depth_case(log, count, offset);
        assert_eq!(
            t.call(&label, None, std::slice::from_ref(&key)),
            ScVal::Void
        );
        assert_eq!(t.call(&label, Some("vk_bytes"), &[]), key);
        assert_eq!(
            t.call(&label, Some("verify_proof"), &args),
            ScVal::Error(ScError::Contract(4))
        );
        assert_eq!(t.call(&label, Some("vk_bytes"), &[]), key);
        gaps.extend(t.gaps);
    }
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

// Not part of the stock gate. Isolate a CPU trap from a verifier disagreement.
#[test]
#[ignore = "diagnosis only; no parity credit"]
fn raised_cpu_diagnostic() {
    let (p, reference) = latest();
    for (log, count, offset) in [(27, 0, 1), (28, 0, 1), (28, 0, 1 << 28), (28, 128, 1)] {
        let (key, args) = depth_case(log, count, offset);
        for (role, wasm) in [("reference", &reference), ("soro", &p.wasm)] {
            let mut t = Test::new(wasm, &p.schema, Path::new("."), 28).unwrap();
            t.paired_meter = true;
            let id = t.current.clone();
            t.invoke(&id, None, std::slice::from_ref(&key), CallMode::Normal)
                .unwrap();
            t.h.with_budget(|b| b.reset_limits(200_000_000, 40 * 1024 * 1024))
                .unwrap();
            let result = t
                .invoke(&id, Some("verify_proof"), &args, CallMode::ExpectFail)
                .unwrap();
            let call = t.calls.last().unwrap();
            println!(
                "DIAGNOSTIC ONLY {role} log={log} count={count} offset={offset} {result:?} {:?}",
                costs(call.resources.as_ref().unwrap())
            );
            assert_eq!(result, ScVal::Error(ScError::Contract(4)));
            assert_eq!(call.before, call.storage);
            assert_eq!(call.before_code, call.code);
        }
    }
}
