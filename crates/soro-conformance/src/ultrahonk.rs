//! Pinned UltraKeccak differential checks. See examples/ultrahonk/README.md.
use super::*;
use serde_json::json;
use std::{fs::File, io::Write};

const STOCK_CPU: i64 = 100_000_000;
const STOCK_MEMORY: u64 = 40 * 1024 * 1024;
// SHA-256 of the deployed VK || public inputs || proof. The VK and proof
// lengths are fixed. Never apply a rejection policy based on depth alone.
pub(super) const STOCK: [(&str, &str); 4] = [
    (
        "log=27/public=0/offset=1",
        "f3b224f8162bf33a142aacd8e49199796fefd2181672dd783f0dfd12d793b223",
    ),
    (
        "log=28/public=0/offset=1",
        "a02ff2d8fc80c5fdbc509599ce4af0e35ae5ee9c634608845ee4542a28f32521",
    ),
    (
        "log=28/public=0/offset=268435456",
        "99d5842235b947b3728972d29aaa10419448a85e749bb293e10e20e3b81252c3",
    ),
    (
        "log=28/public=128/offset=1",
        "bc3d6da9d44b1b7fc88ae4ebd4cebe6cdc5744c58ef78f2febe9b2e088f3774f",
    ),
];
pub(super) const CIRCUITS: &[&str] = &[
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

pub(super) fn fixture(circuit: &str, file: &str) -> Vec<u8> {
    // Read the pinned objects, never a local prover's modified working tree.
    let output = std::process::Command::new("git")
        .arg("--no-replace-objects")
        .arg("-C")
        .arg(repo_path("target/nethermind"))
        .args([
            "show",
            &format!(
                "{}:circuits/{circuit}/fixtures/{file}",
                pins::revision("nethermind")
            ),
        ])
        .output()
        .unwrap();
    assert!(output.status.success(), "missing pinned {circuit}/{file}");
    output.stdout
}

pub(super) fn bytes(b: &[u8]) -> ScVal {
    ScVal::Bytes(b.to_vec().try_into().unwrap())
}

fn latest() -> (Program, Vec<u8>, [wasm_bytes::Sizes; 2]) {
    let src = include_str!("../../../examples/ultrahonk/ultrahonk.soro");
    let artifact = repo_path("target/nethermind-reference/rs_soroban_ultrahonk.wasm");
    let root = work_root();
    let contract = syntax::parse(src, root).unwrap();
    let p = compile_contract(contract).unwrap();
    let reference = std::fs::read(&artifact).unwrap();
    let a = wasm_bytes::measure(&p.wasm).unwrap();
    let b = wasm_bytes::measure(&reference).unwrap();
    let latest = pins::sha256("ultrahonk_reference");
    assert_eq!(b.sha256, latest);
    assert_eq!(a.sha256, pins::sha256("ultrahonk_soro"));
    assert!(
        a.full <= b.full && a.core <= b.core,
        "Soro exceeds SDK: {a:?} vs {b:?}"
    );
    assert_eq!(wasm_protocol(&reference).unwrap(), 28);
    assert_eq!(wasm_protocol(&p.wasm).unwrap(), 30);
    abi::check("ultrahonk", &p, &reference, latest, root).unwrap();
    (p, reference, [a, b])
}

struct Suite {
    name: &'static str,
    file: File,
    ordinal: usize,
    differences: Vec<(String, String)>,
    gaps: Vec<String>,
}

impl Suite {
    fn start(name: &'static str) -> (Program, [Vec<u8>; 2], Self) {
        let mut file = stock::journal(name);
        let (p, reference, [a, b]) = latest();
        let timing = std::fs::read(repo_path("target/nethermind-reference/sdk30.wasm")).unwrap();
        let c = wasm_bytes::measure(&timing).unwrap();
        assert_eq!(c.sha256, pins::sha256("ultrahonk_sdk30"));
        assert_eq!(wasm_protocol(&timing).unwrap(), 30);
        assert!(a.full <= c.full && a.core <= c.core);
        let abi_error = abi::check_sdk30("ultrahonk", &p, &timing).err();
        let inventory = json!({
            "version": 1, "kind": "inventory", "suite": name,
            "full": [a.full, b.full], "core": [a.core, b.core], "sha256": [a.sha256, b.sha256],
            "sdk30": {"full": c.full, "core": c.core, "sha256": c.sha256, "protocol": 30, "sdk": "30.0.0", "abi_error": abi_error},
            "host_version": soroban_env_host::VERSION.pkg, "cpu_limit": STOCK_CPU, "memory_limit": STOCK_MEMORY,
        });
        writeln!(file, "{inventory}").unwrap();
        let suite = Self {
            name,
            file,
            ordinal: 0,
            differences: vec![],
            gaps: abi_error.into_iter().collect(),
        };
        (p, [reference, timing], suite)
    }

    fn finish(mut self, count: usize) {
        assert_eq!(self.ordinal, count, "{}", self.name);
        if self.name == "nethermind_round_limits" {
            assert_eq!(
                self.differences,
                STOCK.map(|(label, digest)| (label.to_owned(), digest.to_owned()))
            );
        } else {
            assert!(self.differences.is_empty());
        }
        let summary = json!({
            "version": 1, "kind": "summary", "suite": self.name,
            "calls": self.ordinal, "approved": self.differences,
        });
        writeln!(self.file, "{summary}").unwrap();
        assert!(
            self.gaps.is_empty(),
            "parity failures:\n{}",
            self.gaps.join("\n")
        );
    }
}

fn outcome(value: &ScVal) -> String {
    match value {
        ScVal::Bytes(b) => format!("sha256:{}", abi::sha256(b)),
        _ => format!("{value:?}"),
    }
}

struct Pair<'a> {
    soro: Test<'a>,
    reference: Test<'a>,
    timing: Test<'a>,
    suite: &'a mut Suite,
    key: Vec<u8>,
}

impl<'a> Pair<'a> {
    fn new(p: &'a Program, reference: &'a [Vec<u8>; 2], suite: &'a mut Suite) -> Self {
        let host = |wasm| {
            let mut t = Test::new(wasm, &p.schema, Path::new(".")).unwrap();
            assert_eq!(t.h.get_ledger_protocol_version().unwrap(), 30);
            t.paired_meter = true;
            t
        };
        Self {
            soro: host(&p.wasm),
            reference: host(&reference[0]),
            timing: host(&reference[1]),
            suite,
            key: vec![],
        }
    }
    fn check(&mut self, label: &str, method: Option<&str>, args: &[ScVal], expected: &ScVal) {
        for t in [&mut self.reference, &mut self.soro, &mut self.timing] {
            t.h.with_budget(|b| b.reset_default()).unwrap();
            let budget = t.h.budget_cloned();
            assert_eq!(budget.get_cpu_insns_remaining().unwrap(), STOCK_CPU as u64);
            assert_eq!(budget.get_mem_bytes_remaining().unwrap(), STOCK_MEMORY);
            t.invoke(&t.current.clone(), method, args, CallMode::Try)
                .unwrap();
        }
        let x = self.soro.calls.pop().unwrap();
        let y = self.reference.calls.pop().unwrap();
        let z = self.timing.calls.pop().unwrap();
        let timing_costs = costs(z.resources.as_ref().unwrap());
        assert_eq!(
            z.implementation,
            Some(Hash(Sha256::digest(self.timing.wasm).into()))
        );
        let same_behavior = y.deployment == z.deployment
            && y.id == z.id
            && y.ledger == z.ledger
            && y.name == z.name
            && y.args == z.args
            && y.before == z.before
            && y.before_code == z.before_code
            && y.storage == z.storage
            && y.code == z.code
            && y.events == z.events
            && y.auth == z.auth
            && y.upgrade == z.upgrade
            && y.exceeded == z.exceeded
            && y.success == z.success
            && y.outcome == z.outcome;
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
        assert!(a[0] > 0 && b[0] > 0 && a[1] > 0 && b[1] > 0);
        // Report distinct results without dumping entire proofs. All remaining
        // fields are still compared on failures and on successes.
        assert_eq!(x.deployment, y.deployment);
        assert_eq!(x.id, y.id);
        assert_eq!(x.ledger, y.ledger);
        assert_eq!(x.name, y.name);
        assert_eq!(x.name, method.unwrap_or("__constructor"));
        assert_eq!(x.args, y.args);
        assert_eq!(x.args, args);
        let effects_match = x.before == y.before
            && x.before_code == y.before_code
            && x.storage == y.storage
            && x.code == y.code
            && x.events == y.events
            && x.auth == y.auth
            && x.upgrade == y.upgrade;
        // Test::invoke independently rejects storage, code or implementation
        // changes on failed calls before returning an observation.
        let rollback_checked = !x.success && !y.success;
        if method.is_none() {
            let [ScVal::Bytes(key)] = args else {
                panic!("missing VK")
            };
            self.key = key.to_vec();
        }
        let input = match args {
            [ScVal::Bytes(pi), ScVal::Bytes(proof)] => {
                let mut hash = Sha256::new();
                hash.update(&self.key);
                hash.update(pi.as_slice());
                hash.update(proof.as_slice());
                format!("{:x}", hash.finalize())
            }
            _ => abi::sha256(&self.key),
        };
        let suite = &mut self.suite;
        suite.ordinal += 1;
        let stock = STOCK.iter().find(|(case, _)| {
            suite.name == "nethermind_round_limits" && x.name == "verify_proof" && *case == label
        });
        let budget = ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit));
        let reference_expected = if stock.is_some() { &budget } else { expected };
        let success = !matches!(expected, ScVal::Error(_));
        let matches = effects_match
            && x.success == success
            && y.success == success
            && x.outcome == *expected
            && y.outcome == *reference_expected
            && !higher(&a, &b);
        let disposition = if !matches {
            "MISMATCH"
        } else if let Some((_, digest)) = stock {
            if input == *digest
                && self.key.len() == 1760
                && matches!(args, [ScVal::Bytes(_), ScVal::Bytes(p)] if p.len() == 14592)
                && *expected == ScVal::Error(ScError::Contract(4))
                && x.cpu <= STOCK_CPU
                && y.cpu > STOCK_CPU
            {
                suite.differences.push((label.into(), input.clone()));
                "APPROVED_DIFFERENCE"
            } else {
                "MISMATCH"
            }
        } else {
            "EXACT"
        };
        // Only the four fully authenticated original rejections can qualify.
        // Require independent budget flags from the rebuilt host as well.
        let timing_disposition = if !same_behavior
            || disposition == "MISMATCH"
            || x.exceeded != [false; 4]
            || z.exceeded != [stock.is_some(), false, false, false]
            || (z.cpu > STOCK_CPU) != stock.is_some()
            || higher(&a, &timing_costs)
        {
            "MISMATCH"
        } else if stock.is_some() {
            "APPROVED_DIFFERENCE"
        } else {
            "EXACT"
        };
        let record = json!({
            "version": 1, "kind": "call",
            "suite": suite.name, "case": label, "operation": x.name, "ordinal": suite.ordinal,
            "input": input, "disposition": disposition, "revision": pins::revision("nethermind"), "role": "canonical",
            "protocol": 28, "host": 30, "effects_match": effects_match, "rollback_checked": rollback_checked,
            "soro": {"sha256": pins::sha256("ultrahonk_soro"), "expected": outcome(expected), "actual": outcome(&x.outcome),
                     "success": x.success, "costs": a},
            "reference": {"sha256": pins::sha256("ultrahonk_reference"), "expected": outcome(reference_expected), "actual": outcome(&y.outcome),
                          "success": y.success, "costs": b},
            "sdk30": {"sha256": pins::sha256("ultrahonk_sdk30"), "matches_original": same_behavior,
                      "disposition": timing_disposition, "exceeded": z.exceeded,
                      "actual": outcome(&z.outcome), "success": z.success, "costs": timing_costs},
        });
        writeln!(suite.file, "{record}").unwrap();
        if timing_disposition == "MISMATCH" {
            suite.gaps.push(record.to_string());
        }
    }
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_vectors() {
    let (p, reference, mut suite) = Suite::start("nethermind_vectors");
    for &circuit in CIRCUITS {
        let mut t = Pair::new(&p, &reference, &mut suite);
        let vk = bytes(&fixture(circuit, "vk"));
        t.check(circuit, None, std::slice::from_ref(&vk), &ScVal::Void);
        t.check(circuit, Some("vk_bytes"), &[], &vk);
        let args = [
            bytes(&fixture(circuit, "public_inputs")),
            bytes(&fixture(circuit, "non_zk.proof")),
        ];
        let expected = if circuit == "recursive" {
            ScVal::Error(ScError::Contract(4))
        } else {
            ScVal::Void
        };
        t.check(circuit, Some("verify_proof"), &args, &expected);
    }
    suite.finish(27);
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_proof_controls() {
    let (p, reference, mut suite) = Suite::start("nethermind_proof_controls");
    let mut t = Pair::new(&p, &reference, &mut suite);
    let vk = fixture("simple_circuit", "vk");
    let proof = fixture("simple_circuit", "non_zk.proof");
    let inputs = fixture("simple_circuit", "public_inputs");
    t.check("deploy", None, &[bytes(&vk)], &ScVal::Void);
    let mut check = |label, pi: &[u8], b: &[u8]| {
        let error = ScVal::Error(ScError::Contract(if b.len() == 14592 { 4 } else { 3 }));
        t.check(label, Some("verify_proof"), &[bytes(pi), bytes(b)], &error);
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
    suite.finish(31);
}

#[test]
#[ignore = "run conformance/ultrahonk.py first"]
fn nethermind_key_controls() {
    let (p, reference, mut suite) = Suite::start("nethermind_key_controls");
    let vk = fixture("simple_circuit", "vk");
    let mut reject = |label, key: &[u8]| {
        let mut t = Pair::new(&p, &reference, &mut suite);
        // CreateContractV2 reports failed constructors as Context/InvalidAction.
        let error = ScVal::Error(ScError::Context(ScErrorCode::InvalidAction));
        t.check(label, None, &[bytes(key)], &error);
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
    let mut t = Pair::new(&p, &reference, &mut suite);
    t.check("substituted key", None, &[bytes(&wrong)], &ScVal::Void);
    let args = [
        bytes(&fixture("simple_circuit", "public_inputs")),
        bytes(&fixture("simple_circuit", "non_zk.proof")),
    ];
    t.check(
        "substituted key",
        Some("verify_proof"),
        &args,
        &ScVal::Error(ScError::Contract(4)),
    );
    suite.finish(15);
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
    let (p, reference, mut suite) = Suite::start("nethermind_round_limits");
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
        let mut t = Pair::new(&p, &reference, &mut suite);
        let (key, args) = depth_case(log, count, offset);
        t.check(&label, None, std::slice::from_ref(&key), &ScVal::Void);
        t.check(&label, Some("vk_bytes"), &[], &key);
        t.check(
            &label,
            Some("verify_proof"),
            &args,
            &ScVal::Error(ScError::Contract(4)),
        );
        t.check(&label, Some("vk_bytes"), &[], &key);
    }
    suite.finish(28);
}

// Not part of the stock gate. Isolate a CPU trap from a verifier disagreement.
#[test]
#[ignore = "diagnosis only; no parity credit"]
fn raised_cpu_diagnostic() {
    let (p, reference, _) = latest();
    for (log, count, offset) in [(27, 0, 1), (28, 0, 1), (28, 0, 1 << 28), (28, 128, 1)] {
        let (key, args) = depth_case(log, count, offset);
        for (role, wasm) in [("reference", &reference), ("soro", &p.wasm)] {
            let mut t = Test::new(wasm, &p.schema, Path::new(".")).unwrap();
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
