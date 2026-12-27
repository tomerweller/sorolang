//! Append-only local records. The journal references immutable XDR blobs so
//! repeated snapshots of contracts and long role lists do not duplicate them.
use super::*;
use serde_json::{Value, json};
use std::{
    fs,
    io::{Read, Write},
    path::PathBuf,
};

pub(super) const OZ_TRANSFER: [i64; 16] = [
    141808, 0, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0,
];
pub(super) const SORO_TRANSFER: [i64; 16] = [
    141808, 29934, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0,
];

fn xdr(value: &impl WriteXdr) -> String {
    use std::fmt::Write;
    let encoded = value.to_xdr(Limits::none()).unwrap();
    let mut result = String::with_capacity(encoded.len() * 2);
    for byte in encoded {
        write!(result, "{byte:02x}").unwrap();
    }
    result
}

// Only the authenticated verifier module can vary. This projection is used
// for comparison, never for the evidence record. Keep absences, classic rows,
// nonces, expired entries and every TTL, including the verifier code's.
fn comparable(rows: &RawLedger, id: &ContractId, pin: &str) -> RawLedger {
    let mut result = rows.clone();
    let mut code = 0;
    for (key, entry) in &mut result {
        let Some((e, _)) = entry else { continue };
        match (&mut *key, &mut e.data) {
            (LedgerKey::ContractCode(k), LedgerEntryData::ContractCode(c))
                if xdr(&k.hash) == pin =>
            {
                assert_eq!(c.hash, k.hash);
                assert_eq!(abi::sha256(c.code.as_slice()), pin);
                code += 1;
                k.hash = Hash([0; 32]);
                c.hash = k.hash.clone();
                c.code = Default::default();
                // Parsed WASM operation counts are specific to those bytes.
                c.ext = ContractCodeEntryExt::V0;
            }
            (LedgerKey::ContractData(k), LedgerEntryData::ContractData(d))
                if k.contract == ScAddress::Contract(id.clone())
                    && k.key == ScVal::LedgerKeyContractInstance =>
            {
                assert_eq!(d.contract, k.contract);
                assert_eq!(d.key, k.key);
                let ScVal::ContractInstance(instance) = &mut d.val else {
                    panic!("bad physical verifier instance")
                };
                let ContractExecutable::Wasm(hash) = &mut instance.executable else {
                    panic!("unexpected executable")
                };
                assert_eq!(xdr(hash), pin);
                *hash = Hash([0; 32]);
            }
            _ => {}
        }
    }
    assert_eq!(code, 1);
    result.sort_by(|a, b| a.0.cmp(&b.0));
    assert!(result.windows(2).all(|w| w[0].0 < w[1].0));
    result
}

pub(super) struct Journal {
    path: PathBuf,
    output: std::io::BufWriter<fs::File>,
    timing: fs::File,
    suite: String,
    pub ordinal: usize,
    pub frames: usize,
    pub(super) modules: Vec<(&'static str, String)>,
    pub(super) abi_matches: Vec<&'static str>,
    entries: BTreeMap<LedgerEntry, String>,
}

fn verification(data: &ScVal) -> Value {
    let ScVal::Vec(Some(args)) = data else {
        panic!("missing verifier input")
    };
    let [ScVal::U32(circuit), ScVal::Bytes(pi), ScVal::Bytes(proof)] = args.as_slice() else {
        panic!("invalid verifier input")
    };
    json!({
        "circuit": circuit,
        "pi_len": pi.0.len(), "pi": abi::sha256(pi.0.as_slice()),
        "proof_len": proof.0.len(), "proof": abi::sha256(proof.0.as_slice()),
        "input": abi::sha256(&data.to_xdr(Limits::none()).unwrap()),
    })
}

impl Journal {
    pub(super) fn clawback(&self) -> bool {
        self.suite == "oz_token_auditor_integration" && self.ordinal == 37
    }

    pub(super) fn expectations(&self, label: &str, calls: &[Call; 4], want: &ScVal) -> [ScVal; 3] {
        let same = || std::array::from_fn(|_| want.clone());
        if self.suite != "registry_stock_depths" {
            return same();
        }
        let (scenario, digest) = match self.ordinal {
            23 => (
                "depth-27-0-1",
                "f3b224f8162bf33a142aacd8e49199796fefd2181672dd783f0dfd12d793b223",
            ),
            28 => (
                "depth-28-0-1",
                "a02ff2d8fc80c5fdbc509599ce4af0e35ae5ee9c634608845ee4542a28f32521",
            ),
            33 => (
                "depth-28-0-268435456",
                "99d5842235b947b3728972d29aaa10419448a85e749bb293e10e20e3b81252c3",
            ),
            38 => (
                "depth-28-128-1",
                "bc3d6da9d44b1b7fc88ae4ebd4cebe6cdc5744c58ef78f2febe9b2e088f3774f",
            ),
            _ => return same(),
        };
        assert_eq!(label, scenario);
        assert_eq!(*want, ScVal::Bool(false));
        for c in calls {
            assert_eq!(c.name, VERIFY);
            assert!(c.nested.is_empty() && !c.deployment);
            let [ScVal::U32(0), ScVal::Bytes(pi), ScVal::Bytes(proof)] = c.args.as_slice() else {
                panic!("wrong stock arguments")
            };
            let Some(ScVal::Bytes(vk)) = coverage::stored_key(&c.before, &c.id, &CIRCUIT) else {
                panic!("missing stock key")
            };
            assert_eq!(
                (vk.0.len(), pi.0.len(), proof.0.len()),
                (1760, if self.ordinal == 38 { 4096 } else { 0 }, 14592)
            );
            let data = [vk.0.as_slice(), pi.0.as_slice(), proof.0.as_slice()].concat();
            assert_eq!(abi::sha256(&data), digest);
            assert_eq!(c.before, c.storage);
            assert_eq!(c.before_code, c.code);
            assert!(c.auth.is_empty() && c.events.is_empty());
        }
        let budget = ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit));
        [budget.clone(), budget, ScVal::Bool(false)]
    }

    pub(super) fn new(suite: &str) -> Self {
        let id = std::env::var("OZ_RUN").expect("set OZ_RUN to a fresh local run id");
        assert!(!id.is_empty() && id.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-'));
        let path = repo_path("target/oz-runs").join(id).join(suite);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::create_dir(&path).unwrap();
        let output =
            std::io::BufWriter::new(fs::File::create_new(path.join("calls.jsonl")).unwrap());
        Self {
            timing: fs::File::create_new(path.join("sdk30.jsonl")).unwrap(),
            path,
            output,
            suite: suite.into(),
            ordinal: 0,
            frames: 0,
            modules: vec![],
            abi_matches: vec![],
            entries: BTreeMap::new(),
        }
    }

    fn ledger(&mut self, rows: &RawLedger) -> Vec<Value> {
        rows.iter().map(|(k, entry)| {
            let hash = entry.as_ref().map(|(e, _)| {
                if let Some(hash) = self.entries.get(e) {
                    return hash.clone();
                }
                let data = e.to_xdr(Limits::none()).unwrap();
                let hash = abi::sha256(&data);
                fs::File::create_new(self.path.join(&hash)).unwrap().write_all(&data).unwrap();
                self.entries.insert(e.clone(), hash.clone());
                hash
            });
            json!({
                "key": xdr(k), "entry": hash, "live_until": entry.as_ref().and_then(|(_, t)| *t),
                "nonce": matches!(k, LedgerKey::ContractData(d) if matches!(d.key, ScVal::LedgerKeyNonce(_))),
            })
        }).collect()
    }

    fn record(&mut self, i: usize, host: &Test<'_>, c: &Call) -> Value {
        let raw = host.raw.as_ref().unwrap();
        let flags = raw.exceeded.expect("missing pre-reset limits");
        assert_eq!(&flags[1..], &[false; 3]);
        assert_eq!(flags[0], c.cpu > 100_000_000);
        assert_eq!(
            flags[0],
            matches!(
                c.outcome,
                ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit))
            )
        );
        let ledger = host.h.with_ledger_info(|l| Ok(json!({
            "protocol": l.protocol_version, "sequence": l.sequence_number, "timestamp": l.timestamp,
            "network": l.network_id, "reserve": l.base_reserve, "max_ttl": l.max_entry_ttl,
            "min_persistent": l.min_persistent_entry_ttl, "min_temporary": l.min_temp_entry_ttl,
        }))).unwrap();
        let auth = raw
            .auth
            .iter()
            .map(|(a, inv)| [xdr(a), xdr(inv)])
            .collect::<Vec<_>>();
        let diagnostics = raw
            .diagnostics
            .iter()
            .map(|(e, failed)| json!({"event": xdr(e), "failed": failed}))
            .collect::<Vec<_>>();
        let frames = c
            .nested
            .iter()
            .map(|f| {
                let method = f.identity.1.to_utf8_string_lossy();
                json!({
                    "depth": f.depth, "target": xdr(&f.identity.0), "method": method,
                    "caller": f.caller.as_ref().map(xdr), "input": xdr(&f.data),
                    "verify": (method == VERIFY).then(|| verification(&f.data)),
                    "failed": f.failed, "costs": f.counters,
                })
            })
            .collect::<Vec<_>>();
        let args = vector(c.args.clone()).unwrap();
        let verify = (c.name == VERIFY).then(|| verification(&args));
        let before = self.ledger(&raw.before);
        let after = self.ledger(&raw.after);
        if !c.success || matches!(c.name.as_str(), GET | VERIFY) {
            // A lookup may add a cached absence. This may never remove or
            // change a live ledger entry, including its TTL or physical code.
            let live = |rows: &RawLedger| {
                rows.iter()
                    .filter(|(_, value)| value.is_some())
                    .cloned()
                    .collect::<Vec<_>>()
            };
            if self.suite == "registry_ttl" && c.name == "accept_admin_transfer" && c.ledger == 17 {
                // The host materializes expiration of this temporary entry
                // on first access. Require that exact physical transition,
                // including the cached absence, and no other differences.
                assert_eq!(c.outcome, error(2200));
                let mut expected = raw.before.clone();
                let key = boundaries::pending(&c.id);
                let (_, value) = expected.iter_mut().find(|(k, _)| *k == key).unwrap();
                let (entry, ttl) = value.take().unwrap();
                assert_eq!(ttl, Some(16));
                let LedgerEntryData::ContractData(data) = entry.data else {
                    unreachable!()
                };
                assert_eq!(
                    data.val,
                    sc_map(vec![
                        ("address", addr(3)),
                        ("live_until_ledger", ScVal::U32(16))
                    ])
                );
                assert!(
                    raw.after == expected,
                    "unexpected physical expiry transition"
                );
            } else {
                assert!(
                    live(&raw.before) == live(&raw.after),
                    "physical state changed"
                );
            }
            assert!(auth.is_empty() && c.events.is_empty());
        }
        if c.name == VERIFY {
            let vk = coverage::stored_key(&c.before, &c.id, &c.args[0]);
            assert_eq!(vk, coverage::stored_key(&c.storage, &c.id, &c.args[0]));
            let meter = costs(c.resources.as_ref().unwrap());
            assert_eq!(&meter[4..12], &[0; 8]);
            assert_eq!(&meter[13..], &[0; 3]);
        }
        json!({
            "role": ROLES[i], "registry": registry_pins()[i], "ledger": ledger,
            "before": before, "after": after, "diagnostics": diagnostics, "exceeded": flags,
            "target": xdr(&c.id), "implementation": c.implementation.as_ref().map(xdr),
            "method": c.name, "args": xdr(&args), "verify": verify,
            "success": c.success, "outcome": xdr(&c.outcome), "result": summary(&c.outcome),
            "auth": auth, "events": c.events.iter().map(xdr).collect::<Vec<_>>(),
            "deployment": c.deployment, "upgrade": c.upgrade.as_ref().map(xdr),
            "costs": costs(c.resources.as_ref().unwrap()), "frames": frames,
        })
    }

    pub(super) fn write(
        &mut self,
        label: &str,
        hosts: &[Test<'_>; 4],
        calls: &[Call; 4],
        outcomes: &[ScVal; 3],
        findings: &Findings,
    ) {
        let roles = (0..3)
            .map(|i| self.record(i, &hosts[i], &calls[i]))
            .collect::<Vec<_>>();
        let approved_child = self.clawback().then(|| {
            assert_eq!(label, "claw-valid");
            assert_eq!(outcomes, &[ScVal::Void, ScVal::Void, ScVal::Void]);
            for (i, c) in calls[..TIMING].iter().enumerate() {
                assert_eq!(c.name, "clawback");
                assert_eq!(c.nested.len(), 3);
                let child = &c.nested[2];
                assert!(c.success && !child.failed && child.depth == 1);
                assert_eq!(child.identity.1.to_utf8_string_lossy(), "transfer");
                assert_eq!(
                    xdr(&child.identity.0),
                    "01796c08d10999ac88796a5c68390d7536ea9e1de94f456681959eb24da983c7"
                );
                assert_eq!(child.counters, [OZ_TRANSFER, OZ_TRANSFER, SORO_TRANSFER][i]);
                assert_eq!(roles[i]["costs"][1], [5444903, 5450373, 3410434][i]);
            }
            // Binds the raw arguments, physical states, TTLs, auth, ordered
            // diagnostics, events and every counter of all three invocations.
            assert_eq!(
                abi::sha256(&serde_json::to_vec(&roles).unwrap()),
                "d25df3001cc96e176aa2bb21fe869645e5b92e7a53beda51c028e662b3f2970c"
            );
            json!({"index": 2, "counter": 1, "disposition": "APPROVED_DIFFERENCE"})
        });
        let registry = default_contract_id(&hosts[CANONICAL].h).unwrap();
        let raw = hosts.each_ref().map(|host| host.raw.as_ref().unwrap());
        let pins = registry_pins();
        let timing = self.record(TIMING, &hosts[TIMING], &calls[TIMING]);
        let observation = json!({
            "suite": self.suite, "ordinal": self.ordinal, "label": label,
            "protocol": 30, "sdk": "30.0.0", "role": timing,
        });
        writeln!(self.timing, "{observation}").unwrap();
        for i in [0, 2, TIMING] {
            let role = if i == TIMING { &timing } else { &roles[i] };
            assert_eq!(role["ledger"], roles[CANONICAL]["ledger"]);
            for (a, b) in [
                (&raw[i].before, &raw[CANONICAL].before),
                (&raw[i].after, &raw[CANONICAL].after),
            ] {
                assert!(
                    comparable(a, &registry, pins[i]) == comparable(b, &registry, pins[CANONICAL]),
                    "{label}: raw ledger mismatch for {}",
                    ROLES[i]
                );
            }
        }
        let disposition = if !findings.canonical.is_empty() {
            "MISMATCH"
        } else if outcomes[CANONICAL] != outcomes[2] {
            assert!(
                calls[..TIMING]
                    .iter()
                    .zip(outcomes)
                    .all(|(c, expected)| &c.outcome == expected
                        && c.success != matches!(expected, ScVal::Error(_)))
            );
            "APPROVED_DIFFERENCE"
        } else {
            "EXACT"
        };
        let mut row = json!({
            "suite": self.suite, "label": label, "ordinal": self.ordinal, "roles": roles,
            "expected": xdr(&outcomes[2]), "expected_by_role": outcomes.each_ref().map(xdr),
            "disposition": disposition, "reference": "0.1.1", "host": "30.0.1", "limits": LIMITS,
            "findings": findings,
            "revision": pins::revision("oz"), "protocol": 28,
        });
        if let Some(child) = approved_child {
            row["approved_child"] = child;
        }
        writeln!(self.output, "{row}").unwrap();
        self.output.flush().unwrap();
        self.frames += calls[CANONICAL].nested.len();
        self.ordinal += 1;
    }

    pub(super) fn finish(&mut self) {
        self.output.flush().unwrap();
        let mut file = fs::File::open(self.path.join("calls.jsonl")).unwrap();
        let mut digest = Sha256::new();
        let mut buffer = [0; 16384];
        loop {
            let n = file.read(&mut buffer).unwrap();
            if n == 0 {
                break;
            }
            digest.update(&buffer[..n]);
        }
        let hash = format!("{:x}", digest.finalize());
        let timing_hash = abi::sha256(&fs::read(self.path.join("sdk30.jsonl")).unwrap());
        fs::File::create_new(self.path.join("sdk30.sha256"))
            .unwrap()
            .write_all(timing_hash.as_bytes())
            .unwrap();
        // Keep the approved calls.jsonl bytes unchanged. Publish the seal
        // only after the last call and its referenced blobs are on disk.
        let seal = json!({
            "version": 1, "suite": self.suite, "roots": self.ordinal, "children": self.frames,
            "sha256": hash, "modules": self.modules, "abi_matches": self.abi_matches,
        });
        let file = fs::File::create_new(self.path.join("seal.json")).unwrap();
        serde_json::to_writer(file, &seal).unwrap();
        println!(
            "{}: {} roots, {} children, {hash}",
            self.suite, self.ordinal, self.frames
        );
    }
}
