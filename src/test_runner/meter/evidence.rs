//! Ordered cost evidence. Workers return observations; only the coordinator
//! writes the journal, including the completion record after coverage checks.
use super::*;
use serde::Serialize;
use std::collections::HashMap;
use std::io::{BufWriter, Write};
use std::sync::Arc;

pub(super) fn revision(suite: &str, case: &str) -> &'static str {
    match suite {
        "stellar" => "53536cff84f45f2a436f00afd3a9e7eb208cc783",
        "oz" => "ddc327eb92d63709436da3a8455f641c2d5476c5",
        _ => match case.split('_').next().unwrap() {
            "aquarius" => "bd6edf6a5015f392d5d43d65b78b32af5f7583d8",
            "soroswap" => "2adfed2e30cdc37a9d783509be3f89c84b7a1186",
            "governor" => "a2ac6de81055be5bd13e31f922c9546309bfdb8a",
            "reflector" => "b006d297ac1a11dbf97de5f74b9e45dac1acb14a",
            "pagebook" => "557bdd1e2fb4ba24f40bae23e083f2c5acf53da0",
            _ => panic!("unknown reference {suite}/{case}"),
        },
    }
}

pub(in crate::test_runner) fn xdr(value: &impl WriteXdr) -> String {
    value.to_xdr_base64(Limits::none()).unwrap()
}

pub(super) fn addr(n: u8) -> ScVal {
    let mut bytes = [0; 32];
    bytes[31] = n;
    address(&contract(bytes))
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub(in crate::test_runner) struct Inputs {
    pub target: String,
    pub ledger: u32,
    pub timestamp: u64,
    pub protocol: u32,
    pub limits: Option<[u64; 2]>,
    pub args: String,
    pub mocks: Vec<String>,
    pub auth_mode: &'static str,
    pub auth_entries: Vec<String>,
}

impl Inputs {
    // Preserve the arguments before any executable-role normalization,
    // including each side's own upgrade hash and queued mock responses.
    pub(in crate::test_runner) fn capture(test: &Test, id: &ContractId, args: &[ScVal]) -> Self {
        let (ledger, timestamp, protocol) = test
            .h
            .with_ledger_info(|info| {
                Ok((info.sequence_number, info.timestamp, info.protocol_version))
            })
            .unwrap();
        let mut mocks = Vec::new();
        if test.paired_meter {
            for (target, mock) in &test.mocks {
                for call in mock.calls.borrow().iter() {
                    mocks.push(xdr(&vector(vec![
                        address(target),
                        symbol(&call.method).unwrap(),
                        vector(call.args.clone()).unwrap(),
                        call.result.clone(),
                    ])
                    .unwrap()));
                }
            }
        }
        Self {
            target: id.0.to_string(),
            ledger,
            timestamp,
            protocol,
            limits: None,
            args: xdr(&vector(args.to_vec()).unwrap()),
            mocks,
            auth_mode: if test.tracker.recording.get() {
                "recording"
            } else {
                "enforcing"
            },
            auth_entries: test.tracker.entries.borrow().clone(),
        }
    }

    // CreateContractV2 temporarily records source-account authorization.
    // Enforcing callers allow only root auth; mock auth also records children.
    pub(in crate::test_runner) fn source_deployment(&mut self) {
        if self.auth_mode == "enforcing" {
            self.auth_mode = "recording_root";
            self.auth_entries.clear();
        }
    }

    // Immediately after reset(), consumption is zero and limits are unchanged.
    pub(in crate::test_runner) fn with_limits(mut self, h: &Host) -> Self {
        let b = h.budget_cloned();
        let limits = [
            b.get_cpu_insns_remaining().unwrap(),
            b.get_mem_bytes_remaining().unwrap(),
        ];
        self.limits = (limits != [u64::MAX; 2]).then_some(limits);
        self
    }
}

type Entry = (String, String, Option<u32>);

// Long traces retain both hosts until comparison. Keep only the last typed
// snapshot per host and share unchanged XDR entries across boundaries.
#[derive(Default)]
pub(in crate::test_runner) struct Entries(BTreeMap<LedgerKey, (ScVal, Option<u32>, Arc<Entry>)>);

impl Entries {
    pub(in crate::test_runner) fn capture(&mut self, state: &mut Stored) {
        let storage = std::mem::take(&mut **state);
        let mut entries = Vec::with_capacity(storage.len());
        self.0 = storage
            .into_iter()
            .map(|(k, (v, ttl))| {
                let entry = match self.0.get(&k) {
                    Some((old, end, entry)) if *old == v && *end == ttl => entry.clone(),
                    _ => Arc::new((xdr(&k), xdr(&v), ttl)),
                };
                entries.push(entry.clone());
                (k, (v, ttl, entry))
            })
            .collect();
        *state = Stored::Packed(entries, Default::default());
    }
}

// Specialized checks (e.g. factory child TTLs) also need typed ledger
// access. Materialize on demand and invalidate the encoding on mutation.
#[derive(Debug, Clone)]
pub(in crate::test_runner) enum Stored {
    Raw(Storage),
    Packed(Vec<Arc<Entry>>, std::sync::OnceLock<Storage>),
}

impl PartialEq for Stored {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Packed(a, _), Self::Packed(b, _)) => a == b,
            _ => **self == **other,
        }
    }
}

impl std::ops::Deref for Stored {
    type Target = Storage;
    fn deref(&self) -> &Storage {
        match self {
            Self::Raw(map) => map,
            Self::Packed(entries, map) => map.get_or_init(|| {
                entries
                    .iter()
                    .map(|entry| {
                        let (k, v, ttl) = entry.as_ref();
                        (
                            LedgerKey::from_xdr_base64(k, Limits::none()).unwrap(),
                            (ScVal::from_xdr_base64(v, Limits::none()).unwrap(), *ttl),
                        )
                    })
                    .collect()
            }),
        }
    }
}

impl std::ops::DerefMut for Stored {
    fn deref_mut(&mut self) -> &mut Storage {
        if let Self::Packed(..) = self {
            *self = Self::Raw((**self).clone());
        }
        let Self::Raw(map) = self else { unreachable!() };
        map
    }
}

impl Stored {
    fn entries(&self) -> Vec<Item<Arc<Entry>>> {
        match self {
            Self::Packed(entries, _) => entries.iter().cloned().map(Item::Inline).collect(),
            Self::Raw(storage) => storage
                .iter()
                .map(|(k, (v, ttl))| Item::Inline(Arc::new((xdr(k), xdr(v), *ttl))))
                .collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(untagged)]
enum Item<T> {
    Inline(T),
    Ref(usize),
}

type CodeEntries = Vec<(Option<String>, Option<u32>)>;

#[derive(Clone, Debug, PartialEq, Serialize)]
struct State {
    storage: Vec<Item<Arc<Entry>>>,
    code: CodeEntries,
}

impl State {
    fn new(storage: &Stored, code: &Code) -> Self {
        Self {
            storage: storage.entries(),
            code: code
                .iter()
                .map(|(k, ttl)| (k.as_ref().map(ToString::to_string), *ttl))
                .collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub(super) struct Observation {
    inputs: Inputs,
    expected: String,
    success: bool,
    outcome: String,
    exceeded: [bool; 4],
    auth: Vec<[String; 2]>,
    events: Vec<String>,
    upgrade: Option<String>,
    before: Item<State>,
    after: Item<State>,
    rollback: bool,
}

impl Observation {
    pub fn new(call: &Call) -> Self {
        let rollback = !call.success
            && call.before == call.storage
            && call.before_code == call.code
            && call.events.is_empty()
            && call.upgrade.is_none();
        assert!(
            call.success || rollback,
            "failed {} changed state",
            call.name
        );
        assert_eq!(call.ledger, call.inputs.ledger);
        let outcome = xdr(&call.outcome);
        match call.expectation.1.as_str() {
            "success" => assert!(call.success),
            "failure" => assert!(!call.success),
            "test" => {}
            expected => assert_eq!(expected, outcome, "unexpected {}", call.name),
        }
        Self {
            inputs: call.inputs.clone(),
            expected: call.expectation.1.clone(),
            success: call.success,
            outcome,
            exceeded: call.exceeded,
            auth: call
                .auth
                .iter()
                .map(|(a, inv)| [xdr(a), xdr(inv)])
                .collect(),
            events: call.events.iter().map(xdr).collect(),
            upgrade: call.upgrade.as_ref().map(ToString::to_string),
            before: Item::Inline(State::new(&call.before, &call.before_code)),
            after: Item::Inline(State::new(&call.storage, &call.code)),
            rollback,
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct Decision {
    method: String,
    implementation: String,
    observation: Observation,
    costs: [i64; 16],
    pub recording_nonce: Option<(String, String, Option<u32>)>,
}

impl Decision {
    pub fn new(diagnostic: &Call) -> Self {
        Self {
            method: diagnostic.name.clone(),
            implementation: diagnostic.implementation.as_ref().unwrap().to_string(),
            observation: Observation::new(diagnostic),
            costs: measured(diagnostic.resources.as_ref().unwrap()),
            recording_nonce: None,
        }
    }

    pub fn nonce(&mut self, key: &LedgerKey, value: &ScVal, ttl: Option<u32>) {
        assert!(
            self.recording_nonce
                .replace((xdr(key), xdr(value), ttl))
                .is_none()
        );
    }
}

pub(super) fn measured(resources: &soroban_env_host::InvocationResources) -> [i64; 16] {
    let values = costs(resources);
    assert!(
        values.iter().all(|v| *v >= 0) && [0, 1, 12].iter().all(|&i| values[i] > 0),
        "incomplete invocation meter: {values:?}"
    );
    values
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct Costs {
    pub soro: [i64; 16],
    pub sdk: [i64; 16],
}

impl Costs {
    pub fn higher(&self, strict: bool) -> bool {
        self.soro
            .iter()
            .zip(self.sdk)
            .take(if strict { 16 } else { 1 })
            .any(|(&v, limit)| v > limit)
    }
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct Linker {
    pub method: &'static str,
    pub outcome: &'static str,
    pub costs: Costs,
    pub soro: Observation,
    pub sdk: Observation,
}

#[derive(Serialize)]
pub(super) struct Module {
    pub suite: String,
    pub revision: &'static str,
    pub case: String,
    pub protocol: u32,
    pub sdk_protocol: u32,
    pub soro: String,
    pub sdk: String,
    pub full: Option<[usize; 2]>,
    pub core: Option<[usize; 2]>,
    pub linker: Option<Linker>,
    pub companion: Option<Companion>,
}

#[derive(Serialize)]
pub(super) struct Companion {
    pub case: &'static str,
    pub protocol: u32,
    pub soro: String,
    pub sdk: String,
}

impl Companion {
    pub fn new(case: &'static str, soro: &Program, sdk: &[u8]) -> Self {
        let protocol = wasm_protocol(&soro.wasm).unwrap();
        assert_eq!(protocol, wasm_protocol(sdk).unwrap());
        Self {
            case,
            protocol,
            soro: abi::sha256(&soro.wasm),
            sdk: abi::sha256(sdk),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct FactoryChild {
    pub pair: String,
    pub prior: u32,
    pub instance: u32,
    pub code: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub(super) enum Disposition {
    Exact,
    ApprovedDifference,
    Mismatch,
    CpuOnly,
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct Row {
    pub case: String,
    pub scenario: String,
    pub ordinal: usize,
    pub deployment: bool,
    pub method: String,
    pub implementations: [String; 2],
    pub soro: Observation,
    pub sdk: Observation,
    pub decision: Option<Decision>,
    pub costs: Costs,
    // For __check_auth the envelope overlaps the callback; gate both.
    pub probe: Option<Costs>,
    pub child: Option<FactoryChild>,
    pub disposition: Disposition,
}

impl Row {
    pub fn new(case: &str, name: &str, ordinal: usize, x: &Call, y: &Call, costs: Costs) -> Self {
        Self {
            case: case.into(),
            scenario: name
                .strip_prefix('"')
                .and_then(|n| n.strip_suffix('"'))
                .unwrap_or(name)
                .into(),
            ordinal,
            deployment: x.deployment,
            method: x.name.clone(),
            implementations: [
                x.implementation.as_ref().expect("Soro code").to_string(),
                y.implementation.as_ref().expect("SDK code").to_string(),
            ],
            soro: Observation::new(x),
            sdk: Observation::new(y),
            decision: None,
            costs,
            probe: None,
            child: None,
            disposition: Disposition::Exact,
        }
    }
}

pub(super) type Comparison = (Vec<Row>, Vec<String>, Vec<String>);

// Number definitions in first-use order, never by hash or worker order.
// Each boundary is looked up independently, including failed calls.
#[derive(Default)]
struct Snapshots {
    entries: HashMap<Arc<Entry>, usize>,
    states: HashMap<(Vec<usize>, CodeEntries), usize>,
}

impl Snapshots {
    fn encode(&mut self, row: &mut Row) {
        for observation in [&mut row.soro, &mut row.sdk] {
            for item in [&mut observation.before, &mut observation.after] {
                let Item::Inline(state) = item else {
                    unreachable!()
                };
                let mut ids = Vec::with_capacity(state.storage.len());
                for entry in &mut state.storage {
                    let Item::Inline(data) = entry else {
                        unreachable!()
                    };
                    let next = self.entries.len();
                    let id = *self.entries.entry(data.clone()).or_insert(next);
                    if id != next {
                        *entry = Item::Ref(id);
                    }
                    ids.push(id);
                }
                let next = self.states.len();
                let id = *self.states.entry((ids, state.code.clone())).or_insert(next);
                if id != next {
                    *item = Item::Ref(id);
                }
            }
        }
    }
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Record<'a> {
    Inventory {
        host: &'static str,
        profile: &'a str,
        strict: bool,
        filter: &'a str,
        local: Option<&'a str>,
        modules: &'a [Module],
    },
    Call(&'a Row),
    Summary {
        calls: usize,
        constructors: usize,
        approved: usize,
        regressions: usize,
    },
}

#[derive(Serialize)]
struct Line<'a> {
    version: u8,
    sequence: usize,
    #[serde(flatten)]
    record: Record<'a>,
}

pub(super) struct Journal {
    file: Option<BufWriter<std::fs::File>>,
    sequence: usize,
}

impl Journal {
    pub fn open() -> Self {
        let file = std::env::var_os("SORO_METER_EVIDENCE")
            .map(|path| BufWriter::new(std::fs::File::create(path).unwrap()));
        Self { file, sequence: 0 }
    }

    pub fn scenario(&mut self, rows: Vec<Row>) {
        let mut snapshots = Snapshots::default();
        for mut row in rows {
            if self.file.is_some() {
                snapshots.encode(&mut row);
            }
            self.write(Record::Call(&row));
        }
        self.flush();
    }

    pub fn write(&mut self, record: Record) {
        if let Some(file) = &mut self.file {
            serde_json::to_writer(
                &mut *file,
                &Line {
                    version: 2,
                    sequence: self.sequence,
                    record,
                },
            )
            .unwrap();
            writeln!(file).unwrap();
            self.sequence += 1;
        } else if let Record::Call(row) = record {
            println!(
                "{} · {} #{} {} ({:?}): {} / {} CPU",
                row.case,
                row.scenario,
                row.ordinal,
                row.method,
                row.disposition,
                row.costs.soro[0],
                row.costs.sdk[0]
            );
        }
    }

    pub fn flush(&mut self) {
        if let Some(file) = &mut self.file {
            file.flush().unwrap();
        }
    }
}

#[test]
fn call_schema_keeps_names_and_counters_separate() {
    let root = Path::new(".");
    let contract = syntax::parse("contract Sample { init() {} }", root).unwrap();
    let p = compile_contract(contract, 30).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
    t.invoke(&t.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    let seen = Observation::new(&t.calls[0]);
    let mut resources = t.calls[0].resources.clone().unwrap();
    let soro = measured(&resources);
    resources.instructions += 10_000; // Distinguish both sides in the serialized fixture.
    let sdk = measured(&resources);
    let mut entries = Entries::default();
    let mut stored = t.calls[0].storage.clone();
    entries.capture(&mut stored);
    assert_eq!(stored, t.calls[0].storage);
    stored.clear();
    assert!(stored.entries().is_empty());
    assert!(!t.calls[0].storage.is_empty());
    let row = Row {
        case: "example".into(),
        scenario: "name with #7 and \"quotes\"\n".into(),
        ordinal: 1,
        deployment: false,
        method: "__constructor".into(),
        implementations: ["a".repeat(64), "b".repeat(64)],
        soro: seen.clone(),
        sdk: seen.clone(),
        decision: None,
        costs: Costs { soro, sdk },
        probe: None,
        child: None,
        disposition: Disposition::Exact,
    };
    let encoded = serde_json::to_string(&Line {
        version: 2,
        sequence: 2,
        record: Record::Call(&row),
    })
    .unwrap();
    assert_eq!(encoded.lines().count(), 1);
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&encoded).unwrap(),
        serde_json::json!({
            "version": 2, "sequence": 2, "kind": "call", "case": "example",
            "scenario": row.scenario, "ordinal": 1, "deployment": false,
            "method": "__constructor", "implementations": row.implementations,
            "soro": seen, "sdk": seen, "decision": null,
            "costs": {"soro": soro, "sdk": sdk},
            "probe": null, "child": null, "disposition": "EXACT",
        })
    );

    let mut snapshots = Snapshots::default();
    let mut init = row.clone();
    snapshots.encode(&mut init);
    assert_eq!(init.soro, seen);
    assert_eq!(init.sdk.before, Item::Ref(0));
    assert_eq!(init.sdk.after, Item::Ref(1));

    // A changed code TTL reuses the data entry but defines a new state.
    // A changed data TTL also needs a new entry, even on just one side.
    let mut changed = row;
    let Item::Inline(left) = &mut changed.soro.after else {
        panic!()
    };
    left.code[0].1 = Some(42);
    let Item::Inline(right) = &mut changed.sdk.after else {
        panic!()
    };
    let Item::Inline(data) = &mut right.storage[0] else {
        panic!()
    };
    Arc::make_mut(data).2 = Some(43);
    let mut repeated = changed.clone();
    snapshots.encode(&mut changed);
    let value = serde_json::to_value(&changed).unwrap();
    assert_eq!(value["soro"]["before"], 0);
    assert_eq!(value["soro"]["after"]["storage"][0], 0);
    assert_eq!(value["soro"]["after"]["code"][0][1], 42);
    assert_eq!(value["sdk"]["after"]["storage"][0][2], 43);
    snapshots.encode(&mut repeated);
    assert_eq!(repeated.soro.after, Item::Ref(2));
    assert_eq!(repeated.sdk.after, Item::Ref(3));
}
