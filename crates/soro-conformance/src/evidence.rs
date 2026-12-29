//! Ordered cost evidence. Workers return observations; only the coordinator
//! writes the journal, including the completion record after coverage checks.
use super::*;
use serde::Serialize;
use std::collections::HashMap;
use std::io::{BufWriter, Write};
use std::sync::Arc;

pub(super) fn revision(suite: &str, case: &str) -> &'static str {
    let repo = match suite {
        "stellar" => "stellar",
        "oz" => "oz",
        _ => match case.split('_').next().unwrap() {
            repo @ ("aquarius" | "soroswap" | "governor" | "reflector" | "pagebook") => repo,
            _ => panic!("unknown reference {suite}/{case}"),
        },
    };
    pins::revision(repo)
}

pub(super) fn addr(n: u8) -> ScVal {
    let mut bytes = [0; 32];
    bytes[31] = n;
    address(&contract(bytes))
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
            storage: storage
                .raw_entries()
                .into_iter()
                .map(Item::Inline)
                .collect(),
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
pub(super) struct Control {
    method: String,
    implementation: String,
    pub observation: Observation,
    pub costs: [i64; 16],
    pub recording_nonce: Option<(String, String, Option<u32>)>,
}

impl Control {
    pub fn new(call: &Call) -> Self {
        Self {
            method: call.name.clone(),
            implementation: call.implementation.as_ref().unwrap().to_string(),
            observation: Observation::new(call),
            costs: measured(call.resources.as_ref().unwrap()),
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

/// Whether any metered dimension exceeds its limit.
pub(super) fn higher(costs: &[i64; 16], limits: &[i64; 16]) -> bool {
    costs.iter().zip(limits).any(|(v, limit)| v > limit)
}

#[derive(Clone, Debug, Serialize)]
pub(super) struct Costs {
    pub soro: [i64; 16],
    pub sdk: [i64; 16],
}

impl Costs {
    pub fn higher(&self) -> bool {
        higher(&self.soro, &self.sdk)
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
    pub upstream: String,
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
    pub upstream: String,
    pub case: String,
    pub protocol: u32,
    pub sdk_protocol: u32,
    pub soro: String,
    pub sdk: String,
}

impl Implementations {
    pub fn companion(&self) -> Companion {
        Companion {
            case: self.case.clone(),
            protocol: wasm_protocol(&self.soro.wasm).unwrap(),
            sdk_protocol: wasm_protocol(&self.sdk).unwrap(),
            upstream: self.hash(Side::Upstream).to_string(),
            soro: self.hash(Side::Soro).to_string(),
            sdk: self.hash(Side::Sdk).to_string(),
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
    // Separate observation for a budget decision or a fixed upgrade target.
    pub control: Option<Control>,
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
            control: None,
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
            .map(|path| BufWriter::new(std::fs::File::create_new(repo_path(path)).unwrap()));
        Self { file, sequence: 0 }
    }

    pub(super) fn recording(path: &Path) -> Self {
        let file = BufWriter::new(std::fs::File::create_new(path).unwrap());
        Self {
            file: Some(file),
            sequence: 0,
        }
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
                    version: 3,
                    sequence: self.sequence,
                    record,
                },
            )
            .unwrap();
            writeln!(file).unwrap();
            self.sequence += 1;
        } else if let Record::Call(row) = record {
            println!(
                "{} · {} #{} {}@{} ({:?}): {} / {} CPU",
                row.case,
                row.scenario,
                row.ordinal,
                row.method,
                row.soro.inputs.target,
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
    let p = compile_contract(contract).unwrap();
    let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
    t.invoke(&t.current.clone(), None, &[], CallMode::Normal)
        .unwrap();
    let seen = Observation::new(&t.calls[0]);
    assert_eq!(seen.inputs.target, t.current);
    assert_eq!(seen.inputs.ttl_limits, [4096, 16, 6_312_000]);
    t.h.with_mut_ledger_info(|info| {
        info.min_persistent_entry_ttl = 500;
        info.min_temp_entry_ttl = 100;
        info.max_entry_ttl = 15_000;
    })
    .unwrap();
    assert_eq!(
        Inputs::capture(&t, &t.current, &[]).ttl_limits,
        [500, 100, 15_000]
    );
    assert_eq!(
        serde_json::to_value(&seen.inputs).unwrap()["target"],
        t.current.0.to_string()
    );
    let mut resources = t.calls[0].resources.clone().unwrap();
    let soro = measured(&resources);
    resources.instructions += 10_000; // Distinguish both sides in the serialized fixture.
    let sdk = measured(&resources);
    let mut entries = Entries::default();
    let mut stored = t.calls[0].storage.clone();
    entries.capture(&mut stored);
    assert_eq!(stored, t.calls[0].storage);
    stored.clear();
    assert!(stored.raw_entries().is_empty());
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
        control: None,
        costs: Costs { soro, sdk },
        probe: None,
        child: None,
        disposition: Disposition::Exact,
    };
    let encoded = serde_json::to_string(&Line {
        version: 3,
        sequence: 2,
        record: Record::Call(&row),
    })
    .unwrap();
    assert_eq!(encoded.lines().count(), 1);
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&encoded).unwrap(),
        serde_json::json!({
            "version": 3, "sequence": 2, "kind": "call", "case": "example",
            "scenario": row.scenario, "ordinal": 1, "deployment": false,
            "method": "__constructor", "implementations": row.implementations,
            "soro": seen, "sdk": seen, "control": null,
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
