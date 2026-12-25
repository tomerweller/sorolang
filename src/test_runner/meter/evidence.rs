//! Ordered cost evidence. Workers return observations; only the coordinator
//! writes the journal, including the completion record after coverage checks.
use super::*;
use serde::Serialize;
use std::io::{BufWriter, Write};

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
}

#[derive(Serialize)]
pub(super) struct Module {
    pub suite: String,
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
        Self {
            case,
            protocol: wasm_protocol(sdk).unwrap(),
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
    pub costs: Costs,
    // For __check_auth the envelope overlaps the callback; gate both.
    pub probe: Option<Costs>,
    pub child: Option<FactoryChild>,
    pub disposition: Disposition,
}

impl Row {
    pub fn new(case: &str, name: &str, ordinal: usize, x: &Call, sdk: &Hash, costs: Costs) -> Self {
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
                sdk.to_string(),
            ],
            costs,
            probe: None,
            child: None,
            disposition: Disposition::Exact,
        }
    }
}

pub(super) type Comparison = (Vec<Row>, Vec<String>, Vec<String>);

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Record<'a> {
    Inventory {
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

    pub fn write(&mut self, record: Record) {
        if let Some(file) = &mut self.file {
            serde_json::to_writer(
                &mut *file,
                &Line {
                    version: 1,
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
    let row = Row {
        case: "example".into(),
        scenario: "name with #7 and \"quotes\"\n".into(),
        ordinal: 1,
        deployment: false,
        method: "__constructor".into(),
        implementations: ["a".repeat(64), "b".repeat(64)],
        costs: Costs {
            soro: [1; 16],
            sdk: [2; 16],
        },
        probe: None,
        child: None,
        disposition: Disposition::Exact,
    };
    let encoded = serde_json::to_string(&Line {
        version: 1,
        sequence: 2,
        record: Record::Call(&row),
    })
    .unwrap();
    assert_eq!(encoded.lines().count(), 1);
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&encoded).unwrap(),
        serde_json::json!({
            "version": 1, "sequence": 2, "kind": "call", "case": "example",
            "scenario": row.scenario, "ordinal": 1, "deployment": false,
            "method": "__constructor", "implementations": row.implementations,
            "costs": {"soro": vec![1;16], "sdk": vec![2;16]},
            "probe": null, "child": null, "disposition": "EXACT",
        })
    );
}
