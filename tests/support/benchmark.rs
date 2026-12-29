//! Exclusive, ordered JSONL journals, separate from libtest diagnostics.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

pub fn record(kind: &str, mut row: Value) {
    static BENCHMARK: OnceLock<Mutex<(File, usize)>> = OnceLock::new();
    static INTEGRATION: OnceLock<Mutex<(File, usize)>> = OnceLock::new();
    let (variable, output) = match kind {
        "integration" => ("SORO_INTEGRATION_EVIDENCE", &INTEGRATION),
        _ => ("SORO_BENCHMARK_EVIDENCE", &BENCHMARK),
    };
    let Some(path) = std::env::var_os(variable) else {
        return;
    };
    let output = output.get_or_init(|| Mutex::new((File::create_new(path).unwrap(), 0)));
    let mut output = output.lock().unwrap();
    row["version"] = json!(1);
    row["sequence"] = json!(output.1);
    row["kind"] = json!(kind);
    row["test"] = json!(std::thread::current().name().unwrap());
    writeln!(output.0, "{row}").unwrap();
    output.1 += 1;
}

pub fn artifact(case: &str, soro: &[u8], sdk: &[u8]) {
    let sha256 = [soro, sdk].map(|wasm| format!("{:x}", Sha256::digest(wasm)));
    record(
        "artifact",
        json!({"case": case, "full": [soro.len(), sdk.len()], "sha256": sha256}),
    );
}
