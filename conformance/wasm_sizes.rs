use soro::wasm_bytes;

fn main() -> Result<(), String> {
    let mut results = Vec::new();
    for path in std::env::args().skip(1) {
        let bytes = std::fs::read(&path).map_err(|e| format!("{path}: {e}"))?;
        results.push(wasm_bytes::measure(&bytes).map_err(|e| format!("{path}: {e}"))?);
    }
    if results.is_empty() {
        return Err("expected WASM paths".into());
    }
    println!("{}", serde_json::json!({"version": 1, "modules": results}));
    Ok(())
}

#[test]
fn measures_compiled_contract_bytes() {
    let wasm = soro::compile("contract C { pub fn answer() -> u32 { return 42 } }").unwrap();
    let sizes = wasm_bytes::measure(&wasm).unwrap();
    assert_eq!(sizes.full, wasm.len());
    assert!(sizes.core > 8 && sizes.core <= sizes.full);
}
