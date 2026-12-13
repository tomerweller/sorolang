fn main() -> Result<(), Box<dyn std::error::Error>> {
    let wasm = soro::constant_contract("answer", 42)?;
    std::fs::write("answer.wasm", wasm)?;
    Ok(())
}
