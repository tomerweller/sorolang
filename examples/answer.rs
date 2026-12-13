// Soro original: https://github.com/tomerweller/sorolang/blob/141d7d7bb2866d538b1fc917e97e481ab9f970c6/examples/answer.rs
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let wasm = soro::constant_contract("answer", 42)?;
    std::fs::write("answer.wasm", wasm)?;
    Ok(())
}
