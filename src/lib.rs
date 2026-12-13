//! Compile Soro contracts to Soroban WebAssembly, run local tests, or generate
//! Lean models of the type-checked contract. Compilation operates on source
//! strings and returns bytes without writing any files.
//!
//! ```
//! let source = r#"
//! contract Answer {
//!     pub view fn answer() -> u32 { return 42 }
//! }
//! test "answer" { assert answer() == 42 }
//! "#;
//! let wasm = soro::compile(source)?;
//! assert!(wasm.starts_with(b"\0asm"));
//! assert_eq!(soro::run_tests(source)?, 1);
//! # Ok::<(), String>(())
//! ```

mod abi;
mod backend;
mod ir;
mod lean;
mod modules;
mod poseidon;
mod syntax;
mod test_runner;
mod tooling;
pub use backend::constant_contract;
pub use modules::{bundled_extensions, bundled_modules, package_members};
pub use test_runner::{run_named_tests, run_test_file, run_tests};
pub use tooling::format_source;
type Result<T> = std::result::Result<T, (usize, String)>;

/// Compile one contract for protocol 30, excluding tests from the emitted module.
/// Source diagnostics start with the one-based line and column.
pub fn compile(source: &str) -> std::result::Result<Vec<u8>, String> {
    compile_for_protocol(source, 30)
}

/// Compile for protocol 28 or 30. Unsupported targets and host imports that
/// are unavailable on the selected protocol return an error.
pub fn compile_for_protocol(source: &str, protocol: u32) -> std::result::Result<Vec<u8>, String> {
    if !matches!(protocol, 28 | 30) {
        return Err("supported target protocols: 28, 30".into());
    }
    process(source, |ir| backend::emit(ir, protocol))
}

/// Report the static effects of each function, including calls through helpers.
/// This runs module expansion and type checking without executing the contract.
pub fn analyze(source: &str) -> std::result::Result<String, String> {
    process(source, |ir| Ok(ir.report()))
}

/// Generate a standalone Lean model with the logical host included.
/// Checking the generated definitions alone proves no contract property.
pub fn emit_lean(source: &str) -> std::result::Result<String, String> {
    process(source, lean::emit)
}
/// Generate `SoroHost.lean` for use with [`emit_shared_lean`].
pub use lean::runtime as lean_host;
/// Generate a contract module importing `SoroHost` for cross-contract proofs.
/// Compile the output of [`lean_host`] first, using the same compiler revision.
pub fn emit_shared_lean(source: &str) -> std::result::Result<String, String> {
    process(source, lean::shared)
}
/// List static model dependencies across all branches, independently of any proof.
pub fn lean_assumptions(source: &str) -> std::result::Result<String, String> {
    process(source, lean::assumptions)
}

fn process<T>(
    source: &str,
    f: impl FnOnce(&ir::Typed) -> Result<T>,
) -> std::result::Result<T, String> {
    syntax::parse(source)
        .and_then(modules::expand)
        .and_then(ir::check)
        .and_then(|c| f(&c))
        .map_err(|(at, msg)| {
            let before = &source[..at];
            let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
            let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
            format!("{line}:{column}: {msg}")
        })
}
