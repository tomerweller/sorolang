//! Compile Soro contracts to Soroban WebAssembly, run local tests, or verify
//! compiled contracts directly with Certora Prover. Compilation operates on
//! source strings and returns bytes without writing any files. Imports read
//! local files relative to the working directory unless you supply a [`Source`].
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

#[cfg(test)]
mod certora_storage_tests;
#[cfg(test)]
mod protocol_tests;
mod test_runner;

#[doc(hidden)]
pub use soro_compiler::wasm_bytes;
pub use soro_compiler::{
    DEFAULT_PROTOCOL, STANDARD, Source, TEST_HELPERS, Type, analyze, builtin_signatures, certora,
    compile, compile_for_protocol, constant_contract, emit_certora, format_source, guarantees,
    publish, validate_protocol,
};
#[doc(hidden)]
#[cfg(feature = "meter-harness")]
pub use test_runner::harness;
#[doc(hidden)]
pub use test_runner::resources;
pub use test_runner::verification;
pub use test_runner::{run_named_tests, run_test_file, run_tests};

pub(crate) use soro_compiler::{
    Result, audit, backend, diagnostic, format_error, ir, modules, output, spec, syntax,
};
