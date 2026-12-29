# Compiler and Rust API

The CLI and Rust library share one compiler. Run the following from the
repository root to build the public API documentation and execute its example:

```sh
cargo doc --locked --no-deps --open
cargo test --locked --doc
```

## Follow one contract through the compiler

Try `cargo run --locked -- analyze examples/harbor/harbor.soro`. The source declares
two modules. The report shows the effects of the functions after expansion.

1. [main.rs](main.rs) selects the command, defaults to `main.soro` and handles
   file I/O. `soro new` copies the [starter project](template.soro).
   [lib.rs](lib.rs) re-exports the string-based compiler APIs from
   [soro-compiler](../crates/soro-compiler/src/lib.rs). The compiler's
   [source map](../crates/soro-compiler/src/diagnostic.rs) turns byte
   positions into line and column diagnostics.
2. [syntax.rs](../crates/soro-compiler/src/syntax.rs) defines the syntax tree and parses statements and tests.
   The [lexer](../crates/soro-compiler/src/syntax/lexer.rs), [declaration parser](../crates/soro-compiler/src/syntax/declarations.rs)
   and [expression parser](../crates/soro-compiler/src/syntax/expressions.rs) share source offsets.
   [Import resolution](../crates/soro-compiler/src/syntax/imports.rs) reads [source packages](../packages/)
   and expands shared declarations. [modules.rs](../crates/soro-compiler/src/modules.rs) expands aliased
   contracts, resolves exports and inserts policy guards.
3. [ir.rs](../crates/soro-compiler/src/ir.rs) checks statements, computes transitive effects and rejects
   recursion before dropping unreachable functions. See [type rules](../crates/soro-compiler/src/ir/types.rs) and [expression checking](../crates/soro-compiler/src/ir/expressions.rs).
   `analyze` reports this checked representation.
4. [backend.rs](../crates/soro-compiler/src/backend.rs) emits WASM directly. [abi.rs](../crates/soro-compiler/src/abi.rs) derives
   host import names, arities and protocol bounds from the pinned host.
   [Spec encoding](../crates/soro-compiler/src/backend/spec.rs) writes the public ABI and documentation;
   [data lowering](../crates/soro-compiler/src/backend/data.rs) handles ledger operations and values;
   [calls](../crates/soro-compiler/src/backend/calls.rs) handle cross-contract results and wide arithmetic;
   [integers](../crates/soro-compiler/src/backend/integers.rs) and [fixed-point operations](../crates/soro-compiler/src/backend/fixed.rs)
   implement specialized arithmetic paths. Additive `u128` and all `i128`
   arithmetic use checked [WASM limb helpers](../crates/soro-compiler/src/backend/native.rs). Integer
   `sqrt` uses Newton iteration on the leading 64-bit word and, for larger
   inputs, extends the root two input bits at a time in WASM. `mul_div` and
   `mul_rem` retain the full 256-bit product. The host packs and unpacks large
   values. Division or remainder by zero on `i128`, including `mul_div` and
   `mul_rem`, raises `Object/ArithDomain` through a host import;
   [built-ins](../crates/soro-compiler/src/backend/builtins.rs) lower operations and host calls.
5. [Guarantee extraction](../crates/soro-compiler/src/guarantees/) uses
   the checked IR: explicit [specifications](../crates/soro-compiler/src/spec.rs), module policy guards,
   the Fungible profile and bounded symbolic inference. The results feed the
   [lock renderer](../crates/soro-compiler/src/guarantees/lock.rs) and
   [host observers](test_runner/verification/observe.rs).
6. [Certora integration](../crates/soro-compiler/src/certora/mod.rs) attaches Certora Prover WASM verification rules and
   reachability witnesses to the unmodified release WASM module (verifying
   section and body preservation) and runs Certora Prover 8.22.0-soro.3 (`-smt_useBV`).

The backend reads [the Poseidon tables](../crates/soro-compiler/src/poseidon.rs). The standalone
[constant emitter](../crates/soro-compiler/src/backend/constant.rs) demonstrates the Rust API without the parser.

For unsigned 32- or 64-bit words `hi` and `lo`, the backend packs
`hi as u128 * 18446744073709551616u128 + lo as u128`
directly into a `u128`. Both words are evaluated once, in order. The full
range fits without importing `u256` arithmetic for this expression.

The [formatter](../crates/soro-compiler/src/tooling.rs) checks the full token sequence,
including inline tests, and compares compiled WASM for buildable contracts. The
[test runner](test_runner.rs) executes compiled contracts on the
embedded host. Its [expression evaluator](test_runner/eval.rs) implements test
helpers. [Test bindings](test_runner/binding.rs) keep the types needed to
index and compare collections, events and authorization trees. The
[paired runner](../crates/soro-conformance/src/lib.rs) compares Soro and Rust
WASM under the same test steps. Use `run_tests` for strings, `run_test_file` for paths with
optional test companions and `run_named_tests` for inventory comparisons.
String APIs resolve imports from the working directory. For a file in another
directory, use `soro::Source::new(&text, directory).compile()` or call
`analyze`, `format`, `guarantees` or `emit_certora()` on the same `Source`.
Use `emit_certora_with_guarantees()` to get the bundle and the guarantees
used to build it in one compilation, or `certora_domain(true)` to select
bounded `i128` inputs and snapshots. At the checked IR level,
`certora::Release::new` derives the WASM and classified obligations from
one program. Call `bundle()` before consuming the release with `into_parts()`
for host execution. This keeps the release bytes and obligations together
even when symbolic verification is unavailable.
`certora::prove_bundle` and `certora::prove_harness` return `certora::ProveError`
on failure. Its `mismatches` map gives the unexpected verdicts by rule name
for a complete run. An empty map on error means the run was inconclusive.
The constant `soro::PROTOCOL` identifies the only supported target, protocol 30.

`Source::guarantees()` exposes method parameters, results and invariant binders
as [`soro::Type`](../crates/soro-compiler/src/ir/types.rs). Match `Type::Named(name)` for a declared type
and `Type::Fixed(32)` for `Bytes32`. Use `children()` to walk nested collections
and tuples. `Type::Void` means a method has no result; `Type::Unit` is a value.
Formatting a type uses Soro syntax, such as `[Address: (Bytes32, Any)]?`,
in diagnostics and lock files. Serde preserves the enum variants and their
fields so obligation digests can distinguish types with identical spellings.

## Extending the language

Register a built-in's spelling and operation in [the signature table](../crates/soro-compiler/src/ir/signatures.rs),
along with any fixed argument types, results and effects. The checked expression
carries the operation and its [structured result type](../crates/soro-compiler/src/ir/types.rs) into the backend.
Use [the expression checker](../crates/soro-compiler/src/ir/expressions.rs) for polymorphic operations or
literal constraints. Implement the corresponding WASM lowering path, exercise both
valid and rejected calls in the [test suites](../tests/) and document the
signature and failure behavior in the [reference](../docs/README.md).
When adding a host dependency, verify that protocol 30 supports it.
