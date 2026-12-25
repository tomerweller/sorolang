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
   [lib.rs](lib.rs) exposes the string-based APIs and turns source
   byte positions into line and column diagnostics.
2. [syntax.rs](syntax.rs) defines the syntax tree and parses statements and tests.
   The [lexer](syntax/lexer.rs), [declaration parser](syntax/declarations.rs)
   and [expression parser](syntax/expressions.rs) share source offsets.
   [Import resolution](syntax/imports.rs) reads [source packages](../packages/)
   and expands shared declarations. [modules.rs](modules.rs) expands aliased
   contracts, resolves exports and inserts policy guards.
3. [ir.rs](ir.rs) checks statements, computes transitive effects and rejects
   recursion before dropping unreachable functions. See [type rules](ir/types.rs) and [expression checking](ir/expressions.rs).
   `analyze` reports this checked representation.
4. [backend.rs](backend.rs) emits WASM directly. [abi.rs](abi.rs) derives
   host import names, arities and protocol bounds from the pinned host.
   [Spec encoding](backend/spec.rs) writes the public ABI and documentation;
   [data lowering](backend/data.rs) handles ledger operations and values;
   [calls](backend/calls.rs) handle cross-contract results and wide arithmetic;
   [integers](backend/integers.rs) and [fixed-point operations](backend/fixed.rs)
   implement specialized arithmetic paths. Additive `u128` and all `i128`
   arithmetic use checked [WASM limb helpers](backend/native.rs). Integer
   `sqrt` uses Newton iteration on the leading 64-bit word and, for larger
   inputs, extends the root two input bits at a time in WASM. `mul_div` and
   `mul_rem` retain the full 256-bit product. The host packs and unpacks large
   values. A zero divisor preserves the previous error: immediate fast paths
   trap in WASM, and other cases request `Object/ArithDomain` from the host
   using two constant zeroes;
   [built-ins](backend/builtins.rs) lower operations and host calls.
5. [guarantees.rs](guarantees.rs) extracts backend-independent guarantees from
   the checked IR: explicit [specifications](spec.rs), module policy guards,
   standard profiles and bounded symbolic inference, plus canonical `.spec.lock`
   rendering and host runtime observations.
6. [Certora integration](certora/mod.rs) attaches Certora Prover WASM verification rules and
   reachability witnesses to the unmodified release WASM module (verifying
   section and body preservation) and runs Certora Prover 8.22.0-soro.1 (`-smt_useBV`).

The backend reads [the Poseidon tables](poseidon.rs). The standalone
[constant emitter](backend/constant.rs) demonstrates the Rust API without the parser.

For unsigned 32- or 64-bit words `hi` and `lo`, the backend packs
`hi as u128 * 18446744073709551616u128 + lo as u128`
directly into a `u128`. Both words are evaluated once, in order. The full
range fits without importing `u256` arithmetic for this expression.

The [formatter](tooling.rs) compares compiled WASM for buildable contracts.
It checks token sequences for fragments and test companions. The
[test runner](test_runner.rs) executes compiled contracts on the
embedded host. Its [expression evaluator](test_runner/eval.rs) implements test
helpers. The [paired runner](test_runner/meter.rs) compares Soro and Rust
WASM under the same test steps. Use `run_tests` for strings, `run_test_file` for paths with
optional test companions and `run_named_tests` for inventory comparisons.
String APIs resolve imports from the working directory. For a file in another
directory, use `soro::Source::new(&text, directory).compile(30)` or call
`analyze`, `format`, `guarantees`, `emit_certora` or `certora_assumptions`
on the same `Source`.

`Source::guarantees()` exposes method parameters, results and invariant binders
as [`soro::Type`](ir/types.rs). Match `Type::Named(name)` for a declared type
and `Type::Fixed(32)` for `Bytes32`. Use `children()` to walk nested collections
and tuples. `Type::Void` means a method has no result; `Type::Unit` is a value.
Formatting a type uses Soro syntax, such as `[Address: (Bytes32, Any)]?`,
in diagnostics and lock files. Serde preserves the enum variants and their
fields so obligation digests can distinguish types with identical spellings.

## Extending the language

Register a built-in's spelling and operation in [the signature table](ir/signatures.rs),
along with any fixed argument types, results and effects. The checked expression
carries the operation and its [structured result type](ir/types.rs) into the backend.
Use [the expression checker](ir/expressions.rs) for polymorphic operations or
literal constraints. Implement the corresponding WASM lowering path, exercise both
valid and rejected calls in the [test suites](../tests/) and document the
signature and failure behavior in the [reference](../docs/README.md).
When adding a host dependency, verify the protocol it requires. A successful
default build alone does not establish protocol 28 compatibility.

Internal replay can also target older contract protocols. Before protocol
23, `bytes(String)` and `utf8(Bytes)` copy the original octets through
reusable guest memory, without validating UTF-8. Before protocol 22,
`host::deploy` uses `create_contract` only for `[] as [Any]`.
Dynamic or nonempty constructor arguments still require protocol 22.
These replay targets do not change the protocols accepted by the CLI.
