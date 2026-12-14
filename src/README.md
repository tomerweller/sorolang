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
   implement specialized arithmetic paths;
   [built-ins](backend/builtins.rs) lower operations and host calls.
5. [lean.rs](lean.rs) independently translates the checked representation
   to a model. See [type mapping](lean/types.rs), [value codecs](lean/codec.rs),
   [built-ins](lean/builtins.rs) and [host assembly](lean/host.rs).
   [Inference](lean/spec/infer.rs) proposes statements from the checked IR;
   [specification checking](spec.rs) translates source and standard requirements.
   The [Lean proof runner](../lean/) checks both against the model. This path
   does not consume the emitted WASM.

Both emitters read [the same Poseidon tables](poseidon.rs). The standalone
[constant emitter](backend/constant.rs) demonstrates the Rust API without the parser.

The [formatter](tooling.rs) compares compiled WASM for buildable contracts.
It checks token sequences for fragments and test companions. The
[test runner](test_runner.rs) executes compiled contracts on the
embedded host. Its [expression evaluator](test_runner/eval.rs) implements test
helpers. The [paired runner](test_runner/meter.rs) compares Soro and Rust
WASM under the same test steps. Use `run_tests` for strings, `run_test_file` for paths with
optional test companions and `run_named_tests` for inventory comparisons.
String APIs resolve imports from the working directory. For a file in another
directory, use `soro::Source::new(&text, directory).compile(30)` or call
`analyze`, `format`, `emit_lean`, `emit_shared_lean`, `emit_proofs` or `lean_assumptions`
on the same `Source`. Use `lean_host()` for the shared model's `SoroHost.lean`.

## Extending the language

Register a built-in's spelling and operation in [the signature table](ir/signatures.rs),
along with any fixed argument types, results and effects. The checked expression
carries the operation and its [structured result type](ir/types.rs) into both backends.
Use [the expression checker](ir/expressions.rs) for polymorphic operations or
literal constraints. Implement the corresponding WASM and Lean paths. Exercise both
valid and rejected calls in the [test suites](../tests/) and document the
signature and failure behavior in the [reference](../docs/README.md).
When adding a host dependency, verify the protocol it requires. A successful
default build alone does not establish protocol 28 compatibility.
