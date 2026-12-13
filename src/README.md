# Compiler and Rust API

The CLI and Rust library share one compiler. Run the following from the
repository root to build the public API documentation and execute its example:

```sh
cargo doc --locked --no-deps --open
cargo test --locked --doc
```

## Follow one contract through the compiler

Try `cargo run --locked -- analyze examples/harbor.soro`. The source declares
two modules. The report shows the effects of the functions after expansion.

1. [main.rs](main.rs) selects the command, defaults to `main.soro` and handles
   file I/O. [lib.rs](lib.rs) exposes the string-based APIs and turns source
   byte positions into line and column diagnostics.
2. [syntax.rs](syntax.rs) lexes source and parses declarations, expressions,
   statements and tests. [modules.rs](modules.rs) expands the bundled
   [standard library](../stdlib/), resolves exports and inserts policy guards.
3. [ir.rs](ir.rs) checks types, validates calls, computes transitive effects
   and rejects recursion. `analyze` reports this checked representation.
4. [backend.rs](backend.rs) emits WASM directly. [abi.rs](abi.rs) derives
   host import names, arities and protocol bounds from the pinned host.
   [Data lowering](backend/data.rs) includes the public contract specification;
   [calls](backend/calls.rs) handle cross-contract results and wide arithmetic;
   [built-ins](backend/builtins.rs) lower operations and host calls.
5. [lean.rs](lean.rs) independently translates the checked representation
   to a model. See [type mapping](lean/types.rs), [value codecs](lean/codec.rs),
   [built-ins](lean/builtins.rs), [host assembly](lean/host.rs) and the
   [Lean proof guide](../lean/). This path does not consume the emitted WASM.

The [formatter](tooling.rs) compares compiled output before returning new
source. The [test runner](test_runner.rs) executes compiled contracts on the
embedded host. Use `run_tests` for strings, `run_test_file` for paths with
optional test companions and `run_named_tests` for inventory comparisons.

## Extending the language

For a new built-in, check argument and result types and record effects in
`ir.rs`. Implement the corresponding WASM and Lean paths. Exercise both
valid and rejected calls in the [test suites](../tests/) and document the
signature and failure behavior in the [reference](../docs/README.md).
When adding a host dependency, verify the protocol it requires. A successful
default build alone does not establish protocol 28 compatibility.
