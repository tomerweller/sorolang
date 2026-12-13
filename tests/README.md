# Test suites

From the repository root, `cargo test --locked` runs the default Rust tests,
including local execution of the imported Soro test cases. It does not need
the upstream Rust repositories or a Stellar account. Use `cargo test --locked
--test NAME` to run one target from the first column.

| Target | What it checks |
| --- | --- |
| `contract`, `translation` | Host execution and exported signatures; independent translation check for a small arithmetic subset |
| `syntax`, `language`, `calls`, `modules` | Types, arithmetic, recoverable calls, module expansion and policy checks |
| `tools`, `examples` | Formatter and runner behavior; deterministic compilation and WASM validation for every example contract |
| `token`, `nft`, `identity`, `compliance` | Contract behavior and interactions on the host |
| `upstream` | Native `.test.soro` cases, including local suites, plus exact executed names for [imported suites](../conformance/README.md#native-soro-tests) |
| `conformance` | Soro scenarios by default; paired optimized Rust WASM with the [comparison setup](../conformance/README.md) |
| `correctness` | Signed authorization, [Blend comparisons](correctness/blend.rs) and [generated and differential checks](../correctness/README.md), some requiring external artifacts |
| `lean` | Opt-in comparisons with generated models; see [Lean prerequisites](../lean/README.md#run-the-checks) |

## Choose local checks

Start with `cargo test --locked`. Add the relevant rows below from the repository root.

| Change | Additional checks |
| --- | --- |
| Rust | `cargo fmt --check` and `cargo clippy --locked --all-targets -- -D warnings` |
| Syntax, diagnostics, built-ins, test helpers or reference examples | `cargo build --locked` then `npm --prefix docs run check` ([Node setup](../docs/README.md)) |
| Reference pages, links or layout | After the example checks, `npm --prefix docs run build` |
| Checked IR, Lean semantics or proofs | [Regenerate models and compare with the host](../lean/README.md#run-the-checks) |
| WASM lowering, host behavior or benchmark inputs | [Differential and mutation checks](../correctness/README.md#reproduce) and [benchmark refresh](../conformance/README.md#refresh-the-comparison) |

## Where to add a regression

Use the smallest test that reproduces the failure. Add a second check when it
has an independent oracle, such as a Rust SDK contract or a Lean theorem.

- Contract behavior: `examples/name/name.test.soro` beside `name.soro`. The `upstream`
  suite discovers local companions and checks imported names against inventories.
- Compiler diagnostics, malformed host values and call boundaries: the relevant
  Rust target above. Use `conformance` for comparisons with Rust SDK WASM.
- Invariants: `examples/name/name.spec.lean`. For user-facing examples and expected
  diagnostics, use [executable documentation](../docs/README.md#authoring).

## Reproduce a failure

```sh
cargo test --locked --test tools -- --nocapture
cargo test --locked --test upstream stellar
cargo run --locked -- test examples/tallies/tallies.soro
```

For a failing inventory case, find its contract in `conformance/*.txt` and
run the contract path as in the last command. The runner reads the companion
file automatically. `*.test.soro` files are tests, not standalone contracts.
To compare with the original SDK tests, use the separate
[upstream replay](../conformance/README.md#replaying-upstream-tests).

[Fixtures](fixtures/) supply small contracts used only in tests.
[ApprovingAccount](fixtures/approving_account.soro) records authentication
contexts without verifying a signature. [Probe](fixtures/probe.soro) asks for
authorization so callers can inspect which operations were authorized.
