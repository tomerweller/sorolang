# Test suites

From the repository root, `cargo test --locked` runs the default Rust tests,
including local execution of the imported Soro test cases. It does not need
the upstream Rust repositories or a Stellar account. Use `cargo test --locked
--test NAME` to run one target from the first column.

| Target | What it checks |
| --- | --- |
| `audit`, `outputs` | Static effects and findings; safe file replacement when output paths alias inputs |
| `bn254`, `spec` | BN254 G1 host operations against the SDK; specification erasure, validation and runtime observations |
| `contract`, `verification` | Host execution, exported signatures and unified verification |
| `mutation` | Contract mutation reports: test and native spec detections, inferred-only observations, discarded properties and the shared budget for root code, imports and policy guards |
| `syntax`, `language`, `calls`, `modules` | Types, arithmetic, recoverable calls, module expansion and policy checks |
| `i128_costs` | Per-invocation CPU and memory limits for signed arithmetic, including full-width operands, wide products and traps. Run with `-- --nocapture` for the individual measurements. |
| `strkey` | Address text conversions in contracts, test helpers and diagnostics |
| `tools`, `examples` | Formatter and runner behavior; deterministic compilation, WASM validation and rejection of inline tests in example contracts |
| `token`, `nft`, `identity`, `compliance` | Contract behavior and interactions on the host |
| `upstream` | Native `.test.soro` cases, including local suites, plus exact executed names for the [Stellar and OpenZeppelin inventories](../conformance/README.md#native-soro-tests) |
| `conformance` | Soro scenarios by default; paired optimized Rust WASM with the [comparison setup](../conformance/README.md) |
| `correctness` | Arithmetic, branching and independent translation checks by default. Opt in to signed authorization, [Blend](../examples/blend/), [AMM](../conformance/README.md#soroswap-and-aquarius) and [protocol](../conformance/README.md#reflector-and-soroban-governor) comparisons, plus [generated and differential checks](../correctness/README.md) |
| `certora` | Bundle validation by default; opt-in Certora Prover 8.22.0-soro.4 proofs (`--ignored`) covering locked contracts, policies, bitvector tag primitives and negative controls |

The paired invocation tests live in `soro-conformance`. Run them with
`-p soro-conformance --lib` and `--ignored` after building the
[reference artifacts](../conformance/README.md).
The separate [PageBook replay](../examples/pagebook/replay.py) runs pinned
Rust SDK test bodies against both release artifacts. Run it from the repository
root with `python3 examples/pagebook/replay.py`; it fetches the reference.

## Choose local checks

Start with `cargo test --locked --workspace`. Add the relevant rows below from the repository root.

| Change | Additional checks |
| --- | --- |
| Rust | `cargo fmt --check` and `cargo clippy --locked --workspace --all-targets -- -D warnings` |
| Rust API documentation | `RUSTDOCFLAGS="-D missing_docs -D rustdoc::broken_intra_doc_links" cargo doc --no-deps --locked` |
| Unified verification or `.spec.lock` changes | After the [prover preflight](#check-the-local-prover-environment), run `cargo build --locked` then `python3 tests/verify_ci.py` |
| Syntax, diagnostics, built-ins, test helpers or reference examples | `npm --prefix docs run check` ([Node setup](../docs/README.md)) |
| Reference pages, links or layout | After the example checks, `npm --prefix docs run build` |
| Checked IR, guarantees or Certora rule emission | After the [prover preflight](#check-the-local-prover-environment), run `cargo test --locked --test certora -- --ignored` |
| WASM lowering, host behavior or benchmark inputs | `python3 -m unittest discover -s tests -p 'test_*_ci.py'` for the compiler mutation sites, then [Differential and mutation checks](../correctness/README.md#reproduce) and [benchmark refresh](../conformance/README.md#refresh-the-comparison) |
| Soroswap, Aquarius, Reflector or Governor contracts and packages | [AMM comparisons](../conformance/README.md#soroswap-and-aquarius) or [protocol comparisons and replay](../conformance/README.md#reflector-and-soroban-governor) |

## Check the local prover environment

Use Java 21, Certora Prover 8.22.0-soro.4, Z3 4.13.4, cvc5 1.5.0 and rustfilt
0.2.1. See the [CI workflow](../.github/workflows/ci.yml) for the pinned
downloads and SHA-256 checks. Put the JAR in `certora-tools/` and the three
native executables in `certora-tools/bin/` as in CI.

Download the [Soro fork](https://github.com/tomerweller/CertoraProver/releases/tag/8.22.0-soro.4)
with `gh release download 8.22.0-soro.4 -R tomerweller/CertoraProver -p certora-prover-8.22.0-soro.4.jar -D certora-tools`.
For the linked Swap control, use a Java 21 JDK, GNU `timeout` and put the fork's companion
JAR beside the prover with `gh release download soroban-linked-6 -R tomerweller/CertoraProver -p soroban-linked-6.jar -D certora-tools`.
Run `cargo test --locked --test certora settlement::linked_swap -- --ignored --nocapture`
to see host replays, release and mutant hashes, assertions and counterexamples.
Set `SORO_LINKED_REPORT` to a file path for the JSON evidence that CI uploads
as `linked-swap`. Both the bundled controls and the proof have a 90-second
deadline per JVM, with a five-second grace period before forced termination.
The bundled controls check result values on all three paths of each of six
branch fixtures. The main prover control `prove_nested_if_results_and_refute_swapped_arms`
checks all three results of a nested conditional and requires a counterexample
when either condition is inverted.
For the main prover, `SORO_CERTORA_WALL_SECS` limits the entire JVM run,
including startup and report generation. The local default is 3,600 seconds.
CI allows 1,500 seconds for each PausableToken bundle and 300 seconds for
other runs. A separate step deadline leaves time to upload failure logs,
instrumented WASMs and any available reports.
Soro enables `-Dcvt.soroban.wholeQuery=true`. Full-width inductive bundles
use `-Dcvt.soroban.scalarDefs=true` and one Z3 configuration with a
150-second initial budget. The two token jobs also set
`-Dcvt.soroban.smallWitness=true` to search for counterexamples on small
ledgers alongside the unrestricted solver. Only the unrestricted query
can prove a property.

Check the environment **inside Cargo's test process**. A version manager's
shim can change `PATH` when launching Cargo, or fail to find a project-local
version after the prover switches to a temporary directory. A successful
`rustfilt --version` in your interactive shell does not rule this out.

From the repository root on x86-64 Linux, set `RUST_BIN` and `JAVA_HOME` to
absolute installation directories (`RUST_BIN` contains `cargo` and `rustc`).
Use a fresh shell for the following commands. Its temporary directory is
removed when the shell exits unless `SORO_KEEP_CERTORA=1`. The temporary Cargo runner
checks both working directories and lists the ignored tests without running
proofs. Use the same shell for the checks in the table above.

```sh
export PATH="$PWD/certora-tools/bin:${JAVA_HOME:?}/bin:${RUST_BIN:?}:/usr/bin:/bin"
export SORO_CERTORA_JAR="$PWD/certora-tools/certora-prover-8.22.0-soro.4.jar"
export LINKED_CHECKSUM="$PWD/tests/certora/linked.sha256"
mkdir -p target
export TMPDIR="$(mktemp -d "$PWD/target/prover.XXXXXXXX")"
trap '[ "${SORO_KEEP_CERTORA:-}" = 1 ] || rm -rf "$TMPDIR"' EXIT
cat > "$TMPDIR/preflight" <<'SH'
#!/bin/sh
set -eu
probe() {
    pwd
    for tool in cargo rustc java z3 cvc5 rustfilt; do
        path=$(command -v "$tool")
        sha256sum "$path"
        "$path" --version
    done
    echo "8e686250de44327aa69e519b00b99c029f113bf4e5710b922d945efb8f154da7  $SORO_CERTORA_JAR" | sha256sum -c
    (cd "$(dirname "$SORO_CERTORA_JAR")" && sha256sum -c "$LINKED_CHECKSUM")
}
probe
(cd "$(mktemp -d "$TMPDIR/check.XXXXXXXX")" && probe)
exec "$@"
SH
CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="sh $TMPDIR/preflight" \
    cargo test --locked --test certora -- --ignored --list
```

Confirm both sets of paths, hashes and versions agree with the intended
installations before running proofs. To investigate a run, set
`export SORO_KEEP_CERTORA=1` beforehand. Inspect `prover.log` and each
`Reports/Results.txt` under the retained directories, including passing
cases. A shim error during WASM name demangling can surface as a closed
stream or broken pipe. Check the stack trace and tool diagnostics before
attributing a failure to the solver. A rule marked `TIMEOUT` is not a
successful negative control.

## Where to add a regression

Use the smallest test that reproduces the failure. Add a second check when it
has an independent oracle, such as a Rust SDK contract or a Certora rule.

- Contract behavior: `examples/name/name.test.soro` beside `name.soro`. The `upstream`
  suite discovers local companions and checks imported names against inventories.
  In an imported suite, prefix Soro-only regressions with `local::`, for example
  `test "local::reject_invalid_amounts"`. These tests run locally and in CI,
  but are excluded from upstream name comparisons and paired Rust measurements.
- Compiler diagnostics, malformed host values and call boundaries: the relevant
  Rust target above. Use `conformance` for comparisons with Rust SDK WASM.
- Inferred behavior: review `soro verify examples/name/name.soro --infer` and
  save a regression baseline with `--lock`. Add independent requirements in a
  `spec` block. For user-facing examples and expected
  diagnostics, use [executable documentation](../docs/README.md#authoring).

## Reproduce a failure

For locked proof baselines, `tests/verify_ci.py` checks the exported rule
names and expected verdicts as well as totals. When a specification changes,
review the affected postconditions, invariant steps and witnesses against
the source and lock before changing the expected inventory.

The CI controls job runs `tests/proof_ci.py controls` after building the CLI.
It checks the names of all five host failure tests and 32 ignored Certora
tests against `CONTROLS`. The proof summary requires both lists of passes.
The false Tallies postcondition must refute `__certora_method_increment`,
leave all other verdicts unchanged and prevent the lock check. Both Tallies
and the token control check the CLI diagnostics and the complete rule map
from the prover. A timeout or an unrelated failure fails the control.
Rust negative controls compare the exact set of unexpected verdicts,
including vacuous witnesses. Missing, extra or inconclusive results and
inconsistent exit codes leave `ProveError::mismatches` empty.

`python3 tests/verify_ci.py TokenMutations` runs a separate
PausableToken bundle. The five balance assertions and the existing mint
postcondition must fail, as must the impossible payment witness. The
`approve` and `burn` postconditions must catch reversed topics and a
zeroed amount even though both methods still emit one event. Native
`satisfy` witnesses normally report `SUCCESS`; deliberate `assert(false)`
reachability checks normally report `FAIL`. CI checks the entire mutated
verdict map separately from the unmodified contract's lock and proof totals.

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
