# Checking Soro WASM with Certora Sunbeam

This experiment preserves results for the stock 8.22.0 release. For the
current fork, see the [host controls](https://github.com/tomerweller/CertoraProver/blob/8.22.0-soro.3/scripts/soroban-controls.py)
and [Soro verification suite](../../tests/README.md). The fork handles
value-returning branches, incremental vector keys and authorization request
traces. The original lowering choices remain in production code to keep
release bytes and host costs stable.

This is a local diagnostic probe outside CI. Its handwritten harness is
separate from the [generated rules](../../spec/verification.md) used by
`soro verify`. The results below describe only the probe.

Certora's open-source prover 8.22.0 checked three unmodified Soro contracts
locally without a Rust contract, cloud account or API key: a
[persistent counter](counter.soro), [Tallies](../../examples/tallies/tallies.soro)
and the [SEP-41 Token](../../examples/token/token.soro). The [probe](check.py)
inserts verification-only imports and appends a handwritten WASM rule to the
compiler output, using symbolic inputs and Certora's Soroban host model.

## Results

| Suite | Case | Observed result |
| --- | --- | --- |
| Counter | Original (`increment`) | Verified |
| Counter | Reachability witness (`assert(0)` after checks) | Violated |
| Counter | Substitute subtraction for addition | Violated |
| Counter | Remove authorization call | Violated |
| Counter | Remove persistent write | Violated |
| Tallies | Original (`increment` with address-keyed storage) | Verified |
| Tallies | Reachability witness | Violated |
| Tallies | Substitute subtraction for addition | Violated |
| Tallies | Remove authorization call | Violated |
| Tallies | Remove persistent write | Violated |
| Token | `transfer` (distinct accounts + third account unchanged) | Verified |
| Token | `transfer` reachability witness | Violated |
| Token | `transfer` remove authorization call | Violated |
| Token | `transfer` remove recipient balance write | Violated |
| Token | `transfer` self-transfer (`from == to`) | Verified |
| Token | `transfer` self-transfer reachability witness | Violated |
| Token | `burn` (balance, third account unchanged, supply) | Verified |
| Token | `burn` reachability witness | Violated |
| Token | `burn` remove authorization call | Violated |
| Token | `burn` remove supply write | Violated |
| Token | `mint` (stored owner auth, balance, third account, supply) | Verified |
| Token | `mint` reachability witness | Violated |
| Token | `mint` reachability witness with `alt` key absent | Violated |
| Token | `mint` remove authorization call | Violated |
| Token | `mint` remove supply write | Violated |
| Token | `mint` wrong instance owner key (two populated keys, distinct addresses) | Violated |
| Token | `mint` wrong instance owner key reachability witness | Violated |

## Compiler lowering notes

Two standard [lowering choices](../../crates/soro-compiler/src/backend.rs) allow Certora 8.22.0 to
analyze unmodified Soro release WASM without verification-only rewrites:

- **Local `if` joins.** Value-returning structured `if (result ...)` blocks are
  lowered through pooled function locals (`if ... local.set $j else ... local.set $j end local.get $j`).
  Certora 8.22.0 stops before solving on value-returning `if` blocks with
  “The `havocify` pass should convert havoc exprs to havoc cmds before trying
  to generate tac.”
- **Single-call vector keys.** Vector storage keys (1 to 32 elements) are
  constructed in one `vec_new_from_linear_memory` host call rather than
  incremental `vec_new` + `vec_push_back` sequences. One host allocation reduces
  metered CPU on the live Soroban host and exposes the full key value to
  Certora's storage model, which leaves incremental `vec_push_back` key digests
  unconstrained.

## Scope and limitations

- For Counter and Tallies, the rule reads the old counter, calls `increment` and
  checks that the returned value equals the old value plus the input, the getter
  returns that value and the address is authorized in the model.
- For Token, the rules restrict balances and amounts to non-negative small
  `i128` values (`<= 2^32 - 1`) so sums stay within small `i128` immediate tags.
  They check authorization, updated balances, unchanged balance for an arbitrary
  distinct third account and supply updates (or conservation).
- The authorization check observes a predicate (`CERTORA_SOROBAN_is_auth`), not
  invocation scope or the exact sequence of requests.
- Each reachability witness (`assert(0)` failing) shows that at least one path
  reaches the end of the rule; it does not establish that all valid calls
  succeed. The rules do not check rollback, events, allowances or full 128-bit
  object arithmetic.
- The probe records each original WASM SHA-256, requires a byte-exact round trip
  through WAT after stripping synthesized names, adds three verification imports,
  a host comparison import for the rule's address comparisons
  and one rule, and checks on every positive rule that all original imports,
  exports and function bodies are unchanged after accounting for import-index
  relocation. The `mint` rule encodes the declared `owner` instance key
  independently via Soroban's `SymbolSmall` layout rather than extracting it
  from compiled code. These are checks on the instrumented copies under
  Certora's model, not proofs about the live host.

## Reproduce

Use Java 21, Python 3.11+, wasm-tools 1.264.0, rustfilt 0.2.1, Z3 4.13.4
and cvc5 1.5.0 on PATH. From the repository root:

```sh
cargo build --locked
gh release download 8.22.0 -R Certora/CertoraProver \
  -p certora-prover-8.22.0.jar -D target
python3 correctness/sunbeam/check.py target/certora-prover-8.22.0.jar
```

Pass `--suite counter`, `--suite tallies` or `--suite token` to run a single
contract suite. The [release JAR](https://github.com/Certora/CertoraProver/releases/tag/8.22.0)
tested had SHA-256 `8eaaaf21017e9a58697d55d7a4c3a470736771a85325a21988d568ff67e9091c`.
The probe checks this digest before running Java and rejects duplicate JSON
fields, including conflicting verdicts for the same rule.
If the Java proxy parser fails on `::1`, prefix the Python command with
`env -u NO_PROXY -u no_proxy`. Each run writes fresh artifacts and reports
under `target/sunbeam/`. The script requires both the expected rule verdict
and exit status; a timeout or prover error fails the run.
