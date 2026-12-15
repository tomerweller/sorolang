# Correctness evidence and review scope

The [gates](PLAN.md) apply to specific pairs of programs on protocol 30. They do not establish equivalence to arbitrary Rust SDK contracts. C10 requires an independent review and remains open until a reviewer records a decision on a frozen commit.

The [local Certora Sunbeam experiment](sunbeam/) checks a Soro-compiled
counter and three WASM mutations. It also reproduces a prover failure on Tallies.

## Reproduce

Use Python 3.11+, Rust 1.95.0 with `wasm32v1-none`, Stellar CLI 30.0.1, wasm-tools 1.264.0 and Lean 4.36.0. The [CI workflow](../.github/workflows/ci.yml) pins the tools. From the repository root:

```sh
python3 conformance/build.py
python3 conformance/blend.py
python3 conformance/amm.py
python3 conformance/protocols.py
python3 correctness/generate.py
cargo test --locked
python3 correctness/report.py
lean -DwarningAsError=true correctness/Primitives.lean
```

The report runs release-mode tests including the otherwise ignored large suites, then compiles the mutants. See `target/correctness.md` or the Actions job summary. Proof results appear separately in the `proofs` job. The [Stellar scenarios](../conformance/README.md#what-the-vectors-compare) have their own narrower observation sets.

The Python scripts in this directory resolve repository inputs and `target/` relative to their own location. To check just the generated programs after running `generate.py`, use `cargo test --locked --release --test correctness generated_programs -- --ignored --exact` from the repository root.

## What Lean checks

The [primitive proofs](Primitives.lean) cover specific integer representations and operations. Contract proofs have a different scope: they reason about the typed program before WASM lowering. For example, the [inferred Tallies theorems](../examples/tallies/tallies.spec.lock) establish authorization failure under a stated policy and rollback on failure. Neither set of theorems establishes that every emitted module implements its model.

See the [contract verification evidence](../spec/lean-manifest.md) and
[run the Lean checks](../lean/README.md#run-the-checks) independently of the benchmark setup.

## Evidence

| Gate | Executed scope |
|---|---|
| C1 | `trace_examples`, `stateful`, `token_model`: typed XDR outcomes, ledger entries including durability and live-until, authorization trees, events with failed-call flags and host call/return diagnostics. Compare after each operation. Includes explicit contract error 1, trapped arithmetic, rejected token operations, TTL changes and nested swaps. |
| C2 | 1,000,000 typed ABI invocations per side across `u32` and `i128` add, subtract, multiply and divide. Compare Rust and Soro WASM outcomes, including error identity, and native checked arithmetic. Edges include zero divisors, MIN / −1 and signed immediate/object boundaries. |
| C3 | 100,000 four-step sequences of per-address increments with overflow and recovery. Another 1,000 sequences of 12 token operations cover mint, transfer, self-transfer and burn. Read both balances after every operation, check supply against an independent model and require unchanged ledger on failure. |
| C4 | Record both swap trees, sign the other implementation's requirements with a deterministic test key and enforce them through `set_auths` and an Ed25519-checking native account. Check success, replay, missing credentials, swapped principals, reordered scope, missing child, expired credential and bad signature. The two test accounts share a key. |
| C5 | 10,000 distinct arithmetic expressions in branching entry programs, packed 100 per module per language. Four input pairs per program. Includes `+`, `-`, `*`, `/`, `%` and 1,000 bounded `repeat` loops. The generator uses neither Soro parser nor IR. The primitive and program suites compare typed outcomes, not side effects. |
| C6 | Curated mutants cover overflow, sign extension, comparison boundary, missing auth, reversed scope, reversed topics, TTL target, durability and receipt classification. Each site must match exactly once. The runner requires a passing baseline and the targeted behavioral failure in an isolated copy. The report checks every detection against the [mutation list](mutate.py). |
| C7 | The differential, replay and benchmark jobs run on pushes to `main` and on PRs that change compiler, contract or differential test inputs for protocol 30. These gates do not cover the older protocol 28 target. |
| C8 | Six Lean theorems: `u32` round-trip and canonical words, checked addition and subtraction, signed integer limb reconstruction and 56-bit immediate retagging. `#print axioms` exposes dependencies including native `bv_decide` evaluation. |
| C9 | The independent [byte-template screen](../src/test_runner/verification/translation.rs) recognizes two exact arithmetic sources (`ADD` and `SUB`). Separately, [Lean translation certificates](translation.md) check supported protocol-30 entry models against emitted bytes. Use `soro build FILE --prove-translation` to require a certificate; ordinary verification can succeed outside coverage. |

### Replays and findings

Program arguments and results use the `u32` ABI. Each module has 72 `u32` expressions and four each for `i32`, `u64`, `i64`, `u128`, `i128`, `u256` and `i256`, with checked conversions. The generator rejects repeated expression text before adding loops or seed-specific branches. This does not guarantee distinct mathematical functions. The 256-bit cases use at most two operations on `u32`-sized operands, so a signed or unsigned 128-bit Rust reference suffices. These cases do not test 256-bit overflow.

The generated inputs are deterministic. Arithmetic case `n` uses batch `n / 10000`, offset `n % 10000`. For program seed `n`, inspect `target/generated/batch<n / 100>/{pair.soro,lib.rs}`, function `p<n % 100>`. Stateful tests print the sequence and step on trace differences. Run a single suite with `cargo test --locked --release --test correctness token_model -- --ignored`. Reduce a failing sequence to the prefix ending at that step before removing unrelated calls.

Token seed 5, step 1 exposed a mismatch: a transfer without a muxed ID emitted `to_muxed_id: Void` instead of omitting the field. Both token examples now construct a separate one-field payload, and the backend compares immediate `Option<u64>` values without calling the object-only comparator. The corpus includes ordinary recipients and muxed IDs 0 and `u64::MAX`. [Measurements](../conformance/RESULTS.md) include the fix.

### Independent review checklist

1. Record the full commit hash, reviewer identity, independence from implementation, tool versions and commands. Reproduce the run in a fresh checkout.
2. Review normalization: the trace comparator substitutes the initial root WASM identity and its code/cache data, preserving TTL. It excludes deployment authorization and implementation diagnostics other than calls/returns. Inspect failures, rollback and whether any real divergence could be hidden. Resource use is measured separately.
3. Challenge the oracles, generated input diversity, mock authorization outside C4, and mutant assertions. Check the intentional multiswap difference on undecodable successful receipts. Nested ABI validation, arbitrary contract generation and every SDK feature are outside this corpus.
4. Review the mapping from WASM semantics to Lean against the [current coverage and assumptions](translation.md). Check which entries and instructions the certificate covers and which host or object operations it assumes. A certificate does not verify the frontend, the live host or arbitrary compiled programs.
5. Publish severity, reproduction and expected/observed behavior for each finding. Link fixes and independent retests on any replacement revision. Explicitly state whether critical findings remain. A green build or compiler-author self-review cannot close C10.
