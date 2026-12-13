# Correctness evidence and review scope

The [gates](PLAN.md) apply to specific pairs of programs on protocol 30. They do not establish equivalence to arbitrary Rust SDK contracts. C10 requires an independent review and remains open until a reviewer records a decision on a frozen commit.

## Reproduce

Use Python 3.11+, Rust 1.95.0 with `wasm32v1-none`, Stellar CLI 30.0.1, wasm-tools 1.264.0 and Lean 4.36.0. The [CI workflow](../.github/workflows/ci.yml) pins the tools. From the repository root:

```sh
python3 conformance/build.py
python3 conformance/blend.py
python3 correctness/generate.py
cargo test --locked
python3 correctness/report.py
lean -DwarningAsError=true correctness/Primitives.lean
```

The report runs release-mode tests including the otherwise ignored large suites, then compiles the mutants. See `target/correctness.md` or the Actions job summary. Proof results appear separately in the `proofs` job. The Rust SDK (30.0.0), host (30.0.1) and XDR (30.0.0) are locked. The [original 16 scenarios](../conformance/README.md) still have their own narrower observation sets.

## What Lean checks

The [primitive proofs](Primitives.lean) cover specific integer representations and operations. Contract proofs have a different scope: they reason about the typed program before WASM lowering. For example, the [Tallies theorems](../examples/tallies.spec.lean) establish authorization failure under a stated policy and rollback on failure. Neither set of theorems establishes that every emitted module implements its model.

To reproduce the contract checks independently of the benchmark setup, use Rust, Python 3 and Lean 4.36.0:

```sh
python3 lean/check.py
cargo test --locked --test lean -- --ignored
```

The first command checks generated definitions, handwritten theorems and concrete `#guard` examples. The second executes [model tests and comparisons with Soroban](../tests/lean.rs). A passing comparison is evidence for the tested inputs. See [how to review a theorem's assumptions](../spec/verification.md#interpreting-soroban).

## Evidence

| Gate | Executed scope |
|---|---|
| C1 | `trace_examples`, `stateful`, `token_model`: typed XDR outcomes, ledger entries including durability and live-until, authorization trees, events with failed-call flags and host call/return diagnostics. Compare after each operation. Includes explicit contract error 1, trapped arithmetic, rejected token operations, TTL changes and nested swaps. |
| C2 | 1,000,000 typed ABI invocations per side across `u32` and `i128` add, subtract, multiply and divide. Compare Rust and Soro WASM outcomes, including error identity, and native checked arithmetic. Edges include zero divisors, MIN / −1 and signed immediate/object boundaries. |
| C3 | 100,000 four-step sequences of per-address increments with overflow and recovery. Another 1,000 sequences of 12 token operations cover mint, transfer, self-transfer and burn. Read both balances after every operation, check supply against an independent model and require unchanged ledger on failure. |
| C4 | Record both swap trees, sign the other implementation's requirements with a deterministic test key and enforce them through `set_auths` and an Ed25519-checking native account. Check success, replay, missing credentials, swapped principals, reordered scope, missing child, expired credential and bad signature. The two test accounts share a key. |
| C5 | 10,000 distinct branch/arithmetic entry programs, packed 100 per module per language. Four input pairs per program. The generator uses neither Soro parser nor IR. The primitive and program suites compare typed outcomes, not side effects. |
| C6 | 9/9 curated mutants detected: overflow, sign extension, comparison boundary, missing auth, reversed scope, reversed topics, TTL target, durability and receipt classification. The runner requires the baseline to pass and checks for the targeted test failure in an isolated copy. |
| C7 | Push and PR workflow for the only supported protocol, 30. No claims for other protocol versions. |
| C8 | Six Lean theorems: `u32` round-trip and canonical words, checked addition and subtraction, signed integer limb reconstruction and 56-bit immediate retagging. `#print axioms` exposes dependencies including native `bv_decide` evaluation. |
| C9 | Independent byte-template checker for exactly `ADD` and `SUB` in [translation.rs](../tests/translation.rs). Validates the module, argument checks, operand order, opcodes, overflow trap, result encoding, export and XDR spec. Rejects mismatched source and every single-bit mutation of either artifact. |

### Replays and findings

The generated inputs are deterministic. Arithmetic case `n` uses batch `n / 1000`, offset `n % 1000`. For program seed `n`, inspect `target/generated/batch<n / 100>/{pair.soro,lib.rs}`, function `p<n % 100>`. Stateful tests print the sequence and step on trace differences. Run a single suite with `cargo test --locked --release --test correctness token_model -- --ignored`. Reduce a failing sequence to the prefix ending at that step before removing unrelated calls.

Token seed 5, step 1 exposed a mismatch: a transfer without a muxed ID emitted `to_muxed_id: Void` instead of omitting the field. Both token examples now construct a separate one-field payload, and the backend compares immediate `Option<u64>` values without calling the object-only comparator. The corpus includes ordinary recipients and muxed IDs 0 and `u64::MAX`. [Measurements](../conformance/RESULTS.md) include the fix.

### Independent review checklist

1. Record the full commit hash, reviewer identity, independence from implementation, tool versions and commands. Reproduce the run in a fresh checkout.
2. Review normalization: the trace comparator substitutes the initial root WASM identity and its code/cache data, preserving TTL. It excludes deployment authorization and implementation diagnostics other than calls/returns. Inspect failures, rollback and whether any real divergence could be hidden. Resource use is measured separately.
3. Challenge the oracles, generated input diversity, mock authorization outside C4, and mutant assertions. Check the intentional multiswap difference on undecodable successful receipts. Nested ABI validation, arbitrary contract generation and every SDK feature are outside this corpus.
4. Review the hand mapping from WASM semantics to Lean. The checker and its instruction interpretation are trusted. The theorems do not verify the frontend, host, object table, multiplication, division, full `i128` lowering or arbitrary compiled programs.
5. Publish severity, reproduction and expected/observed behavior for each finding. Link fixes and independent retests on any replacement revision. Explicitly state whether critical findings remain. A green build or compiler-author self-review cannot close C10.
