---
title: Formal verification with Lean
sidebar:
  label: Your first proof
description: Generate a Soro model, check an authorization theorem in Lean 4 and understand exactly what it proves.
---

Can a user outside the allow-list increment a tally? A test can try one address and one amount. A Lean theorem can cover every address, every initial tally and every valid amount under a stated authorization policy.

Soro generates an executable Lean model from the same checked, typed representation used to produce WebAssembly. State simple properties in a [native `spec` block](/language/syntax/#native-specifications) and use an adjacent Lean file for more detailed guarantees. The proof applies to the model under its assumptions. [Translation certificates](/testing/#compare-implementations-and-deployment) separately check supported builds against that model. Neither verifies the live Soroban host. See [verification status](/verification/status/) for the checked specifications and tests.

## 1. Choose the property

```soro example=tallies/tallies.soro
```

There is no specification to write for this example. Soro infers that **successful** increments in standalone mode record authorization for `user`, return the mathematical sum of the old tally and `value`, store that result and preserve every other tally.

`auth user` comes before the read and addition. With a valid `u32` argument, an unauthorized root call should fail **with an authorization error**, even if the addition would overflow. A claim that the call merely fails could pass for the wrong reason.

The companion test checks specific calls and inspects the recorded authorization tree:

```soro example=tallies/tallies.test.soro
```

Recording an authorization request does not show that a missing authorization causes rollback. That is the property we will prove.

## 2. Prove the inferred guarantees

From the repository root, use stable Rust, Python 3 and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) on `PATH`:

```sh
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
lean --version
soro verify examples/tallies/tallies.soro
soro verify examples/tallies/tallies.soro --infer
```

The second command prints the generated `spec Tallies` block exactly as it appears in `tallies.spec.lock`. Look for `ensures authorized(user) for invocation`, `ensures unchanged_except(totals, user)` and `on_failure rollback`. The invariant at the top means every tally starts nonnegative and both methods preserve nonnegativity. The final checksum tracks the precise proof statements behind the Soro notation.

`standard Core_v1` puts rollback at contract scope. Each method still has its own proof. The `.spec.lock` records proved guarantees and identifies gaps in coverage. Static observations live in `soro audit`. If you also want to track possible effects, `soro audit FILE --lock` saves a separate `.audit.lock`.

Run `soro audit examples/tallies/tallies.soro` to see security questions alongside the static observations. A public counter can intentionally allow anyone to write; an upgrade with no established authority deserves closer inspection. `?` means the analysis lost track of a value. The audit never assigns a safety verdict.

## 3. Lock behavior you want to keep

Inference describes the implementation, including mistakes. Copy the contract and save its checked claims:

```sh
mkdir -p target/proof
cp examples/tallies/tallies.soro target/proof/main.soro
soro verify target/proof/main.soro --lock
```

Change `total(user) + value` to `total(user) + value + 1` in the copy. Run `soro verify target/proof/main.soro`. Lean can prove the new sum, but verification fails because it differs from `main.spec.lock`. The [report](/testing/#read-the-report-and-retain-failures) shows `proof: checked` and `spec_lock: changed`. A failed proof would leave the lock `not checked`. Review the diff before using `--lock` to accept a change. The comparison covers the generated statements, so a parameter rename can also trigger a diff. It cannot detect behavior outside those statements.

## 4. Read the assumptions

The `rejects Unauthorized` clause requires valid arguments, a root call with the simple allow-list policy, a user absent from that list and no separate credentials. Otherwise a user absent from the list could still be authorized, or argument decoding could fail first.

The rollback theorem uses `step`, which pairs the result with the committed state. It proves rollback for **any** failure. It does not say which calls fail. A method marked partial lacks an automatic success summary, even if its rollback proof passed.

## Try your own contract

1. Keep `NAME.spec.lean` beside `NAME.soro` and `NAME.test.soro`. Run `python3 lean/check.py` from the repository root to regenerate the example models and discover all companion proofs under `examples/`. For example, [the token proof](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) imports `examples.openzeppelin.fungible_pausable.fungible_pausable`.
2. Start with a concrete successful call. For example, create `examples/tallies/tallies.spec.lean` with the following contents and rerun `soro verify examples/tallies/tallies.soro`:

   ```lean4
   import examples.tallies.tallies
   open Soro Soro_Tallies
   #guard (step (entry_increment "alice" 3) {allowed := ["alice"]}).1 == .ok 3
   ```

3. State the general result with a `theorem`. Use `SoroM.run_bind` to reason through successive operations and `failed_step_preserves` for rollback. A success implication alone can be true when no call ever succeeds.
4. Read the [host assumptions](/verification/host/) before reasoning about tokens, signatures or other contracts. For execution order and storage details, see the [model semantics](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md).

## A larger example: pausable tokens

The [token proof](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) checks the generated model of `PausableToken` with its expanded `OzFungible` ledger. The parent contract sets the pause and mint policies, so the results depend on that composition. Read the [properties and assumptions](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md#openzeppelin-fungible-token) alongside the implementation.

From the repository root, run `soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro` for host examples. With Lean 4.36.0 installed, `python3 lean/check.py` regenerates the models and checks the proof. A passing host example demonstrates one execution; the proof covers all inputs satisfying its hypotheses.
