---
title: Formal verification with Lean
sidebar:
  label: Your first proof
description: Generate a Soro model, check an authorization theorem in Lean 4 and understand exactly what it proves.
---

Can a user outside the allow-list increment a tally? A test can try one address and one amount. A Lean theorem can cover every address, every initial tally and every valid amount under a stated authorization policy.

Soro generates an executable Lean model from the same checked, typed representation used to produce WebAssembly. State simple properties in `spec` and use an adjacent Lean file for more detailed guarantees. The proof applies to the model under its assumptions. It does not certify the emitted WebAssembly, the compiler or the live Soroban host. See [verification status](/verification/status/) for the checked specifications and tests.

## 1. Choose the property

```soro example=tallies/tallies.soro
```

The three `ensures` clauses apply to **successful** calls in standalone mode. They require a new authorization record for `user`, the mathematical sum of the old tally and `value`, and a stored tally matching the result. Run `cargo run --locked -- verify examples/tallies/tallies.soro` with Python 3 and Lean 4.36.0 on `PATH`. Lean proves these clauses automatically. An implementation that always fails would also satisfy them. The companion proof below checks a particular failure separately.

`auth user` comes before the read and addition. With a valid `u32` argument, an unauthorized root call should fail **with an authorization error**, even if the addition would overflow. A claim that the call merely fails could pass for the wrong reason.

The companion test checks specific calls and inspects the recorded authorization tree:

```soro example=tallies/tallies.test.soro
```

Recording an authorization request does not show that a missing authorization causes rollback. That is the property we will prove.

## 2. Generate the model

From the repository root, use stable Rust and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) on `PATH`. Keep generated files under `target/`:

```sh
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
lean --version
soro lean-assumptions examples/tallies/tallies.soro
mkdir -p target/proof/examples/tallies
soro lean-host > target/proof/SoroHost.lean
soro emit-lean examples/tallies/tallies.soro --shared > target/proof/examples/tallies/tallies.lean
```

`SoroHost` provides shared values and host operations. The generated file mirrors the source path: `import examples.tallies.tallies`. The contract declaration determines the namespace: `open Soro_Tallies`.

## 3. Check the companion proof

The repository contains `examples/tallies/tallies.spec.lean` beside `examples/tallies/tallies.soro`. Compile the two imports and check the proof:

```sh
(
  cd target/proof
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -o SoroHost.olean SoroHost.lean
  lean -DwarningAsError=true -o examples/tallies/tallies.olean examples/tallies/tallies.lean
  lean -DwarningAsError=true ../../examples/tallies/tallies.spec.lean
)
```

Expect the names `increment_requires_auth` and `failed_increment_rolls_back` followed by their axiom dependencies. Checking the generated `examples/tallies/tallies.lean` alone only checks that the model is well-formed.

```lean4 example=tallies/tallies.spec.lean
```

## 4. Read the assumptions

The first theorem uses the public wrapper `entry_increment`, so argument checks run before contract code. `valid` rules out a decoding failure. `policy`, `denied`, `root` and `noGrants` exclude a custom policy, allow-list membership, an authorizing caller and a separate credential. Without those hypotheses, a user absent from the list could still be authorized.

The second theorem uses `step`, which pairs the result with the committed state. It proves rollback for **any** failure by unfolding that definition. It does not say which calls fail. `#print axioms` reports Lean dependencies; it does not list hypotheses about the ledger or the environment.

## Try your own contract

1. Keep `NAME.spec.lean` beside `NAME.soro` and `NAME.test.soro`. Run `python3 lean/check.py` from the repository root to regenerate the example models and discover all companion proofs under `examples/`. For example, [the token proof](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) imports `examples.openzeppelin.fungible_pausable.fungible_pausable`.
2. Start with a concrete successful call. For example, add this check below the `open` line of the Tallies proof and rerun the last command from `target/proof`:

   ```lean4
   #guard (step (entry_increment "alice" 3) {allowed := ["alice"]}).1 == .ok 3
   ```

3. State the general result with a `theorem`. Use `SoroM.run_bind` to reason through successive operations and `failed_step_preserves` for rollback. A success implication alone can be true when no call ever succeeds.
4. Read the [host assumptions](/verification/host/) before reasoning about tokens, signatures or other contracts. For execution order and storage details, see the [model semantics](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md).

## A larger example: pausable tokens

The [token proof](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) checks the generated model of `PausableToken` with its expanded `OzFungible` ledger. The parent contract sets the pause and mint policies, so the results depend on that composition. Read the [properties and assumptions](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md#openzeppelin-fungible-token) alongside the implementation.

From the repository root, run `soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro` for host examples. With Lean 4.36.0 installed, `python3 lean/check.py` regenerates the models and checks the proof. A passing host example demonstrates one execution; the proof covers all inputs satisfying its hypotheses.
