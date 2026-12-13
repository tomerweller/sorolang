---
title: Formal verification with Lean
sidebar:
  label: Your first proof
description: Generate a Soro model, check an authorization theorem in Lean 4 and understand exactly what it proves.
---

Can a user outside the allow-list increment a tally? A test can try one address and one amount. A Lean theorem can cover every address, every initial tally and every valid amount under a stated authorization policy.

Soro generates an executable Lean model from the same checked, typed representation used to produce WebAssembly. You write the property and proof in a separate Lean file. The proof applies to the model under its assumptions. It does not certify the emitted WebAssembly, the compiler or the live Soroban host.

## 1. Choose the property

```soro example=tallies.soro
```

`auth user` comes before the read and addition. With a valid `u32` argument, an unauthorized root call should fail **with an authorization error**, even if the addition would overflow. A claim that the call merely fails could pass for the wrong reason.

## 2. Generate the model

From the repository root, use stable Rust and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) on `PATH`. Keep generated files under `target/`:

```sh
cargo build --locked
export PATH="$PWD/target/debug:$PATH"
lean --version
soro lean-assumptions examples/tallies.soro
mkdir -p target/proof
soro lean-host > target/proof/SoroHost.lean
soro emit-lean examples/tallies.soro --shared > target/proof/Tallies.lean
```

`SoroHost` provides shared values and host operations. `Tallies` defines the generated `Soro_Tallies` namespace. The file name determines what to `import`; the contract name determines what to `open`.

## 3. Check the companion proof

The repository already contains `lean/TalliesSpec.lean`. Compile the two imports and check that file:

```sh
(
  cd target/proof
  export LEAN_PATH="$PWD"
  lean -DwarningAsError=true -o SoroHost.olean SoroHost.lean
  lean -DwarningAsError=true -o Tallies.olean Tallies.lean
  lean -DwarningAsError=true ../../lean/TalliesSpec.lean
)
```

Expect the names `increment_requires_auth` and `failed_increment_rolls_back` followed by their axiom dependencies. Checking `Tallies.lean` alone only checks that the model is well-formed.

```lean4 example=TalliesSpec.lean
```

## 4. Read the assumptions

The first theorem uses the public wrapper `entry_increment`, so argument checks run before contract code. `valid` rules out a decoding failure. `policy`, `denied`, `root` and `noGrants` exclude a custom policy, allow-list membership, an authorizing caller and a separate credential. Without those hypotheses, a user absent from the list could still be authorized.

The second theorem uses `step`, which pairs the result with the committed state. It proves rollback for **any** failure by unfolding that definition. It does not say which calls fail. `#print axioms` reports Lean dependencies; it does not list hypotheses about the ledger or the environment.

## Try your own contract

1. Change the source path and generated module name. Keep your handwritten `Spec.lean` in version control. Regenerate both imports whenever the contract or compiler changes.
2. Start with a concrete successful call. For example, add this check below the `open` line of the Tallies proof and rerun the last command from `target/proof`:

   ```lean4
   #guard (step (entry_increment "alice" 3) {allowed := ["alice"]}).1 == .ok 3
   ```

3. State the general result with a `theorem`. Use `SoroM.run_bind` to reason through successive operations and `failed_step_preserves` for rollback. A success implication alone can be true when no call ever succeeds.
4. Read the [host assumptions](/verification/host/) before reasoning about tokens, signatures or other contracts. For execution order and storage details, see the [model semantics](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md).

## A larger example: pausable tokens

The [token proof](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_pausable.spec.lean) checks the generated model of `PausableToken` with its expanded `OzFungible` ledger. The parent contract sets the pause and mint policies, so the results depend on that composition. Read the [properties and assumptions](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md#openzeppelin-fungible-token) alongside the implementation.

From the repository root, run `soro test examples/openzeppelin/fungible_pausable.soro` for host examples. With Lean 4.36.0 installed, `python3 lean/check.py` regenerates the models and checks the proof. A passing host example demonstrates one execution; the proof covers all inputs satisfying its hypotheses.
