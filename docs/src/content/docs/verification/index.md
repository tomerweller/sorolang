---
title: Formal verification with Certora
sidebar:
  label: Your first proof
description: Verify compiled Soro WebAssembly contracts with Certora Prover and lock reviewed guarantees.
---

When `increment` succeeds, does it require permission for `user` and update only that address’s tally? The [Tallies baseline](https://github.com/tomerweller/sorolang/blob/main/examples/tallies/tallies.spec.lock) records both properties under the host model. Two related requirements need host tests: authorization for the exact invocation and rejection when the root allowlist denies the user and no credentials are supplied.

Soro extracts guarantees from explicit [`spec` blocks](/language/syntax/#native-specifications), module `policy` guards, the Fungible profile and straight-line inference. It builds a verification copy of the release WASM with extra imports, rules and witnesses, checks the original instructions after function-index relocation, then runs Certora Prover 8.22.0-soro.1 (`-smt_useBV`). See [verification status](/verification/status/) for checked contracts and [host assumptions](/verification/host/) for model scope.

## 1. Choose the property

```soro example=tallies/tallies.soro
```

There is no specification to write for this example. Soro infers that **successful** increments record authorization for `user`, return the sum of the old tally and `value`, store that result and preserve every other tally.

The companion test checks specific calls and inspects the recorded authorization tree. Mock authorization records requests without checking signatures:

```soro example=tallies/tallies.test.soro
```

## 2. Prove the inferred guarantees

Soro pins a [fork of Certora Prover](https://github.com/tomerweller/CertoraProver/tree/7c549f318ecf78325329bd39c2014f6413847a74)
and checks the JAR's SHA-256 before starting Java. The fork gives Z3 more
time to solve eligible queries before splitting them.

From the repository root, install Java 21, `z3`, `cvc5`, `rustfilt` and the [Certora Prover 8.22.0-soro.1 JAR](https://github.com/tomerweller/CertoraProver/releases/tag/8.22.0-soro.1), then point `SORO_CERTORA_JAR` at it:

```sh
cargo build --release --locked
gh release download 8.22.0-soro.1 -R tomerweller/CertoraProver -p certora-prover-8.22.0-soro.1.jar -D target
export PATH="$PWD/target/release:$PATH"
export SORO_CERTORA_JAR="$PWD/target/certora-prover-8.22.0-soro.1.jar"
soro verify examples/tallies/tallies.soro
soro verify examples/tallies/tallies.soro --infer
```

If the bundle uses Certora's [bounded `i128` domain](/verification/host/#domain-bounds-and-unmodeled-host-functions), all otherwise checked safety claims remain `partial` until you accept the `[-2^48, 2^48]` bound with `--bounded-i128`. Even an unused record or a fresh symbolic binding can trigger this classification.

The second command prints the proof baseline. `guarantees Tallies` contains `ensures authorized(user)` and `ensures unchanged_except(totals, user)`. The separate `requirements` block includes `ensures authorized(user) for invocation` and `on_failure rollback`. Permission for a principal does not establish the arguments of an authorization request. Replacing a lock checks no runtime behavior.

The `obligations` checksum covers both blocks, the storage schema and the checked policy predicates, including helpers and callbacks. If only the checksum changes, review field layouts, casts and error codes too. For example, a predicate can still read `flags.a` after a record edit changes which value occupies that field.

`standard Core_v1` records rollback at contract scope (verified by the host runner on every failed call; traps abort Certora TAC execution). The `.spec.lock` records reviewed guarantees and highlights coverage gaps. Static observations live in `soro audit`, and `soro audit FILE --lock` saves a separate `.audit.lock`.

The audit baseline includes each storage field's class, index types, value type and encoded key. Changing a key can redirect reads and writes even when the field name stays the same. Review these fields before regenerating a baseline that predates the key and index information.

Run `soro audit examples/tallies/tallies.soro` to see security questions alongside static observations. The audit never assigns a safety verdict.

## 3. Lock behavior you want to keep

Inference describes the implementation, including mistakes. Copy the contract and save its checked claims:

```sh
mkdir -p target/proof
cp examples/tallies/tallies.soro target/proof/main.soro
soro verify target/proof/main.soro --lock
```

Change `total(user) + value` to `total(user) + value + 1` in the copy. Run `soro verify target/proof/main.soro`. Certora proves the new sum, but verification fails because it differs from `main.spec.lock`. The [report](/testing/#read-the-report-and-retain-failures) shows `proof: checked` and `spec_lock: changed`. A failed proof leaves the lock `not checked`. Review the diff before using `--lock` to accept a change.

## 4. Inspect rules and assumptions

Use `soro emit-certora` to emit the verification WASM bundle and inspect the assumptions and any unmodeled claims without running the prover:

```sh
soro emit-certora examples/tallies/tallies.soro --out target/tallies.certora.wasm
```

Every compiled method rule is paired with a reachability witness (`assert(0)` after a successful call) that must fail so vacuous rules cannot pass silently.

## Write explicit specifications

Use a specification to require a particular ownership, pause or upgrade policy. For example, a method called `pause` can succeed twice. Add `ensures !old(paused())` to require a transition from the unpaused state on every successful call.

Add a `spec { ... }` block directly inside any `.soro` contract to state invariants and method postconditions:

```soro
contract Vault {
    instance total: u32 key 'Total'
    pub fn add(n: u32) -> u32 {
        let next = (read total ?? 0) + n
        write total = next
        return next
    }
    spec {
        invariant read total ?? 0 >= 0
        add(n) {
            ensures result == old(read total ?? 0) + n
        }
        rule twice(x: u32) {
            assume x > 0
            let first = call add(x)
            call add(x)
            assert result == first + x && first == old(read total ?? 0) + x
        }
        rule possible(x: u32) {
            call add(x)
            satisfy result == 42
        }
    }
}
```

The host and Certora both check method postconditions and invariants. Specifications are erased from production WebAssembly.

## Check a sequence of calls

The named rules above run only with Certora. `soro test` and `--quick` do not run symbolic rules.

Rule bindings infer their type from the expression or called method. Use `let next = x + 1` when the type is clear and `let next: u64 = x + 1` when a computed integer needs a specific representation. A type on a call binding must match the declared return type.

The report reserves `result` for the return value. It prints a parameter with that name as `args.result` and a storage field as `storage.result`. Bind the parameter by position in source, for example `identity(x) { ensures result == x }`.

`assert` checks every successful sequence. `satisfy` asks for one example. `assume` applies only within its rule, and contradictory assumptions fail the reachability check. Use `rejects` instead of a final assertion to require that the last call cannot return. These are calls in one symbolic module, with shared storage, under the [host assumptions](/verification/host/).

To choose the next call from an earlier result, end the rule with `if … { … } else { … }`. Each path needs a goal and a separate reachability witness. Introduce a fresh input with `let x = symbolic<u32>()`. A later `assume` can compare `x` with an earlier return. See the [conditional rule example and WASM helpers](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md#conditional-paths-and-fresh-inputs).

## A larger example: pausable tokens

`PausableToken` composes `OzFungible` with pause and mint policies. Exporting the `SEP41` group with a constructor, a compatible transfer method and an observable `total_supply()` getter activates the Fungible profile. The contract states its pause and unpause transitions explicitly. To reproduce its checked-in lock, use the same `i128` bounds as CI:

```sh
soro verify examples/openzeppelin/fungible_pausable/fungible_pausable.soro --bounded-i128
```

This checks non-return for all nine pause policies, supported method specifications, and reachability on the compiled WASM. The identity of `EnforcedPause` remains unmodeled. `total_supply() >= 0` is partial: minting can move supply outside the range assumed for the next proof step. Read the [host assumptions](/verification/host/) and [verification specification](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md) alongside the implementation.
