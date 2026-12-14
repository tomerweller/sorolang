# Contract verification in Lean

Soro generates a model from checked contract IR. Proofs apply to that model
under the stated host assumptions. They do not verify the compiler, emitted
WASM or Soroban itself. See [WASM and host comparisons](../correctness/README.md)
for separate evidence about execution.

## Evidence

| Check | What it establishes |
| --- | --- |
| [Model and proof runner](../lean/check.py) | Every example generates a model that Lean accepts with the shared host. Companion proofs import freshly generated models. Elaboration alone proves no contract property. |
| [Tallies](../examples/tallies/tallies.spec.lock) | Inferred: authorization, exact increments, isolation, nonnegativity, denial under the allow-list policy and rollback. |
| [Pausable token](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lean) | [Entry-point postconditions](verification.md#openzeppelin-fungible-token), authorization and event checks, and preservation of the sum-of-balances invariant. |
| [NetworkSpec](../lean/NetworkSpec.lean) | Concrete examples of linked calls, descendant authorization, nonce replay, rollback and allowance expiry. |
| [Rust integration tests](../tests/lean.rs) | Selected traces compared with Soroban, plus model tests for decoding, child outcomes, signatures and ledger semantics. |

## Review a result

1. [Regenerate models and run both checks](../lean/README.md#run-the-checks)
   on the revision under review.
2. Run `soro lean-assumptions examples/tallies/tallies.soro`, substituting the contract
   path. Review the [host interpretation](verification.md#interpreting-soroban)
   for external calls and cryptography. A listed hook may be unreachable on
   a particular path. A missing interpretation yields `.unmodeled`, which
   must not be counted as a contract rejection.
3. Read the theorem hypotheses. A `#guard` checks one computation; a theorem
   covers every input satisfying its hypotheses.
