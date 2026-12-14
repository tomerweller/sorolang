# Contract verification in Lean

Soro generates a model from checked contract IR. Proofs apply to that model
under the stated host assumptions. They do not verify the compiler, emitted
WASM or Soroban itself. See [WASM and host comparisons](../correctness/README.md)
for separate evidence about execution.

## Evidence

The [published results](https://tomerweller.com/sorolang/verification/status/)
count three handwritten companions (Swap, SingleOffer and PausableToken)
plus `lean/NetworkSpec.lean`. Separately, `python3 lean/check.py` runs
the full generated checker for examples with native specifications or
locks and compares the six checked-in baselines:
[Counter](../examples/counter/counter.spec.lock),
[MintLock](../examples/mint_lock/mint_lock.spec.lock),
[PausableToken](../examples/openzeppelin/fungible_pausable/fungible_pausable.spec.lock),
[Swap](../examples/swap/swap.spec.lock),
[Tallies](../examples/tallies/tallies.spec.lock) and
[Old](../examples/upgrade/old_contract.spec.lock).
It checks reachable module guards even outside that set. Elaborating the
other models does not discharge all generated standard obligations.

The [proofs job](../.github/workflows/ci.yml) runs even for lock-only
changes under `examples/` or `packages/`. Before the model-wide checks,
[unified verification](../tests/verify_ci.py) discovers locks in both trees
and runs `soro verify` on each contract. Tallies always runs with
`--deep --cases 12`; the other five use the default profile. Only Tallies
gets [contract mutations](https://tomerweller.com/sorolang/testing/#interpret-contract-mutations)
in this suite. The job also compares selected host and model traces.
Checking a baseline alone establishes neither host coverage nor a
[translation certificate](../correctness/translation.md).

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
