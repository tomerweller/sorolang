---
title: Host assumptions and verification scope
sidebar:
  label: Host assumptions
description: Understand what Certora Prover 8.22.0 models directly on Soroban WASM and which claims remain host-checked or unmodeled.
---

Soro checks the compiled contract instructions in a verification bundle with Certora Prover 8.22.0-soro.1 (Sunbeam Soroban backend, `-smt_useBV`). Inspect the generated assumptions and any skipped claims for a contract with:

```sh
soro emit-certora examples/swap/swap.soro --out target/swap.certora.wasm
```

## Preservation of compiled WASM

`soro emit-certora` relocates function indices to accommodate verification imports and checks the decoded sections and original instructions after relocation. The verification artifact has different bytes from the release. This structural check does not establish equivalence between the symbolic host and a live ledger.

## What Certora 8.22.0 proves

- **Module `policy` guards:** assumes the guard predicate fails, invokes the guarded function and asserts `0` (proving the call traps or returns an error). When the policy names an error, such as `else EnforcedPause`, Certora proves only that the call does not return. It models `fail_with_error` as an untyped trap. The lock records the named error under runtime requirements. Check the error identity on the host.
- **Method postconditions:** explicit `spec` clauses, Fungible profile postconditions and inferred storage, arithmetic and authorization guarantees.
- **Invariants:** checks initialization and preservation. Bounded steps without a proof that the next state stays inside the assumed domain count only as partial evidence.
- **Non-vacuity:** every generated method postcondition is paired with a reachability witness (`assert(0)` after the call returns) that must report `FAIL`, ensuring the method can succeed under the rule assumptions. Named rules use native `satisfy` witnesses, which must succeed.

## Domain bounds and unmodeled host functions

Certora restricts symbolic `i128` inputs and pre-state reads to `[-2^48, 2^48]`.
Soro applies this assumption to the **whole bundle** when it finds `i128` in
a function or interface signature, storage key or value type, record or variant
payload, rule parameter or fresh symbolic binding. An unused record with an
`i128` field can therefore make a proof about a `u32` method `partial`.

Pass `--bounded-i128` consistently when running proofs and writing locks if
you accept this domain. The flag changes how Soro reports otherwise checked
safety claims. Skipped claims and incomplete invariants retain their coverage gaps.

Host observations use recording authorization. They prove which principals and argument shapes a contract requests; they do not prove signature, nonce, or credential rejection. Exercise those paths with explicit signed or negative host scenarios.

For object arguments such as `Address` and `Bytes32`, the rule constrains the
Soroban value tag. Named rules apply the same tag checks to values forwarded
from storage. `MuxedAddress` accepts both plain and multiplexed addresses.
A matching tag alone does not establish that an object
handle exists on a particular host or that a byte string has length 32.
A witness demonstrates feasibility in the model. To demonstrate that a
specific invocation succeeds on Soroban, run it in a host test.

Inspect `soro emit-certora` output or, after successful bundle generation, `assumptions` and `certora.skipped` in `report.json`. Quick mode generates no bundle.

The host checks unquantified invariants after successful calls. An inferred
invariant tests preservation: if the initial state already violates it or a
stored value has the wrong type, the call contributes no observation for that
invariant. This can happen after `setup` or an upgrade.
Explicit and standard invariants still apply to the resulting state.
Inferred invariants that the prover cannot model, such as a counter stored under a
string key, appear under runtime requirements. A finite set of host calls
cannot establish a `forall` invariant over all addresses, so those rows have
zero host observations. An unsupported explicit invariant blocks proof.

For explicit invariants over bounded slots, initialization and every successful transition must keep the values in range. This includes storage read only in an unselected `if` branch: a later call can select that branch. Host specification arithmetic uses unbounded integers; contract arithmetic retains its declared widths. A principal permission check cannot establish a negative, nested or multi-call authorization condition. Test the actual authorization tree separately.

`i64` and `u64` inputs can be immediates or objects. Specifications compare their mathematical values, including the high bit. Contract code can call `obj_cmp` for these objects. Certora 8.22.0 can return a different comparison result from the host, even for equality. Soro checks inferred claims that repeat those comparisons on the host. An explicit claim that depends on such a branch can fail proof even when a host test passes.

Specification literals and every evaluated intermediate of negation, addition, subtraction and multiplication must have magnitude at most `2^128 - 1`. This covers `u64` squares and both halves of `i128` results. A larger intermediate blocks proof even if the final value fits. Both the host and prover evaluate `&&` and `||` from left to right, skipping the right operand when the left determines the answer. Invariant storage bounds still apply to both sides. Use host tests for larger expressions and `u128`, `u256` or `i256` ABI operands.

Run `soro --help model` for the first two columns. Import presence alone does not establish modeled behavior.

| Area | Model limit | What to check |
| --- | --- | --- |
| `obj_cmp` | i64 and u64 object comparisons can disagree with decoded values; I128Object equality only; i128 inputs and snapshots in [-2^48, 2^48] | Exercise object comparisons and larger pre-state storage values on the host. The proof bound uses `I128Small` (tag 11). |
| `vec_first_index_of` | verification incomplete: Sunbeam bounds vec_first_index_of to one element; cannot verify contains/index_of without a length proof | The compiler rejects the import even if another branch supplies a witness. |
| `require_auth` | is_auth proves the principal only, not invocation arguments or ordering | Check the full request tree on the host. |
| `auth_count()` | auth_count() is not exposed by Certora 8.22.0 | Assert the ordered `auths` list explicitly. |
| `require_auth_for_args` | require_auth_for_args is not modeled in Certora 8.22.0 | Compare scoped arguments with recorded host requests. |
| `fail_with_error` | untyped trap; non-return does not establish the named error | Assert the expected error in a negative example. |
| `contract_event` | contract_event is a no-op in Certora 8.22.0 | Only selected counts and token payloads have host observers. Inspect observation counts. |
| `call` / `try_call` | cross-contract call tracking is not modeled in Certora 8.22.0 | Test settlement with both contracts. `external_calls() == 0` has no general host observer. |
| `update_current_contract_wasm` | update_current_contract_wasm is not modeled in Certora 8.22.0 | Check `upgraded_to(hash)` on the host, `authorized(old(owner))` in the prover and auth-before-upgrade ordering in `soro audit`. |
| `map_put` | temporary storage expiry and map_put digests are not modeled in Certora 8.22.0 | Inspect struct-keyed allowance storage and expiry on the host. |
| `get_address_from_muxed_address` / `get_id_from_muxed_address` | no tag 78 projection model | Include a muxed recipient in a host test. |
| `on_failure rollback` | host-only; traps abort symbolic execution | On observed failures the runner compares contract data, TTL and target code. |

See [verification status](/verification/status/) and [verification specification](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md) for details.
