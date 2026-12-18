---
title: Host assumptions and verification scope
sidebar:
  label: Host assumptions
description: Understand what Certora Prover 8.22.0 models directly on Soroban WASM and which claims remain host-checked or unmodeled.
---

Soro checks the compiled contract instructions in a verification bundle with Certora Prover 8.22.0 (Sunbeam Soroban backend, `-smt_useBV`). Inspect the generated assumptions and any skipped claims for a contract with:

```sh
soro emit-certora examples/swap/swap.soro --out target/swap.certora.wasm
```

## Preservation of compiled WASM

`soro emit-certora` relocates function indices to accommodate verification imports and checks the decoded sections and original instructions after relocation. The verification artifact has different bytes from the release. This structural check does not establish equivalence between the symbolic host and a live ledger.

## What Certora 8.22.0 proves

- **Module `policy` guards:** assumes the guard predicate fails, invokes the guarded function and asserts `0` (proving the call traps or returns an error). When the policy names an error, such as `else EnforcedPause`, Certora proves only that the call does not return. It models `fail_with_error` as an untyped trap, so which error is returned is a separate claim, reported as `unmodeled` and never counted as proven. Locks mark these lines `// non-return proven; error identity unmodeled`. Error identity rests on static policy lowering and host tests.
- **Method postconditions:** explicit `spec` clauses, standard profile postconditions and inferred storage/arithmetic/authorization guarantees.
- **Invariants:** checks initialization and preservation. Bounded steps without a proof that the next state stays inside the assumed domain count only as partial evidence.
- **Non-vacuity:** every generated method postcondition is paired with a reachability witness (`assert(0)` after the call returns) that must report `FAIL`, ensuring the method can succeed under the rule assumptions. Named rules use native `satisfy` witnesses, which must succeed.

## Domain bounds and unmodeled host functions

For object arguments such as `Address` and `Bytes32`, the rule constrains the
Soroban value tag. A matching tag alone does not establish that an object
handle exists on a particular host or that a byte string has length 32.
A witness demonstrates feasibility in the model. To demonstrate that a
specific invocation succeeds on Soroban, run it in a host test.

Inspect `soro emit-certora` output or, after successful bundle generation, `assumptions` and `certora.skipped` in `report.json`. Quick mode generates no bundle.

For explicit invariants over bounded slots, initialization and transitions must keep the values in range. A bounded step without that closure argument cannot establish induction over arbitrary traces. Host specification arithmetic uses unbounded integers; contract arithmetic retains its declared widths. A principal permission check does not establish a negative, nested or multi-call authorization condition. Test the actual authorization tree separately.

| Area | Status in Certora Prover 8.22.0 |
| --- | --- |
| `i128` ordering and arithmetic | Rule parameters and pre-state `i128` storage reads are bounded to `[-2^48, 2^48]` (`I128Small`, tag 11) because Certora 8.22.0 `obj_cmp` models equality only, not ordering, on `I128Object`. |
| `vec_first_index_of` | Verification stops because the default search model prunes vectors longer than one element. |
| `i64` and `u64` | Inputs can be immediates or objects. Signed and unsigned operands compare by mathematical value, including the high bit. |
| Specification integers | Literals and every intermediate of negation, addition, subtraction and multiplication must have magnitude at most `2^128 - 1`. This covers `u64` squares and both halves of `i128` results. A larger intermediate blocks proof even if the final value fits. Use host tests for larger expressions and `u128`, `u256` or `i256` ABI operands. |
| `require_auth` | Modeled via `CERTORA_SOROBAN_is_auth`; single-principal authorization checks are proven. Invocation scope, ordering and `auth_count()` are not tracked. |
| `require_auth_for_args` | Not modeled in Certora 8.22.0 (`AddressModuleImpl.kt`); scoped authorization claims are marked `unmodeled` and checked by the local host runner. |
| `contract_event` | Not modeled in Certora 8.22.0 (`ContextModuleImpl.kt`); only selected counts and token payloads have host observers. Check the actual observation counts. |
| `call` / `try_call` | Not modeled in Certora 8.22.0 (`CallModuleImpl.kt`); cross-contract settlement requires dedicated host tests; `external_calls() == 0` has no general host observer. |
| `update_current_contract_wasm` | Not modeled in Certora 8.22.0 (`LedgerModuleImpl.kt`); `upgraded_to(hash)` is host-tested while `authorized(old(owner))` is proven by Certora and auth-before-upgrade ordering is checked by `soro audit`. |
| `map_put` storage keys | `map_put` omits object digests in Certora 8.22.0 (`MapType.kt`); struct-keyed allowance storage claims are marked `unmodeled` and checked by the host runner. |
| `on_failure rollback` | Traps abort Certora TAC execution; contract data, TTL and target code rollback are checked on observed failed calls by Soro's local Soroban host runner. |

See [verification status](/verification/status/) and [verification specification](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md) for details.
