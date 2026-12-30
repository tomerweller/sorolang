---
title: Host assumptions and verification scope
sidebar:
  label: Host assumptions
description: Understand what the pinned Certora Prover models directly on Soroban WASM and which claims remain host-checked or unmodeled.
---

Soro checks the compiled contract instructions in a verification bundle with Certora Prover 8.22.0-soro.4 (Sunbeam Soroban backend, `-smt_useBV`). Inspect the generated assumptions and any skipped claims for a contract with:

```sh
soro emit-certora examples/swap/swap.soro --out target/swap.certora.wasm
```

## Preservation of compiled WASM

`soro emit-certora` relocates function indices to accommodate verification imports and checks the decoded sections and original instructions after relocation. The verification artifact has different bytes from the release. This structural check does not establish equivalence between the symbolic host and a live ledger.

Certora and the linked verifier handle `if`, `block` and `loop` with a single `i32` or `i64` result. Soro uses these instructions for conditional expressions and inlined returns. A branch out of a block keeps its result and discards intermediate operands. A branch back to a loop restarts it without a result. A `br_if` that falls through keeps the branch value on the stack. The linked verifier requires `i64` Soroban values at contract and host boundaries.

## What Certora 8.22.0 proves

- **Module `policy` guards:** the first guard checks its named contract error. A different code, a trap or a successful return fails that rule. Later guards check non-return because a preceding guard can reject first.
- **Method postconditions:** explicit `spec` clauses, Fungible profile postconditions and inferred storage, arithmetic and authorization guarantees.
- **Invariants:** checks initialization and preservation. Bounded steps without a proof that the next state stays inside the assumed domain count only as partial evidence.
- **Non-vacuity:** every generated method postcondition is paired with a reachability witness (`assert(0)` after the call returns) that must report `FAIL`, ensuring the method can succeed under the rule assumptions. Named rules use native `satisfy` witnesses, which must succeed.

## Domain bounds and unmodeled host functions

Soro checks full-width `i128` arguments and snapshots by default. For a
smaller search, `--bounded-i128` restricts symbolic inputs and pre-state
reads to `[-2^48, 2^48]`. Computed `i128` values in rule bindings must
also fit that range. Forwarded call results and values read from storage
after a call retain their tagged representation. The lock records the
domain even when only a rule uses `i128`.
A bounded invariant step needs a separate closure check to establish
that every next state remains in range.

For a storage read in a proof condition, a literal `i128` key or fallback
must fit a Soroban immediate: `-2^55` through `2^55 - 1`. With
`--bounded-i128`, these literals must fit `[-2^48, 2^48]` as well.
An unsupported inferred condition becomes a runtime requirement. An
unsupported explicit condition blocks proof.

`old` snapshots assume the declared type when an entry is present. For
`i64`, `u64`, `i128` and `Symbol` slots read by the contract or a proof condition, the rule can
bound the initial tag below the protocol's upper limit of 80 when the
key is available before the first call. The rule still checks the exact
type of the result and the stored value after the call. For computed
keys available only later, the symbolic host can produce impossible
initial tags and a spurious counterexample.

Host tests start with an empty authorization list. Tests can supply entries,
deny authorization or switch to recording with `mock auth`. Generated histories
use recording for setup and can enforce an empty list on subsequent calls.
Authorization observations check the signer, contract, method and requested
arguments. When the deployer also authorizes the constructor, the host records
that request as a child of the deployment. The tree cannot distinguish a full
invocation from a custom tuple with identical arguments. The prover checks
request order and scope directly from the call trace.

An inferred `rejects Unauthorized` requirement applies only when the arguments
match the declared types and the host enforces an empty authorization list.
The call must fail with `Auth(InvalidAction)`. A successful call or a different
error refutes the requirement. Calls with supplied credentials or recorded
authorization do not count. Deployments are excluded: source accounts use
recording, and `init_at` can report `Context(InvalidAction)` for several
different constructor errors. Exercise signature,
nonce and credential rejection with explicit signed or negative host scenarios.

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

`obj_cmp` orders `i64`, `u64`, `i128` and `u128` across immediate and object encodings, and compares symbols in ASCII order. The Soro specification language supports integer operands through signed `i128`. Address equality uses structural digests.

Specification literals and every evaluated intermediate of negation, addition, subtraction and multiplication must have magnitude at most `2^128 - 1`. This covers `u64` squares and both halves of `i128` results. A larger intermediate blocks proof even if the final value fits. Both the host and prover evaluate `&&` and `||` from left to right, skipping the right operand when the left determines the answer. Invariant storage bounds still apply to both sides. Use host tests for larger expressions and `u128`, `u256` or `i256` ABI operands.

Run `soro --help model` for the first two columns. Import presence alone does not establish modeled behavior.

| Area | Model limit | What to check |
| --- | --- | --- |
| `obj_cmp` | Address ordering is nondeterministic; --bounded-i128 restricts inputs and snapshots to [-2^48, 2^48] | Use an explicit host test for address ordering. |
| `vec_first_index_of` | a match or the end must be reached within four elements; exceeding this bound fails verification | A match in the prefix fixes the first index. A miss requires the end of the vector. |
| `require_auth` | computed principals require runtime observation | Check nested requests and credential rejection on the host. |
| `require_auth_for_args` | computed scope arguments or scopes over 32 elements require runtime observation | The trace distinguishes an empty argument list from a full invocation. |
| `fail_with_error` | non-return alone does not establish the named error | Test subsequent guard priorities on the host. |
| `contract_event` | token payload checks require a supported event layout | Inspect topic order and payload layout in token tests. |
| `call / try_call` | request traces do not establish callee effects | Run the actual callees for settlement and rollback. |
| `update_current_contract_wasm` | upgrade requests do not establish execution of replacement code | Check installation and the new implementation on the host. |
| `map_put` | distinct maps can have equal structural digests | The model sums pair digests modulo 2^256 to ignore insertion order. Check distinct keys on the host. |
| `extend_contract_data_ttl` | temporary storage expiry requires ledger evidence | Exercise allowance expiration across ledgers. |
| `get_address_from_muxed_address / get_id_from_muxed_address` | stable projections with symbolic address and ID | Use a known address and ID in a host test. |
| `on_failure rollback` | host-only; traps abort symbolic execution | The host compares contract data, TTL and target code after failures. |

The fork's [protocol 30 inventory](https://github.com/tomerweller/CertoraProver/blob/8.22.0-soro.4/soroban-coverage.tsv) classifies all 202 imports. The [model notes](https://github.com/tomerweller/CertoraProver/blob/8.22.0-soro.4/SOROBAN.md) describe structural digests, request traces and the transfer journal.

The separate [linked verifier](https://github.com/tomerweller/CertoraProver/blob/soroban-linked-6/linked/README.md) runs compiled callees for fixed deployments. The Swap control uses two unpaused token instances and authorized senders. Its rollback checks cover storage, modeled lifetimes and events. Five protocol 30 host cases run the same compiled modules through their constructors and check settlement and rollback. This does not establish network code identity, validate credentials, or cover reentrant calls.

See [verification status](/verification/status/) and [verification specification](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md) for details.
