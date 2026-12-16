# Contract parity decisions

Compare the same inputs and initial state on the same host under stock
limits. Report each invocation, including deployment and recovery, as:

- `EXACT`: both sides match the expected behavior and all independent
  checks pass. Soro can use fewer resources.
- `APPROVED_DIFFERENCE`: both sides have the specific expected outcomes
  below, and every other check passes. Count these separately from `EXACT`.
- `MISMATCH`: fail the comparison. This includes an unexpected result on
  **either** side, even if both sides now agree.

Only explicit user approval for a specific difference can change this
policy. A snapshot, a previous run or another case with the same error
does not grant approval. Keep the checks with the port. Never infer the
expected results or required inventory from the observations being tested.

## Decisions of 16 December 2026

### 1. Retain the stronger Stellar account checks

Stellar `account` and `alloc` use revision
`53536cff84f45f2a436f00afd3a9e7eb208cc783`, protocol 30 on both sides,
host 30.0.1. The account SDK WASM SHA-256 is
`c16f700f250991b7ca5315bf671e74927e319c1fb2f31a0ed8bda38ea54ff80f`.

| Account scenario | Soro | SDK |
| --- | --- | --- |
| `empty_signer_set` deployment | `Context/InvalidAction`, no state or auth | Accept, deployment auth and `SignerCnt` 0 |
| `empty_signatures` on the ordinary callback | `Contract(1)` | Accept |
| `distinct_signers` with the same key twice | Count 1 | Count 2 |
| Self-call with that key's valid signature | Accept | `Contract(1)` |
| `signed_limited_burn`, 60 or 100 against a limit of 100 | Accept | `WasmVm/InvalidAction` |
| Signed 101 or two burns of 60 in one callback | `Contract(1)` | `WasmVm/InvalidAction` |
| Signed negative amount | `Contract(2)` | `WasmVm/InvalidAction` |
| `limited_burn_requires_a_signature`, unsigned burn of 60 | `Contract(1)` | `WasmVm/InvalidAction` |

The last scenario also repeats the signed, cumulative and duplicate-key
checks. Count distinct registered keys and read the amount from argument
1 of `burn(from, amount)`. Both sides must accept a single valid signature
for a single key, reject it for two distinct keys with `Contract(1)`,
reject repeated signatures with `Contract(3)` and accept a signed burn
of 60 before the limit is set.

Run `python3 conformance/security.py` independently. Its `CASES` and
`manifest(case)` specify the `local::` scenarios, ordered inputs, results,
authorization and state across resets. Require all 25 observations:
11 `EXACT` and 14 `APPROVED_DIFFERENCE`. The counts alone cannot establish
that the right calls ran or that deployment and rollback were correct.

### 2. Allow only the known stock-budget failure differences

Rust must exhaust the stock CPU budget (`Budget/ExceededLimit`) while
Soro stays within budget and returns the specified failure. Both calls
must roll back. A raised-limit run is diagnostic only.

- **Stellar `alloc`** (SDK SHA-256
  `cb3d5d3b00812a8712465baf756b3ffc476cb57e6d36a7c8f02a3052be5e54bf`):
  `sum(count)` reaches checked overflow (`WasmVm/InvalidAction`) in Soro.
  The SDK first exhausts its budget at 489,023 and Soro at 533,036.
  Only 21 specific probes between those boundaries qualify. Run
  `python3 conformance/allocation.py`: `required_counts()` reconstructs
  81 distinct counts independently of the observed results. For each count,
  `manifest()` requires deployment (ordinal 0), `sum(count)` (1) and
  recovery `sum(5) == 10` (2). Require 222 `EXACT` and 21
  `APPROVED_DIFFERENCE` records. Only ordinal 1 can differ.
- **Standalone Nethermind UltraHonk 0.1.1** (revision
  `f512c202db5cadf564e79cb07319aea43f3aac8b`, WASM SHA-256
  `6bd583d3e403b43bafd0194247bd1dab8ce7311622a5b8cc02c0e762131502c4`):
  `verify_proof` must return `Contract(4)` on the invalid `simple_circuit`
  depth fixtures with `(log, public inputs, offset)` equal to `(27, 0, 1)`,
  `(28, 0, 1)`, `(28, 0, 268435456)` or `(28, 128, 1)`. Bind the actual
  key, inputs and proof, not just the tuple. Deployment and key reads
  before and after rejection must match exactly. The
  [evidence checker](ultrahonk_evidence.py) requires 101 observations
  across four suites: 97 `EXACT` and four `APPROVED_DIFFERENCE`. See the
  [per-case measurements](../examples/ultrahonk/README.md).

Never count acceptance of an invalid proof as a passing verification.
The separate OpenZeppelin confidential verifier remains `PENDING` and
is excluded from matched totals.

## Required evidence

For each invocation retain a record with suite, scenario, operation and
ordinal; reference role, revision and actual WASM SHA-256; Soro WASM
SHA-256; module protocols, host version and limits; inputs or their digest;
expected and actual results on both sides; authorization, ordered events,
storage, code, TTLs and rollback; both [16-field resource vectors](README.md)
and the disposition. Bind these to the independently expected sequence.
Missing, incomplete, duplicate, unexpected or misordered records fail.
Report failures even when another scenario has already failed.

No decision waives [published metadata or raw exports](README.md#published-interfaces),
protocol compatibility, deployment or core size limits, any per-operation
cost increase, missing observations, unexpected effects or failed rollback.
Compare every cost dimension independently. A lower total cannot offset
an increase in one dimension.
