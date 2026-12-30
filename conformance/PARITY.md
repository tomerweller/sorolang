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

Each account scenario and allocation run creates a fresh directory under
`target/stock/` and prints its path. Overlapping runs stay separate. Each
directory contains two version 1 JSONL files: ordered `call` observations
and a `-report.jsonl` file with each expected and actual observation and
its disposition. CI retains both as `stellar-stock-observations`, including
on failure. Missing or malformed observations fail the check; later calls
still appear in the report.

### 2. Allow only the known stock-budget failure differences

Rust must exhaust the stock CPU budget (`Budget/ExceededLimit`) while
Soro stays within budget and returns the specified failure. Both calls
must roll back. A raised-limit run is diagnostic only.

- **Stellar `alloc`** (SDK SHA-256
  `cb3d5d3b00812a8712465baf756b3ffc476cb57e6d36a7c8f02a3052be5e54bf`):
  `sum(count)` reaches checked overflow (`WasmVm/InvalidAction`) in Soro.
  The SDK first exhausts its budget at 489,023 and Soro at 533,037.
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

## Decision of 17 December 2026: OpenZeppelin registry stock calls

The user approved four `APPROVED_DIFFERENCE` observations for
`ConfidentialVerifierContract.verify_proof`, circuit **0**. These are
successful calls returning `false` on Soro: a caller can continue. Both
OpenZeppelin builds must instead fail with `Error(Budget(ExceededLimit))`,
`success=false`, exhausting CPU alone. Soro must report `Bool(false)`,
`success=true`, with no exceeded limit. This is distinct from the
standalone verifier's rolled-back `Contract(4)`.

Use OZ `ddc327eb92d63709436da3a8455f641c2d5476c5` with the lock-only
Nethermind 0.1.1 upgrade (`f512c202db5cadf564e79cb07319aea43f3aac8b`),
protocol 28 SDK modules, protocol 30 Soro module, host 30.0.1,
ledger protocol 30, 100,000,000 CPU
and 40 MiB memory. Required WASM SHA-256:

- Canonical: `554e956880a53e18635294cd46bef7f19c36d86eda61393567dd9fd95e338726`
- Historical 0.1.0 control: `0640415b7665023de9b28c476ea6bd867b2a217e7244c1d114452325259b39bc`
- Soro: `e2c6648e08178ae57016cc6b0238f520a0277d45fef6eaa0b6ded1941a6b2cfd`

| Zero-based root ordinal | (log, public inputs, offset) | SHA-256 of stored key ‖ public inputs ‖ proof |
| --- | --- | --- |
| 23 | (27, 0, 1) | `f3b224f8162bf33a142aacd8e49199796fefd2181672dd783f0dfd12d793b223` |
| 28 | (28, 0, 1) | `a02ff2d8fc80c5fdbc509599ce4af0e35ae5ee9c634608845ee4542a28f32521` |
| 33 | (28, 0, 268435456) | `99d5842235b947b3728972d29aaa10419448a85e749bb293e10e20e3b81252c3` |
| 38 | (28, 128, 1) | `bc3d6da9d44b1b7fc88ae4ebd4cebe6cdc5744c58ef78f2febe9b2e088f3774f` |

The [stock checker](oz_stock.py) independently reconstructs the eight
`simple_circuit` scenarios and delivered XDR arguments. Each requires
deployment and its constructor child, registration, a getter, verification
and an unchanged getter. Depths 1 and 24–26 must return `false` successfully
on all three builds. Require 44 `EXACT` and four `APPROVED_DIFFERENCE`
observations against the canonical build. Reject missing, reordered or
changed inputs, different results (including unexpected agreement), changed
flags, effects, or any cost increase. Verification must leave the physical
ledger, TTLs and code unchanged, with no authorizations or contract events.
This decision covers no other circuit, deployment, inherited method,
nested call or cost increase.
Stock journal SHA-256:
`252b2072efc707301ece46c3e5e372474bc95181122ee4bc7a23e6480067b655`.

## Decision of 17 December 2026: one SAC memory measurement

The user approved **one** additional `APPROVED_DIFFERENCE`: counter 1
(`mem_bytes`) on `oz_token_auditor_integration`, zero-based root 37
`claw-valid` (`clawback`), child 2, depth 1, `transfer`. Use the exact
three registry WASMs, dependency pins, host, protocols and stock limits
above. The transfer is from the fixed token contract to the owner account
for 200 raw units. The verifier has already returned `true` in child 1;
it does not run inside the SAC. Host 30.0.1 subtracts invocation-wide
peak memory at child entry from peak at exit. This does not establish
equal child-local allocation. Lower root costs cannot offset an increase.

| Required identity | Hex ID or SHA-256 |
| --- | --- |
| Compliant-token WASM | `132e11c23c901d54adfe46182fc7567a7e14849e8f0ffb902ab7947a75f724c7` |
| Auditor WASM | `243c84069b658c006d0500b156e18baa7537fbd95cfbbd51486667dd675aa901` |
| SAC target | `01796c08d10999ac88796a5c68390d7536ea9e1de94f456681959eb24da983c7` |
| Root argument XDR | `bafe1d10c95934c2288e514807e14971d0ec4c4322434d52bc93bc49b5fbf143` |
| Circuit 100 VK | `665eb9cf680c89228084647b0d601183f44678c259ed400bd08226024310560b` |
| Public inputs | `6a71287a514736d5ae983e9feeb0108b6b130f6e41946cd939247958599c8c05` |
| Proof | `36831e08bda915dceb1f44dd9d687ba9013c3edc34b51f0e4e339f30a9fca999` |
| Verifier argument XDR | `d282dc877f8559767d5af3890e080f83bb1b1a03c53318134949539010b1ef1b` |
| SAC argument XDR | `fe14b3c6c3bc5e69da98752efdb77cdd3e9ae82dc44c2d50360e143e3881442f` |
| Complete ordered role records (compact sorted JSON) | `6045e767863a67af6e4f2c56cffbec2c63d7035cade51831a5571612ed8ddabc` |
| Reviewed graph journal | `28a1af254ba626b89ae4e5d9ebc3cff46a3712562adaf3dc834bf99ffc3000bf` |
| Original decision evidence digest | `e959d40cdd195e57a391598f2d8e640d72e783b6eba933e410aba8f30d98eb89` |
| Original evidence manifest digest | `fc9b9580f411107403affceb6dce48a53885c4eb8a544710c6765ec4830a3386` |
| Original graph journal with the child decision recorded | `cc3ccef9721688be805cf58e87d9df059deff6a450904bf0ffccc7e1bbb1db09` |

At the protocol 30 migration the registry differed from the previous Soro module
`5ab612ad3087113b0404b001ba92095b65ac23fcf4d188d8b201f71724d8c37e`
only in `contractenvmetav0`. Substituting the prior module and its hash
in the physical ledger entries and recomputing their digests reproduced
the prior ordered role digest
`8fdd5b2109af9fc4f58688760d127c9912c97a78cb1bc4c564748adb0794e5ac`.
That migration left all invocation counters and effects unchanged.

Require successful `Void` transfer and root, unchanged expected signer
tree, events, storage, TTLs and subsequent balances, and root peaks of
5,444,903 / 5,450,373 / 3,409,977 bytes (historical / canonical / Soro).
Exact transfer vectors in [meter order](../src/test_runner/resources.rs):

```text
Both OZ builds [141808,     0, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
Soro           [141808, 29934, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
```

Require 81 `EXACT` and one `APPROVED_DIFFERENCE` in this 43-root,
39-child graph. The parent is not a second exception. Negative controls
must reject changed pins, scenario, arguments, child identity, outcomes,
effects, peaks or any vector component, including unexpected agreement.
No other frame, operation or counter inherits this decision.

## Decisions of 22 December 2026: compiler cost improvements

### 1. The liquidity calculator finishes within its budget

The user approved one `APPROVED_DIFFERENCE` for Aquarius
`liquidity_pool_liquidity_calculator`, test `test_out_of_fuel`, zero-based
call 3, `get_liquidity`. On the same input and stock limits the pinned Rust
contract must fail with `Error(Budget(ExceededLimit))` and change nothing.
Soro must succeed with `[345242385178]`, within the CPU limit and at or
below Rust in all 16 cost fields.

The Rust contract itself supplies the expected answer: given 400,000,000
CPU it must return the same value. The other four calls, including the read
after the failure, compare exactly. The strict Aquarius comparison runs
[this check](../crates/soro-conformance/src/liquidity.rs) in place of the usual one
for that test alone. It requires the reference module by SHA-256.

### 2. New Soro modules under the earlier decisions

A change in generated code gives every Soro module a new hash. The user
approved replacing the pinned Soro hashes provided the checks bound to them
pass. No reference module, input, scenario, limit or expected result changed.
This covers the protocol 28 modules too, which are no longer byte-identical
to earlier releases. The replaced pins are:

- The UltraHonk registry module, and the journals and role records whose
  digests include its hash. The decision of 17 December gives the new values,
  except for its two digests of the evidence reviewed that day. The
  fixed-shape validation compiler change of 23 December refreshed these pins
  and journals again, as did the single storage reads added to the shared
  modules that day. The user approved new pins for the example and package
  simplifications of 24 December. Record key validation and proof-visible
  storage reads left both registry journals' measured costs unchanged,
  including every component of the SAC transfer.
- The standalone UltraHonk module: 97 `EXACT` and four `APPROVED_DIFFERENCE`.
- The `account` module: 11 `EXACT` and 14 `APPROVED_DIFFERENCE`.
- The `alloc` module: 222 `EXACT` and 21 `APPROVED_DIFFERENCE`. The user
  separately approved moving the first count to exhaust Soro's budget from
  533,036 to 533,037. Count 533,035 remains a required probe.

These totals match the earlier decisions, as do the registry's 1,123 `EXACT`
and five `APPROVED_DIFFERENCE`. In the approved SAC memory case the measured
excess stayed at 29,934 bytes as Soro's root peak fell from 3,607,663 to
3,410,434 bytes.

## Decision of 23 December 2026: later Privacy Pools deposits

The user approved one `APPROVED_DIFFERENCE` for Stellar
`privacy-pools/contract`: `deposit` once the pool already holds a commitment.
The pinned Rust contract (`895e0e1c4d88a48ed457afdc4d5852f51f451f318fc0e36f6a645e6c02fc2bf3`)
must fail with `Error(Budget(ExceededLimit))` and leave the contract
unchanged. It reloads its tree with empty caches, then computes an empty
subtree of up to 2^19 leaves one node at a time. Soro must succeed within
the stock limits.

[The gate](../crates/soro-conformance/src/deposits.rs) makes two deposits. It
compares the constructor and the first deposit exactly, and requires less CPU
and no more memory than Rust for the second. Soro then writes ledger entries
that the failed Rust call does not, so their I/O and rent are not compared.
The new root must equal the one that the upstream `lean-imt` library computes
for the same commitments without reloading the tree.

This does not extend to other inputs. A commitment at or above the field
order must match Rust exactly: store it unchanged and reduce it when hashing.

## Decision of 27 December 2026: SDK 30 performance references

The pinned release defines the published contract. Compare its entire
`contractspecv0` and raw function exports against Soro, including the
original `_` linker probes. For costs, use the same upstream source and
release profile built for protocol 30 with SDK 30.0.0. Check its protocol
and callable WASM signatures and replay the original behavior. SDK 30
changes spec generation for storage-only types, error types, events and
unit results, and uses a global to retain its link sections. These changes
do not change the published ABI required of the Soro port.

The user approved resetting Soroswap's frozen limits to the per-field
minima across its three SDK 30 builds. Keep each of the three live
comparisons. The original linker probes retain their own limits.

The user also approved retaining individual earlier differences after
checking that the original and rebuilt Rust outcomes agree. The paired
runner repeats both of the following checks on both Rust builds and
requires matching observations, including rollback, before reporting an
`APPROVED_DIFFERENCE`. The [cost vectors](paired_observations.py) and
[module hashes](pins.json) bind the new evidence:

- Privacy Pools, `local::later deposits fit the stock budget`, ordinal 2:
  both Rust releases exhaust CPU on the second deposit. SDK 30 uses
  100,000,207 instructions. Soro uses 21,190,639 and returns index 1.
  The root, nonce and rollback checks from 23 December still apply.
- Aquarius, `test_out_of_fuel`, ordinal 3: both Rust releases exhaust CPU
  under stock limits. At the higher diagnostic limit SDK 30 uses
  153,121,697 instructions and returns `[345242385178]`, the same value
  Soro returns in 96,859,404 instructions under stock limits. This decision does not cover
  `init_admin` or any increase in rent.

The [verifier review](verifier-sdk30.md) records the four approved depth
cases on each interface. After reviewing the host traces, the user
separately approved the SDK 30 peak-memory difference only for
`oz_token_auditor_integration`, root 37 (`claw-valid`), child 2, SAC
`transfer`. Require exactly 29,934 bytes for Soro and zero for SDK 30,
the complete pinned graph journals, vectors and root peaks in that review.
The parent has no exception. Governor CPU and Aquarius rent remain subject
to all limits.

## Review of 30 December 2026: native WASM results

The user approved new Soro hashes and measurements for the 14 account
safeguards, the four depth cases on each verifier interface, `get_liquidity`,
the second `deposit` and the one SAC transfer above. The inputs, expected
results, Rust pins and cost limits are unchanged. The [account](security.py),
[verifiers](pins.json), [calculator](paired-soro.txt) and
[Privacy Pools](status.json) checks bind those decisions to the new modules.

Restoring the previous Soro executable, its ledger references and ordering,
and the previous CPU, memory and fee counters reproduced both registry
journals from [the prior revision](https://github.com/tomerweller/sorolang/tree/545754e552b574d0fac8355ed33612745facdbef)
byte for byte. Every changed counter decreased. Both SDK 30 journals were
byte-identical across revisions. Soro's root peak fell from 3,410,434 to
3,409,977 bytes; the two [transfer vectors](verifier-sdk30.md#reviewed-registry-transfer)
are unchanged.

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
protocol compatibility, deployment or core size limits, missing observations,
unexpected effects or failed rollback. Compare every cost dimension
independently. The exact SAC memory measurement above is the only approved
increase. A lower total cannot offset an increase in one dimension.
