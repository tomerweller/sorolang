# UltraHonk verification on SDK 30

The original releases remain the exact published ABI references. Both
comparisons also check the callable interface and module protocol, replay
the original Rust behavior and measure Soro against the SDK 30.0.0 rebuild.
Host 30.0.1 runs all three at ledger protocol 30 under the stock limits
(100,000,000 CPU and 40 MiB). The original Rust modules target 28; the
rebuilds and Soro target 30.

The [original decisions](PARITY.md) identify the release revisions, inputs
and expected results. The same four invalid `simple_circuit` inputs occur
in two distinct interfaces. Their key, public input and proof digests are
checked in order. The review below covers only `verify_proof` on those
inputs. Each row gives CPU instructions for the original Rust release,
the rebuild and Soro, respectively.

## OpenZeppelin registry, circuit 0

OZ `ddc327eb92d63709436da3a8455f641c2d5476c5` uses Nethermind 0.1.1.
SDK 30 WASM SHA-256:
`c0337d98739196db61c0530dc3733eb9ea8afc259d6165bf01e9613eb9e7b57e`.

| Root (zero-based) | Log, public inputs, offset | Original | SDK 30 | Soro |
| --- | --- | ---: | ---: | ---: |
| 23 | 27, 0, 1 | 100832024 | 100832194 | 64937368 |
| 28 | 28, 0, 1 | 102619367 | 102619537 | 65870780 |
| 33 | 28, 0, 268435456 | 102641339 | 102641509 | 65870780 |
| 38 | 28, 128, 1 | 100626939 | 100627109 | 72849948 |

In each row both Rust calls fail with `Budget/ExceededLimit`, exhausting
CPU alone. Their diagnostics identify `bn254_multi_pairing_check` in the
first three cases and `bn254_g1_msm` in the fourth. Soro succeeds with
`false`; callers can continue. No authorization, event, state, TTL or
code changes occur during any of these calls. Each subsequent getter
returns the registered key. The original stock oracle and its controls
still run; `oz_gate.py` additionally pins the entire SDK 30 stock journal
(`760d3458dcdc65aa767c878ae6262eb13d881357b41e3da57d92783bd3e7af19`).
The stock suite has 44 exact observations and four approved differences.

## Standalone Nethermind 0.1.1

Revision `f512c202db5cadf564e79cb07319aea43f3aac8b`, SDK 30 WASM SHA-256:
`9457a7491d56c5db6eaf2b7ffcfc58edf66fe9730ba1380cdaac4fcb3900d7ff`.

| Call (one-based) | Log, public inputs, offset | Original | SDK 30 | Soro |
| --- | --- | ---: | ---: | ---: |
| 15 | 27, 0, 1 | 100694399 | 100694382 | 64556935 |
| 19 | 28, 0, 1 | 102481742 | 102481725 | 65490347 |
| 23 | 28, 0, 268435456 | 102503714 | 102503697 | 65490347 |
| 27 | 28, 128, 1 | 100489314 | 100489297 | 72469515 |

Both Rust builds fail each call with `Budget/ExceededLimit` (CPU only).
Soro fails with `Contract(4)` within budget. Each rejection rolls back
and `vk_bytes` returns the same key before and after. SDK 30 describes
the result error type as the UDT `Error` where the original publishes
the built-in `error`. The original spec remains exact. The rebuild has
the same callable exports and signatures.

Run `python3 conformance/ultrahonk.py`, then use a fresh evidence directory:

```sh
mkdir target/ultrahonk
SORO_STOCK_EVIDENCE=target/ultrahonk cargo test --locked -j2 --release \
  -p soro-conformance --lib ultrahonk::nethermind_ -- --ignored --test-threads=1
python3 conformance/ultrahonk_evidence.py target/ultrahonk
```

The four suites require 97 exact comparisons and four approved differences
per reference. The checker authenticates the original ordered inventory
first, then independently requires SDK 30 identity, observed limit flags,
behavior, all 16 counters for each reviewed call and no cost increase.

## Reviewed registry transfer

`python3 conformance/oz_gate.py` requires 1,123 exact SDK 30 comparisons,
four approved depth differences and one approved memory difference. In `oz_token_auditor_integration`
root 37 (`claw-valid`), child index 2 is the native SAC `transfer` after
the verifier has returned `true`. The SDK 30 and Soro transfer vectors are:

```text
SDK 30 [141808,     0, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
Soro   [141808, 29934, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
```

The SDK 30 decision covers only this child. Both full journals below,
both peaks and all 16 transfer counters must match, including the increase.
The report retains dimension 1 as higher and labels the child
`APPROVED_DIFFERENCE`. The root must still match exactly.

### Why the same native transfer increases only Soro's measured peak

Host 30.0.1 takes snapshots in `host/invocation_metering.rs` using
`Budget::get_mem_bytes_consumed()`, the invocation-wide peak. It subtracts
the entry snapshot from the exit snapshot. Popping a VM frame refunds
linear memory (`host/frame.rs`) without reducing the peak (`budget.rs`).
The registry WASMs declare 17 initial pages for Rust and one for Soro.

For diagnosis only, a local copy of host 30.0.1 logged
`budget.get_mem_bytes_net()` alongside `invocation_resources.mem_bytes`
in `snapshot_current_resources`. Running `oz_token_auditor_integration`
produced byte-identical journals to the stock run: `calls.jsonl` SHA-256
`be5f4a9762c1b631df7e879f9bb589eee424b11d6eb177a48ce8db82a02af707`,
`sdk30.jsonl` SHA-256
`f811dfddaf429e011d0620234c97b4c854bfd5b28e5bc84b4ed5574e46f70738`.

| Snapshot | SDK 30 live | SDK 30 peak | Soro live | Soro peak |
| --- | ---: | ---: | ---: | ---: |
| Verifier exit | 4336194 | 5450322 | 3220303 | 3285855 |
| SAC entry | 4495139 | 5450322 | 3379248 | 3379248 |
| SAC exit | 4525073 | 5450322 | 3409182 | 3409182 |
| Root exit | 4526325 | 5450322 | 3410434 | 3410434 |

The caller adds 158,945 live bytes on both paths between the verifier
and the SAC. This already exceeds Soro's 65,552 bytes of headroom after
the verifier returns. During transfer, live usage rises by 29,934 bytes
on both paths. Rust remains below its earlier peak. The registry has
already returned and cannot change the caller or the native transfer.
Padding the verifier to raise its peak or substituting live usage for the
stock counter would conceal the measured difference.
