# Temporary allocation

[Alloc](alloc.soro) uses `buffered_range` to build a vector of `count` packed
`u32` values in WASM memory before reading them back in order. Both the
Soro buffer and Rust vector start with four slots on the first push and
double capacity when full. Both need linear space and a checked sum.
`92682` is the largest count whose sum fits in `u32`.

**Stock-budget differences.** With host 30.0.1, protocol 30 and the
[pinned Stellar build](https://github.com/stellar/soroban-examples/tree/53536cff84f45f2a436f00afd3a9e7eb208cc783/alloc),
the SDK first exhausts its 100,000,000-instruction CPU budget at 489,023
elements (`99,999,951` CPU at 489,022, `+112` CPU per push). Soro uses less
CPU and memory at the measured boundaries. At 489,023 it still reaches
checked arithmetic overflow. It first exhausts its CPU budget at 533,037.
The measured failures in `[489023, 533036]` have different host error
codes. Both implementations roll back.

Only the fixed probes and independently checked binary-search steps in
[`allocation.py`](../../../conformance/allocation.py) with those specific
outcomes are `APPROVED_DIFFERENCE`. The test discovers each cutoff on
unchanged stock hosts. It checks the exact probes, outcomes, deployment,
storage and code TTLs, authorization, events, all 16 costs and a fresh
`sum(5) == 10` call on the same instance after each probe. A different
cutoff, an unexpected error or an overrun fails.

The 81 counts produce 243 invocations: **222 exact matches and 21 approved
differences**. All 81 deployments and 81 recovery calls match exactly.
These checks are separate from the benchmark totals.

The table shows metered CPU instructions and memory bytes. `O` means
`WasmVm/InvalidAction` and `B` means `Budget/ExceededLimit`.

| Count | Soro error | CPU | Memory | SDK error | CPU | Memory |
| ---: | :---: | ---: | ---: | :---: | ---: | ---: |
| 131073 | O | 30415879 | 2171884 | O | 41686329 | 3288944 |
| 262145 | O | 53354257 | 4269052 | O | 74589727 | 5386112 |
| 489022 | O | 73319433 | 4269052 | O | 99999951 | 5386112 |
| 489023 | O | 73319521 | 4269052 | B | 100000063 | 5386112 |
| 489024 | O | 73319609 | 4269052 | B | 100000175 | 5386112 |
| 500000 | O | 74285497 | 4269052 | B | 100527251 | 5386112 |
| 524288 | O | 76422841 | 4269052 | B | 100527251 | 5386112 |
| 524289 | O | 99230235 | 8463372 | B | 101052025 | 9580432 |
| 533036 | O | 99999971 | 8463372 | B | 101052025 | 9580432 |
| 533037 | B | 100000059 | 8463372 | B | 101052025 | 9580432 |
| 1000000 | B | 101043363 | 8463372 | B | 101052025 | 9580432 |

[Triangular](triangular.soro) computes the same arithmetic result without a
buffer. It is a separate constant-space example, not the allocation benchmark.

To include page growth, overflow and rollback in the comparison, run:

```sh
python3 conformance/allocation.py
SORO_STRICT_PARITY=1 SORO_METER_CASE=alloc SORO_METER_LOCAL=local::allocation_boundaries \
  cargo test --locked -p soro-conformance --lib paired_invocations -- --ignored --nocapture
SORO_STRICT_PARITY=1 SORO_METER_CASE=alloc SORO_METER_LOCAL=local::capacity_growth \
  cargo test --locked -p soro-conformance --lib paired_invocations -- --ignored --nocapture
```
