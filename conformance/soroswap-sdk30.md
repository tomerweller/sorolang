# Soroswap SDK 30 ceiling review

The [frozen ceilings](soroswap-limits.json) cover 18 source-account deployments,
158 method invocations and five linker probes on protocol 30, host 30.0.1.
The upstream revision is `2adfed2e30cdc37a9d783509be3f89c84b7a1186`.
For each operation, take the minimum of each of the [16 resource fields](measurements.py)
independently across `reference`, `first` and `second`. Only the Rust side
contributes to the ceilings. [CI](check_soroswap.py) requires Soro to meet
both the frozen and live minima and agree across profiles.

## Build identities

The [builder](soroswap.py) uses Rust 1.95.0, Stellar CLI 30.0.1 and
wasm-tools 1.264.0. The [SDK 30 lock](soroswap-sdk30.lock) pins
`soroban-sdk` 30.0.0. The builder retains the upstream overflow settings,
Address token interface and original token event helpers. The router uses
the locked 0.3.0 library. The [wrapper](soroswap_rustc.py) fixes the pair
and factory crate identities for each profile (`legacy` builds `reference`).

All 15 [SDK 30 WASMs](soroswap-sdk30.txt) and 15 [original WASMs](soroswap-markers.txt)
matched their SHA-256 pins and passed `wasm-tools validate`. The SDK 30 pair
matches between `reference` and `second`; the factory matches between `first`
and `second`. The other three SDK 30 contracts match across all profiles.
Costs still vary across profiles for 37 operations.

Only the originals (SDK 22.0.3 library, SDK 20.2.0 elsewhere) export `_`.
Their isolated `WasmVm(UnexpectedSize)` probes retain all 80 original
ceilings. The generator separately pins the digest of those five rows.

## Changes from the previous ceilings

Compared with `9eb2d45671760221773df8b2432a351a9e547ddc`, all 181 operation
identifiers and their order are unchanged. The following counts describe
changes in Rust ceilings. All other fields are unchanged.

| Field | Higher | Lower |
| --- | ---: | ---: |
| CPU | 100 | 76 |
| Memory | 102 | 74 |
| Fee | 16 | 52 |
| Persistent rent ledger-bytes | 0 | 11 |
| Persistent rent | 0 | 11 |
| Persistent rent divided by 12 | 0 | 11 |

For `create_pair`, both hosts extend the same protocol 30 Soro pair
`6654dfb4f4079d3e15c0542e83fe0dc67cf5cf76d3509042d204d22dc87e30a3`
from ledger 4,095 to 518,400. The frozen persistent rent ledger-byte limit
falls from 156,656,608,785 to 123,815,663,010. Pinning it independently
catches growth in the shared fixture even if both live costs rise together.

The initial release journal (SHA-256
`bf507bc5e680bd0d08ea4dd8f6a8ad47396a452a1d82963c8d85ba1c6d5f4f4a`)
contained 528 calls and 15 probes. Its Rust vectors reproduce all 2,896
limits. That journal lacked run summaries, so it supports the numerical
review only. A complete strict run and router evidence are required for parity.

## Reproduce

From the repository root, with the pinned tools available:

```sh
export RUSTUP_TOOLCHAIN=1.95.0 CARGO_BUILD_JOBS=2
PYTHONPATH=conformance python3 -c 'import amm; amm.build("soroswap")'
SORO_STRICT_PARITY=1 SORO_METER_CASE=soroswap_ SORO_METER_EVIDENCE=target/soroswap.jsonl \
  cargo test --locked --release -p soro-conformance --lib amm_invocations -- --exact --ignored
SORO_TRADE_EVIDENCE=target/soroswap-trades.jsonl \
  cargo test --locked --release --test correctness amm::soroswap_round_trip -- --exact --ignored
python3 conformance/generate_soroswap_limits.py target/soroswap.jsonl > target/soroswap-candidate.json
cmp conformance/soroswap-limits.json target/soroswap-candidate.json
python3 conformance/check_soroswap.py
```

The [standalone generator](generate_soroswap_limits.py) reads matched builds
from `target/reference/matched` by default. It requires all three summaries
and prints a candidate without updating the checker or its pin. The reviewed
file SHA-256 is `95abb73521a87a5306f461286e0662591397cbfc4eab7c812d6e874da0a894bb`.
The checker writes the per-operation vectors to `target/soroswap-costs.json`.
