# Blend V2

Soro ports of the three contracts in [Blend v2.0.0](https://github.com/blend-capital/blend-contracts-v2/tree/c19abee5b9be4f49e0cda9057e87d343e5dcc095), under the upstream [AGPL](LICENSE). These are experimental examples.

| Contract | Soro bytes | Published Rust bytes |
|---|---:|---:|
| [Pool Factory](factory.soro) | 1,692 | 3,230 |
| [Pool](pool.soro) | 46,279 | 57,328 |
| [Backstop](backstop.soro) | 18,209 | 30,772 |

From the repository root:

```sh
python3 conformance/blend.py
cargo test --locked --test correctness blend:: -- --ignored
```

The downloader checks each release digest. Tests compare the callable ABI, emitted public record fields and individual file sizes. The protocol 30 host then compares outcomes, authorizations, calls, events, storage and expiry after each operation, normalizing the implementation hash.

To inspect modeled CPU instructions and memory bytes for each call, run:

```sh
SORO_TRACE_METER=1 cargo test --locked --test correctness blend:: -- --ignored --nocapture --test-threads=1
```

`BLEND_SIZE` reports Soro and Rust bytes. `TRACE_METER` records the implementation
hash, method, success flag, instructions and memory bytes. Within each test,
group rows by hash (Rust first, then Soro) and pair calls in invocation order.
Repeated invocations exercise different inputs and ledger states.

* Factory deploys the upstream Pool on both sides to isolate address derivation and constructor behavior.
* Pool exercises administration, reserve configuration, lending, interest, allowance netting, flash loans, emissions, liquidations, bad debt and interest auctions. It uses Stellar assets and test doubles for price feeds, the receiver and backstop.
* Backstop exercises the withdrawal queue, donations and draws against the upstream Factory and Pool. A separate rewards trace uses a mock emitter and Comet LP with a Stellar asset for BLND.

These traces do not prove equivalence for every input. In particular the tests isolate one implementation at a time, do not reproduce every upstream test, and use mocked authorization for Blend. Error metadata and documentation are not compared.
