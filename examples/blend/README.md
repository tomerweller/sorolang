# Blend V2

Soro ports of the three contracts in [Blend v2.0.0](https://github.com/blend-capital/blend-contracts-v2/tree/c19abee5b9be4f49e0cda9057e87d343e5dcc095), under the upstream [AGPL](LICENSE). These are experimental examples.

See the [comparison data](../../conformance/status.json) for the latest recorded WASM sizes of [Pool Factory](factory.soro), [Pool](pool.soro) and [Backstop](backstop.soro). Under `blend/`, `modules` counts complete deployable files and `core` excludes custom sections. Both list Soro bytes first and published Rust bytes second.

From the repository root:

```sh
python3 conformance/blend.py
cargo test --locked --test correctness blend:: -- --ignored
```

The downloader checks each release digest. Tests compare function signatures and the records emitted by Soro, and require each Soro file to be no larger than its Rust counterpart. The protocol 30 host runs both implementations. Tests compare outcomes, authorizations, events, storage and expiry after each traced operation, normalizing the implementation hash.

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
