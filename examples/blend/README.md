# Blend V2

Soro ports of the three contracts in [Blend v2.0.0](https://github.com/blend-capital/blend-contracts-v2/tree/c19abee5b9be4f49e0cda9057e87d343e5dcc095), under the upstream [AGPL](LICENSE). These are experimental examples.

See the [comparison data](../../conformance/status.json) for the latest recorded WASM sizes of [Pool Factory](factory.soro), [Pool](pool.soro) and [Backstop](backstop.soro). In each `blend/` row of `artifacts`, `full` counts the complete deployable file and `core` excludes custom sections. Both list Soro bytes first and published Rust bytes second.

From the repository root:

```sh
python3 conformance/blend.py
cargo test --locked --test correctness blend:: -- --ignored
```

The downloader checks each release digest. Tests compare function signatures and the records emitted by Soro, and require each Soro file to be no larger than its Rust counterpart. The protocol 30 host runs both implementations. Tests compare outcomes, authorizations, events, storage and expiry after each traced operation, normalizing the implementation hash.

To inspect the resources for every deployment and call, run:

```sh
dir=$(mktemp -d target/blend.XXXXXXXX)
SORO_BENCHMARK_EVIDENCE="$dir/blend-benchmark.jsonl" \
  cargo test --locked --test correctness blend:: -- --ignored --test-threads=1
```

In the version 1 JSONL file, `artifact` reports Soro
and Rust bytes and hashes. `trace` records the implementation hash, method,
success flag, instructions and memory bytes in invocation order, Rust first
and then Soro for each scenario.

`call` pairs the Soro and SDK vectors directly, in
[meter order](../../src/test_runner/resources.rs). The
[recorded invocations](../../conformance/blend-costs.jsonl) include the
module hashes (Soro first), XDR input and successful result digests, or the
actual error. Each scenario starts with deployment at ordinal 0, following
WASM upload. The CPU comparison numbers subsequent calls from zero and
lists each contract's scenarios consecutively. A higher cost in any
field fails the test, including a write footprint on an aborted call.

* Factory deploys the upstream Pool on both sides to isolate address derivation and constructor behavior.
* Pool exercises administration, reserve configuration, lending, interest, allowance netting, flash loans, emissions, liquidations, bad debt and interest auctions. A two-asset batch revisits the first reserve. Other batches fill an interest or liquidation auction between two supplies. Each checks rollback on a rejected final request and recovery, including the auction and reserve balances. The tests use Stellar assets and test doubles for price feeds, the receiver and backstop.
* A separate `pool_caps` trace starts with the same Pool setup at 1:1 exchange rates. It checks withdrawal and repayment just below, at and just above the remaining balance, including rollback when a second burn fails and recovery on the next call.
* Backstop exercises the withdrawal queue, donations and draws against the upstream Factory and Pool. A separate rewards trace uses a mock emitter and Comet LP with a Stellar asset for BLND.

These traces do not prove equivalence for every input. In particular the tests isolate one implementation at a time, do not reproduce every upstream test, and use mocked authorization for Blend. The separate [published interface check](../../conformance/README.md#published-interfaces) verifies the raw linker export, error metadata, types and documentation for all three releases.
