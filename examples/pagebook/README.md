# PageBook

PageBook is an experimental central limit order book for Stellar asset
contracts (SACs). This example ports the [Rust contract](https://github.com/tomerweller/pagebook/tree/557bdd1e2fb4ba24f40bae23e083f2c5acf53da0/contracts/pagebook)
and [shared entries and constants](https://github.com/tomerweller/pagebook/tree/557bdd1e2fb4ba24f40bae23e083f2c5acf53da0/crates/pagebook-types)
at `557bdd1e2fb4ba24f40bae23e083f2c5acf53da0`. See the upstream
[architecture](https://github.com/tomerweller/pagebook/blob/557bdd1e2fb4ba24f40bae23e083f2c5acf53da0/docs/04-architecture.md)
for the ledger layout and client protocol.

From the Soro repository root:

```sh
cargo run --locked -- test examples/pagebook/pagebook.soro
cargo run --locked -- build examples/pagebook/pagebook.soro
```

The [companion](pagebook.test.soro) runs on a local host with real SAC
implementations. Its first case places three asks, quotes a bid, checks the
authorization tree and events, then settles the makers and collects fees.
No network or upstream checkout is needed.

## Trading

1. Construct with `admin` and `fee_recipient`. The admin calls `create_market`
   with distinct base and quote SACs that authorize the vault. Market IDs
   start at zero. One lot represents `lot_size` base atoms; at tick `t` it
   costs `t × tick_size` quote atoms. The upper tick bound is exclusive.
2. Call `quote_place(market, is_bid, limit_tick, qty)` for the start tick,
   visited levels, gross fill and footprint hints. This simulation reserves
   nothing. The client still needs the owner/nonce key, token balances,
   padding and any required restores.
3. Authorize `place` with the start tick, a nonce and `PlaceFlags`. A bid
   escrows quote at its limit; an ask escrows base. The result is
   `(rested, filled_lots, quote_atoms)`. Taker fees round up on the output
   token. `post_only` rejects a crossing top, `fill_or_kill` rejects any
   remainder, and `no_rest` returns unused escrow. A remainder below the
   minimum or still crossing after the walk is refunded too.
4. Inspect `best`, `level` and `order`. Each price has a FIFO vector of
   open lots. A sweep advances its generation without rewriting maker
   orders. `settle(owner, market, nonce)` pays proceeds and refunds open
   escrow, returning both amounts in atoms. Cancelling the last slot can
   leave a stale best tick until a walk visits it.

`replace` and `replace_batch` settle and repost under the same nonce.
`route` shares the smallest market crossing budget across up to four legs
and rejects crossing an earlier rest in that route. Transfers aggregate
per token in three passes: backed payouts, incoming escrow, then unspent
refunds. This lets a later leg spend an earlier fill.

`set_market_caps`, `set_admin`, `set_fee_recipient` and `set_paused` require
the current admin and extend the instance and code lifetime. Anyone can
call `keepalive` or `collect_fees`; fees go to the configured recipient.
Pausing blocks new trades and replacements but allows settlement.

## Compare with Rust

With Python 3.11+, Git, Stellar CLI 30.0.1, Rust 1.95.0 and the `wasm32v1-none` target, run
the same check as [CI](../../.github/workflows/pagebook.yml):

```sh
python3 examples/pagebook/replay.py
```

The [runner](replay.py) checks out the pinned revision under `target/`,
builds the unchanged SDK 27.0.6 release and runs the 137 native tests with
the original lockfile. In a separate directory it builds the same source
and release profile with SDK 30.0.0 and [sdk30.lock](sdk30.lock).
`stellar contract build --locked --optimize=false` processes the SDK 30
contract spec without a separate optimization pass. Both Rust builds remap
the SDK source path embedded in a panic location and check their SHA-256
against the pins in [compare.py](compare.py). The original release, SDK 30
reference and Soro WASM all run on host 30.0.1 at protocol 30.

- [compare.py](compare.py) checks function exports and every decoded
  `contractspecv0` entry against the SDK 27 release, ignoring only the
  order of independent entries. The SDK 30 timing build omits six storage
  declarations. Its callable exports must still match.
  It compares raw host calls in the companion and 24 [sparse histories](sparse.json).
  Each history stores maker tick/quantity pairs, cancellation nonces and
  taker tick/quantity/start triples. Even histories rest asks, odd ones bids.
- The upstream test bodies run three times in a disposable SDK 30 workspace with
  the same property seed. Each run must pass the same 137 tests by name as the
  unmodified upstream crate, including the 13 that make no contract calls.
  The [observer](observer.rs) records SDK calls
  including deployment, results and errors, ordered events, authorization
  trees and ledger snapshots with TTLs. Failed calls must roll back. The
  deployment hash identifies different programs, so the comparison checks
  its code TTL separately. A read-only accessor in the test host supplies
  the recorded footprint for tests that rely on native-only key tracing.
  The original assertions include 32-word sweeps, 40-item replacements,
  four 128-slot partial fills and the fee and rent gates.

Each run prints a fresh evidence directory under `target/benchmarks/`.
The local comparison, native suite, observer runs and journal checks report
failures together. An incomplete run cannot pass. `pagebook-native.log`
records the upstream test names used to check the three observer logs.
`pagebook-rust.jsonl`, `pagebook-sdk30.jsonl` and `pagebook-soro.jsonl` record each
upstream invocation's side, WASM SHA-256, test name, ordinal, method, trace
digest and 16 costs. The observer hashes the bytes registered with the SDK.
The runner checks each row against its Rust release pin or the SHA-256 of
the freshly built protocol 30 Soro module.
`pagebook.csv` compares the three measurements by test and ordinal.
Soro must match both traces and stay within each Rust build's costs for
every metric. Each journal must match the pinned order of methods and trace
digests, even if all three builds agree. Both Rust cost histories must also
reproduce the independent replay at Soro `91738993`. The SHA-256 inputs
are compact, key-sorted JSON objects mapping each of the 124 tests that
call the contract to its ordered list of method names, `[method, digest]`
pairs or `[method, digest, metrics]` triples, respectively.

`pagebook-local.jsonl` retains every companion and sparse-history
deployment and method call in the [paired meter format](../../conformance/README.md).
Each call records the implementation hashes and both cost vectors in the
same metric order. The local meter builds its own Soro module, which must
match the CLI build used for upstream replay. The inventory binds both protocol
30 modules to the original protocol 27 release hash. `pagebook-local.log` contains
the run summary.
CI publishes the comparison in `pagebook-per-operation`.
The local runner installs instances manually;
deployment costs come from SDK registration. Each call must stay within its
Rust CPU, memory, disk and memory reads, writes, bytes, events, rent bumps,
ledger-bytes and fee estimates. The SDK's July 2026 rates model rent at
12,000 stroops/KB; upstream also checks persistent rent at the 1,000 floor
with mainnet TTLs. These are host estimates, excluding transaction envelope
size, network inclusion bids and RPC preparation.

The queue walk keeps a cursor in invocation-local WASM memory and writes
the final `Level` once. The [253-lot fill at depth 128](pagebook.test.soro#L339)
takes 1,987,120 metered instructions in Soro and 2,389,098 in the Rust SDK 30
build. Look for `place` at ordinal 134 of
`pagebook::depth::full_queue_and_generation_isolation` in `pagebook-local.jsonl`.
The measurements cover the recorded trading histories.
