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

With Rust's `wasm32v1-none` target installed, build the pinned upstream
workspace and run the repository's paired host meter:

```sh
git clone https://github.com/tomerweller/pagebook target/pagebook-rust
git -C target/pagebook-rust checkout --detach 557bdd1e2fb4ba24f40bae23e083f2c5acf53da0
cargo test --locked --manifest-path target/pagebook-rust/Cargo.toml -p pagebook --lib
cargo build --locked --manifest-path target/pagebook-rust/Cargo.toml -p pagebook \
  --release --target wasm32v1-none --target-dir target/pagebook-wasm
python3 examples/pagebook/compare.py target/pagebook-wasm/wasm32v1-none/release/pagebook.wasm
```

The [comparison](compare.py) runs the same ten scenarios against both
WASMs, comparing calls, outcomes (including errors), authorization, events
and storage snapshots with TTLs. They cover market validation and SAC
authorization, both sides of the book, sparse bitmap frontiers, a 128-slot
queue, partial fills, generation reuse, pause, failed transfers, route and
batch rollback, and conservation after settlement and fee collection.
They adapt selected upstream cases, not the entire Rust suite.

The 17 function signatures including construction, public argument and
result types, and numeric errors match. Contract metadata differs: Soro
describes the five events explicitly; Rust publishes them dynamically
and also lists six storage-only records in its spec. The Soro contract
stores the same maps and 256-byte bitmaps. The quote and execution paths
share a walker; `quote_place` runs it with writes and events disabled.

Resource costs differ. For example, the 253-lot partial fill at depth 128
used about 8.4 million modeled CPU instructions versus 2.9 million for the
Rust release WASM on the protocol-30 host. The comparison reports higher
CPU counts as regressions separately from behavioral mismatches. It does
not reproduce upstream rent and resource gates, transaction preparation,
or testnet workloads.
