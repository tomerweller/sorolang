---
title: Order books and automated market makers
---

## PageBook

The [PageBook example](https://github.com/tomerweller/sorolang/tree/main/examples/pagebook)
matches limit orders by price and then by position in a queue. A taker can
call `quote_place` to get a starting tick and the ledger keys for a proposed
trade. `place` pays the taker immediately. Makers call `settle` to receive
proceeds and reclaim any unfilled escrow, even while trading is paused.

Run `soro test examples/pagebook/pagebook.soro` for trades against Stellar
asset contracts, including a two-market route that spends the first leg's
proceeds on the second leg.

## Automated market makers

The Soroswap and Aquarius examples use source fragments to share pool math,
token accounting and permissions. These fragments depend on declarations in
their parent contracts. Start with a complete contract in `examples/soroswap`
or `examples/aquarius` when building or running tests.

## Soroswap

The library and router use the same quote functions with different error
codes. Both derive a pair ID from the factory and the XDR of the sorted tokens.

```soro api=soroswap/quotes
```

Factory failures use codes 201–206. The quote library uses 301–306;
the router reports its own quote errors as 510–515.

```soro api=soroswap/factory_errors
```

```soro api=soroswap/library_errors
```

The pair and the example token use these balances. The Aquarius share token
uses the same token interface with additional reward callbacks.

```soro api=soroswap/balances
```

```soro api=soroswap/token
```

## Aquarius

The owner and emergency administrator have independent transfer deadlines.
Pools upgrade the share token together with the pool; the other upgradeable
contracts use the single-code upgrade methods.

```soro api=aquarius/ownership
```

```soro api=aquarius/lifecycle
```

```soro api=aquarius/upgrade
```

```soro api=aquarius/roles
```

The constant-product and stable pools share settlement and reward accounting.
They store reward per share in pages of 100 blocks. Higher levels aggregate
complete pages so a user can claim across many blocks without reading each one.
Stable pools use Newton iterations to solve for the invariant and a missing
reserve. The solver uses checked `u256` products and estimates, stops at a
difference of at most one unit and narrows the result to `u128`. The paired
tests include a deposit and quotes with 10²⁴ units of each token.

```soro api=aquarius/pool
```

```soro api=aquarius/stable_math
```

The pool and router publish the same reward records. Pool reward data tracks
the last update and total claims; each user's record tracks their share.

```soro api=aquarius/reward_types
```

```soro api=aquarius/rewards
```

The router passes trades to registered pools and allocates reward rates
according to votes and measured liquidity.

```soro api=aquarius/routes
```

```soro api=aquarius/distribution
```
