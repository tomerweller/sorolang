# Atomic swap

[AtomicSwap](sdk_swap.soro) matches the Stellar SDK example. If either
offer falls below the other party’s minimum, the call traps before
authorization. The benchmark, upstream replay and both multiswap tests use
this implementation. Multiswap accepts a market address from its caller;
the tests deploy AtomicSwap at that address and check each fill’s code hash.

[Swap](swap.soro) is an extended example. It publishes `TooLittleB = 1`
and `TooLittleA = 2` instead of trapping on those price checks. Clients can
distinguish these errors, so the two contracts are not interchangeable.
Both use the same [settlement code](../../packages/exchange/settle.soro).

The [proof lock](swap.spec.lock) belongs to numbered Swap. Its successful
trade and costs are compared separately against Stellar. Run both examples
and the deployment identity checks with:

```sh
soro test examples/swap/sdk_swap.soro
soro test examples/swap/swap.soro
cargo test --locked --lib numbered_swap_cannot_supply_sibling_fills
# Requires the pinned Stellar replay artifacts.
SORO_STRICT_PARITY=1 cargo test --locked --lib paired_sdk_sibling -- --ignored --nocapture
```
