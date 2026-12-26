# Swap with numbered errors

[Swap](swap.soro) publishes `TooLittleB = 1` and `TooLittleA = 2` when
an offer falls below the other party’s minimum. Clients can distinguish
these errors. The [proof lock](swap.spec.lock) covers this version.

[AtomicSwap](../soroban-examples/atomic_swap/sdk_swap.soro) matches the Stellar SDK example. If either
offer falls below the other party’s minimum, the call traps before
authorization. The benchmark, upstream replay and both multiswap tests use
this implementation. Multiswap accepts a market address from its caller;
the tests deploy AtomicSwap at that address and check each fill’s code hash.

Both use the same [settlement code](../../packages/exchange/settle.soro).
The successful trade and costs of numbered Swap are compared separately
against Stellar. From the repository root, run:

```sh
soro test examples/soroban-examples/atomic_swap/sdk_swap.soro
soro test examples/swap/swap.soro
cargo test --locked -p soro-conformance --lib numbered_swap_cannot_supply_sibling_fills
# Requires the pinned Stellar replay artifacts.
SORO_STRICT_PARITY=1 cargo test --locked -p soro-conformance --lib paired_sdk_sibling -- --ignored --nocapture
```
