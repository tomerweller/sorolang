# Stellar Soroban examples in Soro

These contracts and tests adapt
[`stellar/soroban-examples` at `53536cff84f45f2a436f00afd3a9e7eb208cc783`](https://github.com/stellar/soroban-examples/tree/53536cff84f45f2a436f00afd3a9e7eb208cc783)
([Apache 2.0](../../docs/public/soroban-examples-LICENSE.txt)).
From the repository root, pass the contract to `soro test` to run its
adjacent `.test.soro` suite:

```sh
soro test examples/soroban-examples/counter/counter.soro
soro test examples/soroban-examples/atomic_multiswap/atomic_multiswap.soro
```

## Finding a port

The [test inventory](../../conformance/stellar-tests.txt) maps 42 upstream
crates to 35 directories. The first column names the Rust crate, the second
gives the Soro path relative to `examples/`, and the third gives the test
count or marks a dependency. See [upstream replay](../../conformance/README.md#replaying-upstream-tests)
for how these cases run against the pinned Rust tests.

Most directories use the upstream name in snake case, such as
[`mint_lock`](mint_lock/) for `mint-lock`. Related crates share a directory:

| Upstream | Soro |
| --- | --- |
| `increment`, `increment_with_fuzz` | [Counter](counter/counter.soro) |
| `cross_contract/*`, `workspace/*` | [Caller and callee](cross_contract/) |
| `deployer/*`, `upgradeable_contract/*` | [Deployer and child](deployer/), [old and new contracts](upgrade/) |
| `groth16_verifier/contracts/*` | [BLS12-381 and BN254 verifiers](groth16/) |
| `token` | [Reference token](reference_token/), distinct from the [standalone token](../token/) |

Local variants stay beside the port they illustrate, including
[triangular arithmetic](alloc/triangular.soro) and the
[three separate authorization roles](deep_contract_auth/).

## Which swap?

[AtomicSwap](atomic_swap/sdk_swap.soro) traps on an insufficient offer.
The comparison, upstream replay and [multiswap tests](atomic_multiswap/atomic_multiswap.test.soro)
use this implementation. [Numbered Swap](../swap/) returns distinct contract
errors and has its own proof lock. Both use the same
[settlement code](../../packages/exchange/settle.soro).
