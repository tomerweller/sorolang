# Soro contracts

The [Soroban examples](soroban-examples/) are Soro ports of Stellar's Rust
contracts. Start with [Counter](soroban-examples/counter/counter.soro) for
shared state or [Tallies](tallies/) for per-user state and authorization.

Run these commands from the repository root after the [quickstart](../README.md#quickstart):

```sh
soro check examples/soroban-examples/counter/counter.soro
soro test examples/soroban-examples/counter/counter.soro
soro build examples/soroban-examples/counter/counter.soro
```

`check` validates the contract, `test` runs its local suite, and `build` writes
`examples/soroban-examples/counter/counter.wasm`. Pass the contract path, not the companion
[`counter.test.soro`](soroban-examples/counter/counter.test.soro). A contract without inline tests or
a companion can still be built and used by another contract.
For properties beyond a fixed set of inputs, add a `spec { ... }` block inside
the contract or lock inferred guarantees with `soro verify --lock` (see
[Tallies](tallies/tallies.spec.lock) and
[PausableToken](openzeppelin/fungible_pausable/fungible_pausable.spec.lock)).

## Exchanges

[AtomicSwap](soroban-examples/atomic_swap/sdk_swap.soro) follows Stellar's
price checks. [Swap](swap/) shows how to return numbered errors instead.

[PageBook](pagebook/) is a central limit order book. Start with its
[tests](pagebook/pagebook.test.soro) to see how to quote a trade, cross FIFO
queues, settle makers and route between markets using Stellar asset contracts.

The [Soroswap router](soroswap/router.soro) uses a factory to create pairs
and route trades. The [Aquarius router](aquarius/liquidity_pool_router.soro)
supports constant-product and stable pools, liquidity calculations and rewards.
See the [comparison instructions](../conformance/README.md#soroswap-and-aquarius)
for the Rust reference builds and coverage limits.

The examples, tests and shared fragments in `packages/soroswap` and
`packages/aquarius` adapt [Soroswap Core](https://github.com/soroswap/core/tree/2adfed2e30cdc37a9d783509be3f89c84b7a1186)
and the [Aquarius 1.5.0 audit snapshot](https://github.com/PositiveSecurity/aquarius-cantina-fv/tree/bd6edf6a5015f392d5d43d65b78b32af5f7583d8)
from Rust to Soro. Both sources carry the same [Apache 2.0 license](../docs/public/soroban-examples-LICENSE.txt).

## Choose a starting point

| Question | Read | What to look for |
| --- | --- | --- |
| Where does state live? | [Counter](soroban-examples/counter/counter.soro), [TTL](soroban-examples/ttl/ttl.soro) | Missing values, keys, lifetime extension |
| Who can change it? | [Tallies](tallies/tallies.soro), [tests](tallies/tallies.test.soro) | Per-address totals and the recorded authorization tree |
| What does a client receive? | [Events](soroban-examples/events/events.soro), [errors](soroban-examples/errors/errors.soro), [records](records/records.soro) | Topics, public error codes and typed fields |
| How do contracts call each other? | [Caller](soroban-examples/cross_contract/contract_b.soro), [callee](soroban-examples/cross_contract/contract_a.soro), [nested authorization](soroban-examples/deep_contract_auth/) | Typed interfaces and delegated authority |
| How do I test failed calls? | [Reproducible inputs](soroban-examples/fuzzing/fuzzing.test.soro), [multiswap](soroban-examples/atomic_multiswap/atomic_multiswap.soro) | Test helpers versus the contract’s `try call` |
| How do I compose a token? | [Token](token/token.soro), [Harbor](harbor/harbor.soro), [source packages](../packages/) | Storage, operation policies and exports |
| How do I combine several modules? | [Composition guide](../docs/src/content/docs/composition.md), [voting token](composition/governance.soro), [capped token](composition/capped.soro) | Choosing which methods to wrap, forward or keep internal |
| What happens during an upgrade? | [Original](soroban-examples/upgrade/old_contract.soro), [replacement](soroban-examples/upgrade/new_contract.soro), [test](soroban-examples/upgrade/old_contract.test.soro) | Code upload, replacement and storage migration |
| How do I check a proof? | [Groth16 verifiers](soroban-examples/groth16/), [Privacy Pools](soroban-examples/privacy_pools/privacy_pools.soro) | Curve selection, field encoding and proof inputs |
| How do I publish prices or vote on proposals? | [Reflector](reflector/), [Governor](governor/) | Oracle updates, vote snapshots and [Rust comparisons](../conformance/README.md#reflector-and-soroban-governor) |

For larger applications, see [OpenZeppelin ports](openzeppelin/) and
[Blend lending contracts](blend/). The benchmark uses
[`reference_token.soro`](soroban-examples/reference_token/reference_token.soro) to match the Rust ledger layout;
[Token](token/token.soro) also tracks supply. It shares [the SEP-41 implementation](../packages/soro/token.soro)
with the [Fungible module](../packages/soro/fungible.soro) used by [Harbor](harbor/harbor.soro).
Each declares its own ledger keys.

## Add a contract

Give each example a directory. Keep contracts that demonstrate one workflow
together, as in [cross-contract calls](soroban-examples/cross_contract/) and [upgrades](soroban-examples/upgrade/).
For a port, link to the pinned upstream source in a `// Upstream:` comment
in the contract and its test file. Put repository tests in
`name.test.soro` rather than inline so `cargo test --locked --test upstream`
discovers them. Run one suite with `soro test examples/name/name.soro`.
`cargo test --locked --test examples`
compiles each non-test source twice, validates the WASM and compares bytes.
For imported cases, see the [test inventories](../conformance/README.md#native-soro-tests).
[`answer.rs`](answer.rs) is a Rust example of the low-level emitter; run it
with `cargo run --locked --example answer`.
