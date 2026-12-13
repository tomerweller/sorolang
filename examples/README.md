# Soro contracts

Run these commands from the repository root after the [quickstart](../README.md#quickstart):

```sh
soro check examples/counter.soro
soro test examples/counter.soro
soro build examples/counter.soro
```

`check` validates the contract, `test` runs its local suite, and `build` writes
`examples/counter.wasm`. Pass the contract path, not the companion
[`counter.test.soro`](counter.test.soro). A contract without inline tests or
a companion can still be built and used by another contract.
For properties beyond a fixed set of inputs, put a `name.spec.lean` proof
beside the source, as in [Tallies](tallies.spec.lean). Run `python3 lean/check.py`
with [Lean installed](../lean/README.md#run-the-checks) to discover and check proofs.

## Choose a starting point

| Question | Read | What to look for |
| --- | --- | --- |
| Where does state live? | [Counter](counter.soro), [TTL](ttl.soro) | Missing values, keys, lifetime extension |
| Who can change it? | [Tallies](tallies.soro), [tests](tallies.test.soro) | Per-address totals and the recorded authorization tree |
| What does a client receive? | [Events](events.soro), [errors](errors.soro), [records](records.soro) | Topics, public error codes and typed fields |
| How do contracts call each other? | [Caller](contract_b.soro), [callee](contract_a.soro), [nested authorization](deep_contract_auth/) | Typed interfaces and delegated authority |
| How do I test failed calls? | [Reproducible inputs](fuzzing.test.soro), [multiswap](atomic_multiswap.soro) | Test helpers versus the contract’s `try call` |
| How do I compose a token? | [Token](token.soro), [Harbor](harbor.soro), [source packages](../packages/) | Storage, operation policies and exports |
| What happens during an upgrade? | [Original](old_contract.soro), [replacement](new_contract.soro), [test](old_contract.test.soro) | Code upload, replacement and storage migration |
| How do I check a proof? | [Groth16 verifiers](groth16/), [Privacy Pools](privacy_pools.soro) | Curve selection, field encoding and proof inputs |

For larger applications, see [OpenZeppelin ports](openzeppelin/) and
[Blend lending contracts](blend/). The benchmark uses
[`reference_token.soro`](reference_token.soro) to match the Rust ledger layout;
[`token.soro`](token.soro) links to the [local Fungible source](../packages/soro/fungible.soro)
and also tracks supply. Edit the package file to change both.

## Add a contract

Keep relative dependencies beside the contract. Put repository tests in
`name.test.soro` rather than inline so `cargo test --locked --test upstream`
discovers them. Run one suite with `soro test examples/name.soro`.
`cargo test --locked --test examples`
compiles each non-test source twice, validates the WASM and compares bytes.
For imported cases, see the [test inventories](../conformance/README.md#native-soro-tests).
[`answer.rs`](answer.rs) is a Rust example of the low-level emitter; run it
with `cargo run --locked --example answer`.
