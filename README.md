# Soro

A small, statically typed language for writing Stellar smart contracts. Soro targets Soroban WebAssembly directly. Rust is the compiler implementation language, not an intermediate output.

```soro
contract Tallies {
    persistent totals[Address]: u32 key 'Counter'

    pub fn increment(user: Address, value: u32) -> u32 {
        auth user
        let next = (totals[user] ?? 0) + value
        totals[user] = next
        return next
    }
}
```

This compiles today. The **M8 prototype** targets protocol 30 and is experimental. It has not been audited for production use.

See [correctness evidence and review scope](correctness/README.md) for the generated differential suites, signed authorization tests, mutation results and Lean proof boundaries.

## Try it

Build the CLI with stable Rust. The resulting executable embeds the host for local tests; compiling contracts requires no separate WASM toolchain.

```sh
cargo build --release --locked
export PATH="$PWD/target/release:$PATH"
soro new demo
soro test demo/main.soro
soro build demo/main.soro
soro analyze examples/harbor.soro
```

`soro build` writes a sibling `.wasm` file. `check`, `build`, `fmt`, `test`, `analyze` and `emit-lean` default to `main.soro`. `fmt` reindents source and checks bytecode equivalence before writing. `test` runs top-level blocks like the following on isolated, fresh hosts; calls inside one block share state.

```soro
test "increments persist" {
    assert increment() == 1
    assert increment() == 2
}
```

`soro test` also loads a sibling `*.test.soro` file. [Native Soro tests](conformance/README.md#native-soro-tests) can deploy multiple contracts, install signed authorizations, advance the ledger, inspect storage and check events. Run `cargo test --locked --test upstream` to execute the imported cases without downloading upstream projects.

## Results

All 16 paired scenarios ran on the official host against pinned Rust reference WASM. Soro produced smaller modules in **19 of 19** comparisons (median reduction **53.5%**). Across 19 metered operations median modeled CPU was **81.0%** of Rust. See [measurements](conformance/RESULTS.md) and [reproduction instructions](conformance/README.md) for scope.

The upstream SDK test replay tracks [Stellar examples](conformance/stellar-tests.txt) and [OpenZeppelin examples](conformance/oz-tests.txt) by crate and test name. `PENDING` marks unported examples.

The [counter](examples/counter.soro) compiled from source was [deployed to testnet](https://stellar.expert/explorer/testnet/tx/5b294069b3ee22682767acccbc056bcf8257819bce154369d7c66c3484f7fa4a). Two successive calls returned [1](https://stellar.expert/explorer/testnet/tx/d752424dfe08b572ac9f1b75299c83f8624564a9f491ba79dc5723c0a58fb025) and [2](https://stellar.expert/explorer/testnet/tx/13ea2fad60769e8c095f6b9597ec29817b80034c66f9bb244aaf332d1d7dd7f4).

## Where to look

- [Language proposal and source comparisons](reports/Designing%20Soro%20for%20Stellar.md)
- [Compiler plan and acceptance criteria](PLAN.md)
- [Implemented examples](examples): [per-user counter](examples/tallies.soro), [atomic swap](examples/swap.soro), [token](examples/token.soro), [pausable token](examples/harbor.soro), [liquidity pool](examples/liquidity_pool.soro)
- [Writing specifications in Lean 4](spec/verification.md): keep `NAME.spec.lean` beside `NAME.soro` and `NAME.test.soro`. See [Tallies](examples/tallies.spec.lean) and [OpenZeppelin's pausable token](examples/openzeppelin/fungible_pausable.spec.lean). `python3 lean/check.py` discovers and checks the proofs.

The [Blend V2 examples](examples/blend) include a lending pool, factory and backstop with release-WASM differential tests. Soro supports `//` line comments and nested `/* block comments */`.

The proposal includes future syntax. The examples are the executable reference. `match` supports fieldless enums and payload unions. An arm can bind all fields (`Custom(label, code) => code`) or ignore them by naming only the case. Bindings are local to the arm. See [the country policies](stdlib/oz_countries.soro) for nested matches. Tuple structs support construction and literal field indices (`get(entry, 0)`). Numeric enum variants use qualified names such as `RoyalCard.King`.

[Voting checkpoints](stdlib/oz_votes.soro) use checked `u128` arithmetic. `as_u128(amount)` converts a nonnegative `i128` and traps on negative input. Transfers in one ledger replace the latest checkpoint; historical queries use a bounded binary search.

The [account factory](examples/openzeppelin/account_factory.soro) groups signer keys with `empty_map::<Address,Vec<Bytes>>()`. `keys(map)` returns keys in host order. `deployed_address(salt)` predicts the address for a `Bytes32` salt and the current contract as deployer.

Construct union values with a qualified variant name and its typed payload, for example `TransferKind.Standard` or `TransferKind.Delegated(spender)` in the [RWA token](examples/openzeppelin/rwa_token.soro).

The [WebAuthn verifier](examples/openzeppelin/webauthn_verifier.soro) deserializes XDR with `from_xdr(bytes)` and checks the resulting `Val` before accessing fields. `verify_secp256r1(key, digest, signature)` verifies a 32-byte digest with an uncompressed 65-byte public key and a 64-byte signature.

`Map<K,V>` accepts named key and value types. See the [weighted multisig policy](examples/openzeppelin/weighted_threshold_policy.soro) for `keys`, `lookup`, and `put` with union keys. The [spending limit policy](examples/openzeppelin/spending_limit_policy.soro) uses `is_i128` to check a raw argument before decoding and `slice` to remove an expired vector prefix. Both import the schema-only `OzAccountTypes` module, which needs no initialization or operation policy.

The [NFT module](stdlib/oz_nft.soro) shares transfers, approvals, and metadata across four collections. [Consecutive minting](examples/openzeppelin/nft_consecutive.soro) stores range endpoints in 3,200-token buckets. Its `u32` bitmap operations use `bit_and`, `bit_or`, `leading_zeros`, and `shift_right` (counts of 32 or more trap).

Current limits include `try call` for void receipts and selected scalar results, bundled modules (`Pause`, `Fungible`, `OzFungible`, `OzAccess`, `OzCountries`, `OzOwnable`, `OzTokenBinder`, `OzAccountTypes`, `OzNft`, `OzVotes`, `OzGovernor`), `Ordered` specialization for `u32` and `i128`, and partial validation of nested data at the ABI boundary. Read-only analysis is conservative. The Lean emitter models typed IR with explicit host assumptions; proofs about that model do not certify WASM.

Constructorless upgrades can reuse an initialized module with `module roles = OzAccess(existing)`. The compiler still requires an operation policy. The OpenZeppelin modules preserve SDK storage keys; see [the token migration](examples/openzeppelin/upgradeable_v2.soro) for moving legacy supply without overwriting intervening mints.

## Try the backend proof (M0)

With stable Rust installed:

```sh
cargo test --locked
cargo run --locked --example answer
```

The example writes `answer.wasm` (125 bytes, protocol 30) directly from a constant, without a source parser. It exports `answer() -> u32`. The tests decode its XDR signature and execute generated contracts returning 42, zero and `u32::MAX` on `soroban-env-host` 30.0.1. The [testnet invocation](https://stellar.expert/explorer/testnet/tx/ac18950c1e887c42145a51d6bb252d5e8845aed2317263208f610c82dc4d55df) returned `42`.

Inspect the artifact with `wasm-tools` 1.264.0 and Stellar CLI 30.0.1:

```sh
wasm-tools validate answer.wasm
stellar contract info interface --wasm answer.wasm
```

Experimental. No production release yet.
