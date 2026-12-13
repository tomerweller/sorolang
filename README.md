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

This is proposed syntax. The goal is to remove environment plumbing while keeping authorization, ledger lifetime, writes and external calls visible.

- [Language proposal and source comparisons](reports/Designing%20Soro%20for%20Stellar.md)
- [Compiler plan and acceptance criteria](PLAN.md)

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
