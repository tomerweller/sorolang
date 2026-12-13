---
title: Your first contract
---

From a checkout of Soro, build the CLI with stable Rust and Cargo. The executable embeds the local test host. No separate WebAssembly toolchain is needed.

```sh
cargo build --release --locked
export PATH="$PWD/target/release:$PATH"
soro new demo
cd demo
```

## Run the counter

The scaffold writes `main.soro` with this contract and a test. `count` starts absent. The first call reads zero, stores one and asks the host to extend the instance lifetime.

```soro example=counter.soro
```

```sh
soro check
soro test
soro build
```

Expect `1 tests passed` and a `main.wasm` next to the source. The tests run locally; building does not submit a transaction.

## Write a test

Try replacing the whole file with this version. Run `soro test` again. The second block starts with a fresh contract, while calls inside the first share storage.

```soro
contract Counter {
    instance count: u32
    pub fn add(n: u32) -> u32 {
        let next = (count ?? 0) + n
        count = next
        return next
    }
}
test "accumulates" {
    assert add(2) == 2
    assert add(3) == 5
}
test "fresh instance" {
    assert add(1) == 1
}
```

The runner accepts `assert function(literals) == literal` after the contract. Use `u32`, `i128` or `bool` literals and zero-argument deployment. For signatures, constructor arguments, events or multiple contracts use SDK integration tests, as in `tests/conformance.rs`.

These tests check three calls. To make a claim about **every** starting state or input, see [Formal verification with Lean](/verification/). Lean is optional for building, testing and deploying contracts.

## Deploy to testnet

With the [Stellar CLI](https://developers.stellar.org/docs/tools/cli) installed, use a funded testnet identity. To create a new one named `soro-demo` and deploy the current file:

```sh
stellar keys generate soro-demo --network testnet --fund
soro build
stellar contract deploy --wasm main.wasm --source soro-demo --network testnet
```

The network must support the target protocol. See [build targets](/cli/#build). Copy the returned contract ID into `CONTRACT_ID`, then invoke the **replacement** contract twice:

```sh
export CONTRACT_ID='REPLACE_WITH_CONTRACT_ID'
stellar contract invoke --id "$CONTRACT_ID" --source soro-demo --network testnet -- add --n 2
```

On a new deployment the results should be `2`, then `4`. The original scaffold instead exposes `increment` without arguments.
