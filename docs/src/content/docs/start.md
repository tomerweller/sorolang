---
title: Your first contract
---

Build and test a Soroban counter with [stable Rust and Cargo](https://www.rust-lang.org/tools/install). The CLI includes the local host and emits WASM directly.

```sh
git clone https://github.com/tomerweller/sorolang.git
cd sorolang
cargo build --release --locked
export PATH="$PWD/target/release:$PATH"
```

## Run the counter

Run the remaining commands from `sorolang/`. In a new shell, repeat the `export` from that directory.

```sh
soro new demo
soro check demo/main.soro
soro test demo/main.soro
soro build demo/main.soro
```

Expect `1 tests passed` and `demo/main.wasm`. The scaffold puts the contract and test in `demo/main.soro`:

```soro template
```

`instance` selects instance storage. `read count ?? 0` returns zero for the missing key. Each call writes the new count and requests a TTL extension. Calls in one test share state; each test gets a fresh host.

Try removing `assert` from `assert increment() == 1`. Rerun `soro test demo/main.soro`: the runner reports `unused test expression` because a comparison alone checks nothing. Restore `assert` to check the result, or write `_ = increment()` to make the call and deliberately ignore its return value.

Next: [store a tally per address and test authorization](/tallies/), or deploy the counter below.

## Deploy to testnet

Install the [Stellar CLI](https://developers.stellar.org/docs/tools/cli) and check the network protocol before deployment. Soro targets protocol 30 by default. For a protocol 28 host, rebuild with `soro build demo/main.soro --protocol 28`. See [build targets](/cli/#build).

Create a funded testnet identity and deploy the counter:

```sh
stellar keys generate soro-demo --network testnet --fund
stellar contract deploy --wasm demo/main.wasm --source soro-demo --network testnet
```

Set `CONTRACT_ID` to the returned ID and invoke `increment` twice:

```sh
export CONTRACT_ID='REPLACE_WITH_CONTRACT_ID'
stellar contract invoke --id "$CONTRACT_ID" --source soro-demo --network testnet -- increment
stellar contract invoke --id "$CONTRACT_ID" --source soro-demo --network testnet -- increment
```

On a fresh deployment, expect `1`, then `2`.
