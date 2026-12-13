---
title: Testing contracts
description: Run Soro tests with the embedded Soroban host and inspect authorization, events, storage and failures.
---

`soro test` compiles your contract to WASM and runs it on a local Soroban host. Save this as `main.soro`, then run `soro test` in the same directory.

```soro
contract Register {
    error Empty = 1
    instance owner: Address
    instance count: u32 key 'Count'
    init(admin: Address) { owner = admin }

    pub fn add(n: u32) -> u32 {
        auth (require owner else trap)
        check n > 0 else Empty
        let next = (count ?? 0) + n
        count = next
        emit(topics: ['added'], data: next)
        return next
    }
}

test "records the signer and the new count" {
    let admin = address(1)
    init(admin)
    mock_auth()
    assert add(3) == 3
    assert auths() == vec(vec(admin, vec(self, 'add', vec(3), vec())))
    assert events() == vec(vec(self, vec('added'), 3))
    assert fails(add(0)) == error(1)
    assert read('Instance', 'Count') == 3
}
```

The test checks **who** was asked to authorize, **what** was published and **which value** survived the rejected call. Recording requests with `mock_auth()` does not verify a signature.

## Test discovery

Put tests after the contract or in `main.test.soro` beside `main.soro`. The CLI reads both, inline tests first. Always pass the contract path. Each test needs at least one `assert`. No tests, an unused mock or a failed assertion makes the command fail.

From the repository root, try:

```sh
soro test examples/tallies.soro
soro test examples/contract_b.soro
soro test examples/openzeppelin/fungible_pausable.soro
```

Each block gets a fresh host with an empty authorization list. Calls within a block share state. The first ordinary contract call deploys automatically with no arguments. Use `init(args…)` first if the constructor needs arguments. A companion file may start with `protocol 28` on its own first line to compile that suite and its dependencies for the older protocol. Otherwise the target is 30.

## Values and assertions

The runner evaluates test expressions separately from contract code. A helper name in a test can have a different meaning from the same name in a contract. Use `invoke_at(self, 'method', …)` after initialization to call a contract method whose name collides with a helper.

| Expression | Meaning inside a test |
| --- | --- |
| `address(2)`, `address("…")` | Deterministic contract address from a `u32` or a 32-byte hex string |
| `self`, `unit`, `true`, `false` | Current contract, void and Boolean values |
| `5`, `5u32`, `5u64`, `5i32`, `5i128` | Integer literals; use the exact argument type |
| `'topic'`, `"text"`, `hex("ff")` | Symbol, string and raw bytes |
| `xdr("…")`, `to_xdr(value)` | Decode a hex-encoded Soroban value or serialize a value to bytes |
| `vec(…)`, `tuple(…)`, `map('key', value, …)` | Structural values. Map arguments alternate keys and values; keys must be unique. |
| `get(items, i)`, `len(items)`, `unordered(items)` | Index, count or sort a vector for order-insensitive comparison |
| `fails(call(…))`, `error(n)` | Require a failure and inspect the error, or construct an expected contract error |
| `try_call('method', …)` | Return the host result or recoverable error for an already deployed target |

Use `let` for a local binding and `assert` for a Boolean condition. Compare values with `==` or `!=`. Ordering requires comparable values of the same kind. The test evaluator also supports `!`, short-circuit `||`, map field access and checked `u32` addition.

## Repeated inputs

```soro
contract Counter {
    instance n: u32
    pub fn next() -> u32 {
        let value = (n ?? 0) + 1
        n = value
        return value
    }
}
test "counts in order" {
    let expected = collect(4, i, i + 1)
    for i in 4 {
        assert next() == get(expected, i)
    }
}
```

`for i in n` uses zero-based indices and accepts 1–10,000 iterations. Each iteration starts with the outer bindings and retains host changes. Loops cannot nest. `collect(n, i, expression)` builds a vector of up to 10,000 values, including an empty one for zero. `sample_i128(seed, index)` generates a repeatable signed input from two `u32` values.

## Authorization and diagnostics

| Helper | Behavior |
| --- | --- |
| `mock_auth()` | Record requested authorizations without requiring credentials |
| `no_auth()` | Enforce an empty authorization list |
| `auth_entries(hex(…), …)` | Install encoded Soroban authorization entries for enforcement |
| `auths()` | Inspect authenticated address and invocation-tree pairs |
| `events()` | Read successful contract events as emitter, topic vector and data |
| `debug()` | Enable diagnostics before the call |
| `logs()` | Read log entries as emitter and log data |
| `diagnostic("text")` | Check whether any diagnostic contains the text |

Inspect authorization and event results immediately after the call of interest. See [signed delegation](https://github.com/tomerweller/sorolang/blob/main/examples/modular_account.test.soro) and [diagnostic logs](https://github.com/tomerweller/sorolang/blob/main/examples/logging.test.soro).

## Storage and ledger

Use `'Instance'`, `'Persistent'` or `'Temporary'` for `kind`. Supply the actual [ledger key](/language/storage/#keys-and-indices), including the symbol and indices for an indexed entry.

| Helper | Behavior |
| --- | --- |
| `store(kind, key, value)`, `erase(kind, key)` | Seed or remove an entry directly, bypassing contract logic |
| `has(kind, key)`, `read(kind, key)` | Check presence or read a value. A missing value reads as `unit`. |
| `entry_bytes(key)` | Encoded size of an existing persistent ledger entry |
| `ledger(sequence, timestamp)` | Set ledger number (`u32`) and Unix time (`u64`) |
| `ttl_limits(persistent, temporary, maximum)` | Set minimum lifetimes and the host maximum in ledgers |
| `ttl()`, `ttl(kind, key)` | Inspect remaining lifetime for the instance or a ledger entry |
| `resources(field)` | Last metered invocation’s `'write_entries'`, `'write_bytes'` or `'disk_read_bytes'` |
| `unlimited()` | Disable invocation resource limits on this host |
| `reset()` | Check pending mocks, replace the host and clear deployment state. Local bindings survive. |

## Multiple contracts and mocks

```soro
contract Reader {
    interface Feed { fn price(id: u32) -> u32 }
    pub fn quote(feed: Address) -> u32 { return call Feed(feed).price(7) }
}
test "uses the requested feed" {
    let feed = address(2)
    mock(feed, 'price', vec(7), 15)
    assert quote(feed) == 15
}
```

`mock(id, 'method', vec(args…), result)` queues an expected call. Calls to a given mock must match the queued order and arguments. A mock tests the caller, not the implementation of the other contract.

- `init_at(id, args…)` selects an address and installs the contract under test there. `target(id)` changes the current target without installing code.
- `deploy(id, "other.soro", args…)` compiles a dependency relative to the contract directory. Use `"self"` for another copy of the current WASM. `invoke_at(id, 'method', args…)` calls a deployed contract without switching targets.
- `wasm_hash("other.soro")` uploads a compiled dependency to the test host and returns its hash. `asset(bytes)` creates a Stellar asset contract from an XDR-encoded asset. An optional second argument supplies issuer flags.

## Test-only fixtures

Use a companion file to expose private helpers or replace selected definitions. Put `fixture` declarations **after** all tests. Select the fixture with `profile("name")` as the first step of a test. Other tests still run against the original contract.

For example, put this in `main.soro`:

```soro
contract Prices {
    view fn fee(n: u32) -> u32 { return n / 10 }
    pub view fn total(n: u32) -> u32 { return n + fee(n) }
}
```

Put this in `main.test.soro`:

```soro companion
test "fee rounds down" {
    profile("internal")
    assert fee(19) == 1
}
fixture internal {
    expose fee
}
```

Run `soro test main.soro`. `expose` is a line by itself. The extra export exists only in the fixture's test build. Verify public behavior against the unmodified contract as well.
