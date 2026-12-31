---
title: Test reference
---

See [Testing contracts](/testing/) for worked examples and verification profiles.

## Test discovery

Put tests after the contract or in `main.test.soro` beside `main.soro`. Always pass the contract path. Both `soro test` and `soro verify` require a complete contract and complete inline tests in `main.soro`. Put fixtures in the companion file. Tests run in source order, inline tests first.

The companion must resolve to a regular file inside the contract directory or one of its subdirectories. Test titles cannot contain raw control characters.

Each test needs at least one `assert`. `soro test` reports failures across the suite and counts each passing test block once, including parameterized tests. It fails if there are no tests, a mock goes unused or an assertion fails. `soro verify` can run generated calls even without test blocks.

From the repository root, try:

```sh
soro test examples/tallies/tallies.soro
soro test examples/soroban-examples/cross_contract/contract_b.soro
soro test examples/openzeppelin/fungible_pausable/fungible_pausable.soro
```

Each block gets a fresh host with an empty authorization list. Calls within a block share state. The first ordinary contract call deploys automatically with no arguments. Use `helper:init` first if the constructor needs arguments.

The host uses a separate shadow budget to collect observations. If that budget runs out during an upload or invocation, the runner fails the test because observations may be incomplete. `fails` and `try_call` can still inspect a contract’s own budget rejection.

## Values and assertions

Use `assert submit(101) fails TooHigh` to require an exact contract error. A qualified name such as `Limits.TooHigh` or a numeric code works too. `try submit(101)` returns the value or error for further inspection. Both `try` and `fails` check direct calls against declared public methods. To test a method outside that interface, use `try_call('method', 101)` or `fails(invoke_at(self, 'method', 101))`.

Call test helpers directly. If the contract exports a method or declares an event, record or tuple struct with the same name, the contract wins: `unordered()` calls the contract and `env::unordered(values)` sorts test values. Construct declared data just as in the contract, for example `Entry(amount: 5, status: Status.Open)`. Refer to declared errors by name with `error(Paused)` or by code with `error(1)`.

| Expression | Meaning inside a test |
| --- | --- |
| `helper:address` | Deterministic contract address from a `u32` (`address(2)`), or a validated Stellar account (`G…`) or contract (`C…`) StrKey (`address("…")`) |
| `helper:account` | Deterministic Ed25519 account (`G…`) address from a `u32` |
| `helper:muxed_address` | Muxed or unmuxed address from a validated `G…`, `C…`, `M…` or `W…` StrKey, or from an unmuxed address and a `u64` ID. |
| `self`, `unit`, `true`, `false` | Current contract, void and Boolean values |
| `5`, `0x5u32`, `5u64`, `-5i32`, `5i64`, `5i128`, `5u128`, `5u256`, `-5i256` | Integer literals; use the exact argument type |
| `'topic'`, `"text"`, `helper:hex` | Symbol, string and raw bytes |
| `helper:xdr`, `helper:to_xdr` | Decode a hex-encoded Soroban value or serialize a test value to bytes. In contract code use `interop::from_xdr` and `interop::to_xdr`. |
| `[a, b]`, `(a, b)`, `['key': value]` | Vector, tuple and map literals. In a map the last value for a repeated key wins. |
| `helper:same_value` | Compare exact host representations, including integer tags. `same_value(1, 1u64)` is false. |
| `items[i]`, `items.length` | Index or count a collection, as in contract code. In tests a missing map key gives `unit`. |
| `helper:unordered` | Sort a vector for order-insensitive comparison |
| `helper:fails`, `helper:error` | Require a failure and inspect the error, or construct an expected contract error |
| `helper:try_call` | Invoke the target by symbol and return the host result or error. Like a direct call, this deploys the target with no constructor arguments if needed. The host rejects direct calls to `__constructor`, including through `invoke_at`; use `init` for deployment. Tests can inspect a budget rejection and check rollback on a subsequent call. The runner retains the exhausted invocation's measured costs and applies the same limits to the next call. |

Use `let` for a local binding and `assert` for a Boolean condition. Tests can reference contract integer constants. Optional types check host values, including collection elements: `let ids: [u32] = [1, 2]`. Only calls returning unit can stand alone. Use `_ = count()` to deliberately discard a result. A bare comparison is an error.

For a record with a field named `length`, `row.length` reads that field. For a map, `row.length` counts entries and `row['length']` reads the key. Give a record a type when it comes from raw XDR or `invoke_at` on another contract, for example `let row: Item = ['length': 99]`.

Named record, tuple and union constructors check each field before the
contract runs. For an `i128` field, write `Row(amount: 5i128)`. To test
how a contract rejects malformed input, pass a raw map such as
`['amount': 5]` or a raw vector for a tuple or union.

Compare values with `==` or `!=`. Numeric operands must have the same width
and signedness. This check applies to shared positions in tuples and vectors,
compared map keys and values under the same key. For example,
`('a', 5u64) != ('b', 5)` reports a type mismatch. Different union variants,
events with different emitters, topic counts or prefixes, and authorizations for
different contracts or methods can have unrelated payloads. Use `same_value`
to test for an exact host representation. Ordering requires comparable values
of the same kind. The test evaluator also supports `!`, short-circuit `&&`
and `||`, `if` expressions, map field access and checked arithmetic on
matching integer types at all four widths.

Use the same integer suffix for vector membership, map membership and map
lookup. For example, `5u64 in [5u64]` succeeds; `5 in [5u64]` reports a
type mismatch because `5` defaults to `u32`. A declared element or key
type applies to the entire lookup, including tuple and record fields,
even for empty collections and optional values. Numeric enums
use the `u32` tag. `unordered`, `++`, `.with` and `.append` preserve declared
collection types and check new entries. An update to a record, tuple or union
must still match its declaration. Two typed vectors must have the
same element type for `++`. For a mixed fixture, use an untyped literal;
the runner looks for an exact match among entries with the requested tag.

Raw XDR preserves the encoded order, even for a malformed map. A typed map
or record requires unique keys in ascending order. Map literals and `.with`
sort the keys and keep the last value supplied for a repeated key.

For example, run this companion against [Tallies](/tallies/). The first call sets up state; the second checks the total. The last assertion checks that the host returned a different integer tag from `5u64`.

```soro companion=tallies/tallies.soro
test "a tally is a u32" {
    let user = address(1)
    mock auth
    _ = increment(user, 2)
    let count: u32 = increment(user, 3)
    assert count == 5
    assert !same_value(count, 5u64)
}
```

## Parameterized tests

Put typed parameters after the title, as in `test "independent" (a: Address, b: Address)`. Only parameterized tests accept `assume`. Put all assumptions at the start of the block, outside loops. A false assumption discards one attempt; a false assertion fails the test. See [generated inputs and discard counts](/testing/#turn-an-example-into-a-property).

## Repeated inputs

```soro
contract Counter {
    instance n: u32
    pub fn next() -> u32 {
        let value = (read n ?? 0) + 1
        write n = value
        return value
    }
}
test "counts in order" {
    let expected = collect(4, i, i + 1)
    for i in 4 {
        assert next() == expected[i]
    }
}
```

`for i in n` uses zero-based indices and accepts 1–10,000 iterations. Each iteration starts with the outer bindings and retains host changes. Loops cannot nest. `helper:collect` builds a vector of up to 10,000 values, including an empty one for zero. `helper:sample_i128` generates a repeatable signed input from two `u32` values.

## Authorization and diagnostics

Use `mock auth` to record requests or `deny auth` to require credentials with an empty authorization list. `assert auths == [alice authorizes self.increment(alice, 5)]` checks the entire ordered list, including an empty child list. Append `with children` to specify the child invocation vector. For a declared event, `assert events == [IncrementEvent(5)]` checks the emitter, topics and encoded data, including the format in the event declaration. See [the executable example](/testing/#start-with-an-example).

| Helper | Behavior |
| --- | --- |
| `mock auth` | Record requested authorizations without requiring credentials |
| `deny auth` | Enforce an empty authorization list |
| `helper:auth_entries` | Install encoded Soroban authorization entries for enforcement |
| `auths` | Inspect authenticated address and invocation-tree pairs |
| `events` | Read successful contract events as emitter, topic vector and data |
| `helper:event` | Construct one expected event from its emitter, topic vector and data |
| `helper:auth` | Construct one expected principal and invocation pair. An optional final vector holds ordered child invocation trees; it defaults to an empty vector. |
| `helper:debug` | Enable diagnostics before the call |
| `helper:logs` | Read log entries as emitter and log data |
| `helper:diagnostic` | Check whether any diagnostic contains the text |

`logs()` and `diagnostic()` describe the last invocation, including a failed call. Uploading code with `wasm_hash` preserves these observations. `reset()` and a rejected duplicate deployment at a custom address clear them. See [signed delegation](https://github.com/tomerweller/sorolang/blob/main/examples/soroban-examples/modular_account/modular_account.test.soro) and [diagnostic logs](https://github.com/tomerweller/sorolang/blob/main/examples/soroban-examples/logging/logging.test.soro).

Saved observations keep nested record and union types for the contract
under test. The runner uses the implementation that executed the call,
including during an upgrade. It recognizes a declared event by its emitter,
topic prefix and topic count, and a full authorization by its target, method
and arguments. Ambiguous events, custom argument lists and observations
from other implementations retain their wire values.

## Storage and ledger

Use a declared storage name to avoid encoding keys by hand. After deployment, `setup count = 4` and `setup totals[alice] = 7` seed storage without calling the contract. The runner checks index and value types. Use `helper:inspect` for a singleton and `totals[alice]` for indexed storage. A test parameter or local binding named `totals` takes precedence in `totals[alice]` while it is in scope. If the contract exports `inspect`, read the singleton with `env::inspect(count)`. For example:

```soro companion=tallies/tallies.soro
test "increment an existing tally" {
    let alice = address(1)
    init()
    mock auth
    setup totals[alice] = 7
    assert increment(alice, 2) == 9
    assert totals[alice] == 9
}
```

For a declared storage entry, `totals[alice] ?? 0` and `inspect(count) ?? 0`
use the fallback only when the key is absent. If the entry contains `none`,
the test sees `unit` and skips the fallback.

`ledger(sequence: 100, timestamp: 500u64)` sets both ledger fields. The lower-level helpers below also work for keys outside the contract schema.

Use `'Instance'`, `'Persistent'` or `'Temporary'` for `kind`. Supply the actual [ledger key](/language/storage/#keys-and-indices), including the symbol and indices for an indexed entry.

| Helper | Behavior |
| --- | --- |
| `helper:store`, `helper:erase` | Seed or remove an entry directly, bypassing contract logic |
| `helper:has`, `helper:read` | Check presence or read a value. A missing value reads as `unit`. |
| `helper:entry_bytes` | Encoded size of an existing persistent ledger entry |
| `helper:ledger` | Set ledger number (`u32`) and Unix time (`u64`) |
| `helper:ttl_limits` | Set minimum lifetimes and the host maximum in ledgers |
| `helper:ttl` | Inspect remaining lifetime for the instance or a ledger entry |
| `helper:observed` | Inspect a field of the last recorded invocation. A `reset` or a duplicate deployment at a custom address clears the observation. |
| `helper:resources` | Last metered invocation’s `'write_entries'`, `'write_bytes'` or `'disk_read_bytes'`. A `reset` or a duplicate deployment at a custom address clears the measurement. |
| `helper:unlimited` | Disable invocation resource limits on this host |
| `helper:reset` | Check pending mocks, replace the host and clear deployment state. Local bindings survive. |

`observed` reads the same snapshots as `verify --reference`, without accessing or restoring ledger entries. Use these field symbols:

- `'storage'` and `'before'` return contract data after and before the call, including child contracts. Each row in ledger key order is `[address, durability, key, value, live_until]`. Instance data uses the Soroban contract instance key and value, with the target's WASM hash zeroed. Deleted entries and expired temporary entries have no row. A stored `unit` still has a row.
- `'code'` and `'before_code'` return `[hash, live_until]` rows after and before the call. The original WASM uses `unit` as its key, followed by other hashes in order. `live_until` is the absolute ledger number or `unit` if absent.
- `'upgrade'` returns the replacement WASM hash as bytes or `unit` if unchanged. `'deployment'` and `'success'` return Booleans.

After `ledger` advances past an entry's lifetime, the recording host can restore persistent data, instances or code even on a failed call. The snapshots show the original and restored lifetimes. The runner accepts only restoration to the ledger minimum backed by metered disk reads. Writes, deletions, other lifetime changes and committed events still fail the rollback check. Paired benchmarks require identical snapshots on failure.

## Multiple contracts and mocks

```soro
contract Reader {
    interface Feed { fn price(id: u32) -> u32 }
    pub fn quote(feed: Address) -> u32 { return call Feed(feed).price(7) }
}
test "uses the requested feed" {
    let feed = address(2)
    mock call Feed(feed).price(7) => 15
    assert quote(feed) == 15
}
test "rejects a Boolean response" {
    let feed = address(2)
    adversary(feed, 'malformed')
    assert fails(quote(feed)) != unit
}
```

`helper:mock` queues an expected call. Calls to a given mock must match the queued order and arguments, including calls from a deployed dependency's constructor. A mismatch or a response the host cannot represent fails the test at the invocation even if `fails`, `try_call` or the contract catches the error. To test how a caller handles rejection, queue a matching call that returns an error.

- `helper:init_at` installs the contract under test at a contract (`C…`) address and selects it on success. A failed installation leaves the previous target selected. `helper:target` changes the current target without installing code. Contract-only helpers (`target`, `init_at`, `deploy`, `mock`, `adversary`, `invoke_at`, and interface `call`/`mock call`) reject account and muxed addresses.
- A direct method call installs the contract under test only if the selected address is empty. You can register a mock or adversary before or after selecting its address. The first registration requires an empty address, including when the existing instance is archived. Further `mock` calls at the same mock append expectations to its queue.
- `helper:deploy` compiles a dependency relative to the contract directory. Use `"self"` for another copy of the current WASM. If the contract exports `deploy`, call the test helper as `env::deploy`. [Deployment in contract code](/library/builtins/#invocations-and-lifecycle) uses `host::deploy` with an uploaded WASM hash.
- `init`, `init_at` and `deploy` reject an occupied address with `Storage/ExistingValue`. At a custom address the runner detects the duplicate before upload. `fails` can inspect the error, but there is no invocation trace or resource measurement for that attempt. Paired benchmarks reject such attempts.
- `helper:invoke_at` calls a deployed contract without switching targets.
- `helper:adversary` installs a dependency that returns unit without effects (`'noop'`), returns contract error 1 (`'reject'`), traps (`'trap'`) or returns false (`'malformed'`). Choose a response that violates your interface: false is valid for a Boolean result.
- `helper:wasm_hash` uploads a compiled dependency to the test host and returns its hash. Use `helper:asset` to create a Stellar asset contract from an XDR-encoded asset or from a 1–12 character ASCII alphanumeric code and `G…` issuer StrKey (`asset("USDC", "G…", flags)`), optionally with issuer flags.

## Test-only fixtures

Use a companion file to expose private helpers or replace selected definitions. Put `fixture` declarations before or after tests. Select one with `test "name" with fixture_name { ... }`. Other tests still run against the original contract.

For example, put this in `main.soro`:

```soro
contract Prices {
    view fn fee(n: u32) -> u32 { return n / 10 }
    pub view fn total(n: u32) -> u32 { return n + fee(n) }
}
```

Put this in `main.test.soro`:

```soro companion
test "fee rounds down" with internal {
    assert fee(19) == 1
}
fixture internal {
    expose fee
}
```

Run `soro test main.soro`. `expose` is a line by itself. The extra export exists only in the fixture's test build. Verify public behavior against the unmodified contract as well.
