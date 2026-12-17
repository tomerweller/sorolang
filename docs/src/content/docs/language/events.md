---
title: Events and errors
---

```soro example=soroban-examples/events/events.soro
```

## Emit an event

`private event` checks and emits the same topics and data as `event` but omits the schema from the contract spec. The emitted event is still publicly visible.

Declare an `event` to include its schema in the WASM contract spec. The compiler checks the number and types of arguments to `emit`. The fixed symbols in parentheses come first in the topic list. Supply up to two, or use `()` for none. Then declare any `topic` fields before the data fields.

```soro
contract Scores {
    /// A player's score changed.
    event ScoreChanged('score') {
        topic player: Address,
        score: u32
    }

    /** Publish the latest score. */
    entry update(player: Address, score: u32) {
        auth player
        emit ScoreChanged(player, score)
    }
}
```

Here the topics are `['score', player]` and the data is a map keyed by the symbol `'score'`. Like the Rust SDK, event maps omit fields whose value is void, including absent options. To change the data format, add `vec` after the parentheses for a vector in declaration order, or `single` for one value (void if there are no data fields). The `IncrementEvent` above publishes the count directly.

Use `emit(topics: [topic, …], data: value)` for raw events without a spec entry. Omit `data` to emit an empty map: `emit(topics: ['paused'])`. `log("message", value)` is a diagnostic. Neither logging nor emitting events is allowed in a view.

## Document the contract interface

Write `///` lines or a `/** … */` block before a public function, constructor, parameter, exported type, field, variant, error or event. Each description can contain up to 1,024 UTF-8 bytes. Ordinary `//` and `/* … */` comments stay in the source.

Inspect the embedded `contractspecv0` entries with the Stellar CLI:

```sh
soro build examples/soroban-examples/events/events.soro
stellar contract info interface --wasm examples/soroban-examples/events/events.wasm --output json
```

## Reject an invocation

To document the error enum itself, put a `///` comment before `errors { Missing = 2, Paused = 1 }`. The block preserves the declared case order in the spec. A comment on a case documents that case.

Use `errors AccessError { AccessDenied = 102, InvalidRequest = 103 }` to publish a separate error enum named `AccessError`. An unnamed block declares `Error`. When modules contribute different cases to `Error`, the compiler publishes their union in alphabetical order. A single block retains its declared order.

Two named enums can use the same case name for different numbers. In that case, qualify the name in `check`, `require`, `fail`, policy guards and `error`. A short name such as `AccessDenied` works when it identifies one code, including when separate blocks publish the same name and number. The default `Error` enum cannot give a shared name a different number. Different case names cannot share a number.

```soro
contract Router {
    errors RouterError { PoolNotFound = 301 }
    errors PoolError { PoolNotFound = 404 }
    entry route() { check false else RouterError.PoolNotFound }
    entry get_pool() -> u32 { return fail PoolError.PoolNotFound }
}
test "missing pool" {
    assert route() fails 301
    assert get_pool() fails PoolError.PoolNotFound
}
```

### Publishing fallible methods

Use `throws` after the return type to publish an SDK `Result` signature.
For a method with no return value, put `throws` after the parameters.

```soro
contract Limits {
    errors LimitError { TooHigh = 17 }
    view double(n: u32) -> u32 throws LimitError {
        check n < 10 else TooHigh
        return n * 2
    }
    entry accept(n: u32) throws LimitError {
        check n < 10 else TooHigh
    }
}
```

Clients see `Result<u32, LimitError>` and `Result<(), LimitError>`. Success
returns the value directly (or `Void` for `accept`). A rejected call raises
contract error 17 and rolls back. The annotation does not wrap values or
convert traps into contract errors. The compiler checks that named failures
in the method and its local callees belong to the declared group. Use
`throws Error` for the default contract error group. `throws HostError`
instead publishes Soroban's built-in `Error` type, which is not restricted to
a named set of contract error codes.

Omitting the return type with `throws` publishes a `Void` success type.
For an existing contract that publishes an empty tuple instead, write
`entry accept() throws LimitError abi tuple { … }`. Both return the same value at runtime. Account
`__check_auth` methods also support these fallible signatures.
For a fallible constructor, `init(owner: Address) throws HostError`
publishes a `Result` with a `Void` success type. Constructors cannot return
a value. A named error group is checked just as it is on public methods.

```soro
contract Registry {
    entry accept() -> Unit throws HostError {
        return unit
    }
}
```

Some SDK methods publish one error enum in `Result` but also raise contract
errors from another enum through `panic_with_error!`. List those additional
cases explicitly, for example `throws Policy panics(Token.Missing, Token.Invalid)`.
The compiler checks the list against named failures in the method and its
local callees. Missing, unused and duplicate codes are rejected. Only `Policy`
appears in the `Result` signature. Both forms of failure raise a contract
error on the host; callers cannot distinguish their origin from the code alone.

```soro example=soroban-examples/errors/errors.soro
```

`errors { LimitReached = 1 }` assigns a contract error a `u32` code. Modules can share the same name and code. If named groups declare `Inner.Denied = 301` and `Outer.Denied = 404`, qualify each use: `Denied` alone is ambiguous. `trap` is reserved. The sixth increment fails before the write. Failed invocations do not commit their ledger changes.

| Form | Failure condition |
| --- | --- |
| `check condition else LimitReached` | The Boolean expression is false |
| `require field else Missing` | The requested storage entry is absent |
| `check condition else trap` | Explicit trap without a contract error code |
| `check condition else "invalid"` | Trap with a message rather than a named ABI error |
| `fail LimitReached` | Reject immediately when this expression is selected |
| `fail trap` | Trap immediately when this expression is selected |
| `fail "invalid"` | Log a diagnostic and trap when this expression is selected |

`require` is an expression. `check` is a statement. Both take a declared error, `trap` or a diagnostic string after `else`. Parenthesize a required read before accessing a field: `(require config else Missing).limit`. Use a named error for conditions a client should distinguish. Traps can also arise from arithmetic or bad decoding. See [recoverable calls](/language/calls/#recoverable-calls).
