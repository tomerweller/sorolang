---
title: Events and errors
---

```soro example=events.soro
```

## Emit an event

`emit(topics: [topic, …], data: value)` publishes an ordered list of topics and one data value. Consumers can filter by the topics. Keep their order and types stable. Use a record or `tuple(...)` for multiple data fields. `log("message", value)` is a diagnostic, not a contract event. Neither operation belongs in a view.

## Reject an invocation

```soro example=errors.soro
```

`error LimitReached = 1` assigns a contract error a `u32` code. Names and codes must each be unique across the expanded contract. The sixth increment fails before the write. Failed invocations do not commit their ledger changes.

| Form | Failure condition |
| --- | --- |
| `check condition else LimitReached` | The Boolean expression is false |
| `require field else Missing` | The requested storage entry is absent |
| `check condition else trap` | Explicit trap without a contract error code |
| `check condition else "invalid"` | Trap with a message rather than a named ABI error |

`require` is an expression and takes an error name or `trap`. `check` is a statement. Use a named error for conditions a client should distinguish. Traps can also arise from arithmetic or bad decoding. See [recoverable calls](/language/calls/#recoverable-calls).
