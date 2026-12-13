---
title: Contracts and functions
---

```soro example=math/math.soro
```

`sum` is callable from outside the contract. `double` is a private helper. Arguments are positional and must match the declared types. Local calls do not create a cross-contract invocation.

## Declarations

- `init(parameters) { … }` runs at deployment as `__constructor`. It cannot return a value or be called as a regular function.
- `fn name(parameters) { … }` is private. Add `pub` for an ABI entry point. The expanded contract needs at least one public function.
- `-> T` requires a final `return expression` of type `T`. Statements after a return are rejected. A standalone function call must return void.
- Use at most 32 parameters. `memory` and names starting with `__` are reserved, except for the [account hook](/language/auth/#custom-accounts).

## Conditional statements

Use `if` to run statements conditionally. The `else` block is optional. Bindings
stay inside their branch. Keep the final `return` outside the branches; an
`if` expression that produces a value still needs both alternatives.

```soro
contract Score {
    instance best: u32
    pub fn submit(n: u32) -> u32 {
        if n > (best ?? 0) { best = n }
        return best ?? 0
    }
}
test "record only improvements" {
    assert submit(4) == 4
    assert submit(3) == 4
}
```

## Views

`view` permits reads, failures and traps. The compiler checks effects through local helpers, including iteration callbacks. Writes, deletions, TTL extensions, events, logs, authorization and external calls are forbidden even when a remote method only reads state. Inspect effects with `soro analyze`.

A view can only call local helpers declared `view`:

```soro compile_fail view cannot call a non-view function
contract Incorrect {
    instance n: u32
    fn store() { n = 1 }
    pub view fn read() { store() }
}
```

## Ordered helpers

A private function can declare one type parameter constrained by `Ordered`. The compiler creates both `u32` and `i128` versions, so the body must work for both. Specify the type at the call site.

```soro
contract Limit {
    view fn min<T: Ordered>(a: T, b: T) -> T {
        return if a < b { a } else { b }
    }
    pub view fn cap(n: u32) -> u32 { return min::<u32>(n, 10) }
}
test "cap" { assert cap(15) == 10 }
```

Calls must form an acyclic graph. Direct and mutual recursion are rejected.
