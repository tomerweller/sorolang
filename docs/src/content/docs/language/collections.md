---
title: Collections and iteration
---

```soro
contract Totals {
    view fn add(acc: u32, item: u32, index: u32) -> u32 {
        return acc + item
    }
    pub view fn sum(n: u32) -> u32 {
        let items = [1, 2]
        return fold(items.append(n), 0, add)
    }
}
test "sum" { assert sum(4) == 7 }
```

## Vectors and maps

`[T]` stores a sequence of like-typed elements. Indices start at zero. `[1, 2]` infers `[u32]`; write `let ids: [u32] = []` for an empty vector. Nested types such as `[[u32]]` are supported.

`[1, 2] ++ [3]` joins two vectors without flattening nested elements. Use `items.length`, `items[i]` and `item in items` for length, indexing and membership. `items.append(x)` adds an element to a copy and `items.with(i, x)` replaces one. Bytes support the same indexing, replacement and concatenation syntax.

`[K: V]` holds typed keys and values. Both can be named types, including a union key. `Unit` is not a valid map key or value. `let scores: [Symbol: u32] = [:]` starts empty. `scores.with('bob', 3)` returns an updated map. To persist changes, use `write slot = scores.with('bob', 3)`. For per-key ledger lifetimes use [indexed storage](/language/storage/) instead.

Invalid sequence indices trap. Use `key in scores` to check map membership. `scores[key] ?? fallback` evaluates the fallback only for a missing key. A map literal accepts up to 48 pairs; later pairs replace earlier values for the same key.

Membership evaluates each operand once, from left to right. In `item() in collection()`, `collection()` sees any writes made by `item()`. If `item()` fails, `collection()` never runs. To evaluate the collection first, bind it: `(let all = collection(); item() in all)`. The call `index_of(items(), item())` also evaluates the collection first.

## Options and tuples

`u32?` means a number or `none`. Use `some(3)` for a present value. `value ?? fallback` evaluates the fallback only on absence. Use `match` when each branch needs its own logic.

```soro
contract Defaults {
    pub view fn read(n: u32?) -> u32 {
        let scores = ['alice': 7]
        return n ?? (scores['bob'] ?? 0)
    }
    pub view fn empty() -> [u32: u32] { return [:] }
}
test "present and absent" {
    assert read(7) == 7
    assert read(none) == 0
    assert empty() == [:]
}
```

Return types, parameters and typed bindings supply context for `[]`, `[:]` and `none`. In other positions use `[] as [Address]`, `[:] as [Symbol: u32]` or `none as u32?`.

Where the expected type is `Any`, `unit` supplies a raw void value. This also works inside a collection, tuple or branch. For example, `let values: [Any] = [unit]` creates a vector with one raw void value. Without that annotation, `[unit]` has type `[Unit]`.

`('USD', 5i128)` constructs a `(Symbol, i128)`. Tuples take 1–12 elements; `(x,)` is a one-element tuple. Use a literal index for access: `(7, true)[1]` returns `true`. At dynamic call boundaries, `interop::values(...)` builds a heterogeneous `[Any]`.

## Iteration

Use `fold` when the input is a collection, `repeat` for a known count and `repeat_while` for a bounded search. Keep the changing values in the accumulator. For example, [Pagebook](https://github.com/tomerweller/sorolang/blob/main/examples/pagebook/pagebook.soro) walks a price level with `repeat_while`, then uses `fold` to apply each requested trade. In tests, use `for i in n` to drive a sequence of host calls.

`fold(vector, initial, step)` calls `step(accumulator, item, index)` in order. `repeat(count, initial, step)` calls `step(accumulator, index)` with `u32` indices from zero up to but excluding `count`. Pass the function name without parentheses. The result type must match the accumulator. Zero iterations return the initial value.

`fold`, `repeat`, `repeat_while` and `buffered_range` use the step's first parameter to type the initial value. For example, `repeat(n, 0, step)` starts with `0i128` when `step` takes an `i128` accumulator. An explicit suffix still fixes the literal's type. `fold` also uses the step's second parameter to type vector items. That makes `[]` and `[:]` unambiguous even when the input is empty.

```soro
contract Positions {
    view fn adjust(out: [u128], amount: u128, i: u32) -> [u128] {
        return out.append(amount + i as u128)
    }
    pub view fn adjusted(v: [u128]) -> [u128] {
        return fold(v, [], adjust)
    }
}
test "adjust by index" {
    assert adjusted([]) == []
    assert adjusted([2u128, 5u128]) == [2u128, 6u128]
}
```

Use `repeat_while(limit, initial, keep, step)` to stop early. Before each step, `keep(accumulator, index)` returns a `bool`. The first `false` returns the current accumulator. At the limit neither callback runs, even when the limit is zero. Both callbacks contribute to the function's effects.

```soro
contract Search {
    view fn keep(n: u32, i: u32) -> bool { return n < 10 }
    view fn double(n: u32, i: u32) -> u32 { return n * 2 }
    pub view fn first(limit: u32) -> u32 {
        return repeat_while(limit, 1, keep, double)
    }
}
test "stop at the bound or the first power at least ten" {
    assert first(2) == 4
    assert first(100) == 16
}
```

```soro
contract Powers {
    view fn twice(acc: u32, i: u32) -> u32 { return acc * 2 }
    pub view fn power(n: u32) -> u32 { return repeat(n, 1, twice) }
}
test "powers" {
    assert power(0) == 1
    assert power(3) == 8
}
```

Iteration consumes host budget. Bound caller-selected counts and input lengths. For side effects use `unit` as the initial accumulator and return `unit` after each step. See the [collection API](/library/collections/).
