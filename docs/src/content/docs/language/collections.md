---
title: Collections and iteration
---

```soro
contract Totals {
    view fn add(acc: u32, item: u32, index: u32) -> u32 {
        return acc + item
    }
    pub view fn sum(n: u32) -> u32 {
        let items = vec(1, 2)
        return fold(push(items, n), 0, add)
    }
}
test "sum" { assert sum(4) == 7 }
```

## Vectors and maps

`Vec<T>` stores a sequence of like-typed elements. Indices start at zero. `vec(1, 2)` infers `Vec<u32>`; use `empty_vec::<u32>()` for an empty vector. A second vector level such as `Vec<Vec<u32>>` is allowed in type declarations.

Use `concat(left, right)` to join vectors of the same element type. For example, `concat(vec(1, 2), vec(3))` returns `vec(1, 2, 3)`. It preserves both inputs and does not flatten nested vectors.

`Map<K,V>` holds typed keys and values. Both can be named types, including a union key. `Unit` is not a valid map key or value. `put(m, k, v)` returns an updated map; it does not mutate `m`. To persist changes, use `write slot = put(m, k, v)`. For per-key ledger lifetimes use [indexed storage](/language/storage/) instead.

Use `get(bytes, i)` for a byte index. Invalid sequence indices trap; `lookup(map, key, fallback)` instead supplies a value for an absent key.

## Options and tuples

`some(3)` and `none::<u32>()` have type `Option<u32>`. Check `is_some` before `unwrap`, which traps on absence. An optional value from storage is distinct from the storage location itself.

```soro
contract Defaults {
    pub view fn read(n: Option<u32>) -> u32 {
        return match n { Some(value) => value, None => 0 }
    }
    pub view fn empty() -> Map<u32, u32> { return empty_map() }
}
test "present and absent" {
    assert read(7) == 7
    assert read(unit) == 0
    assert empty() == env::map()
}
```

When a declared return type or parameter fixes the type, `none()`, `empty_vec()` and `empty_map()` can omit their type arguments. For an untyped local, supply them explicitly: `let scores = empty_map::<u32,u32>()`.

`tuple('USD', 5i128)` constructs a `Tuple<Symbol, i128>`. Both `tuple(...)` and `Tuple<...>` take 1–12 elements, including when a local variable's type is inferred. Use a literal index for access: `get(tuple(7, true), 1)` returns `true`. For a variable number of heterogeneous host values, use `values(...)` to build a `Vec<Val>`.

## Iteration

Use `fold` when the input is a collection, `repeat` for a known count and `repeat_while` for a bounded search. Keep the changing values in the accumulator. For example, [Pagebook](https://github.com/tomerweller/sorolang/blob/main/examples/pagebook/pagebook.soro) walks a price level with `repeat_while`, then uses `fold` to apply each requested trade. In tests, use `for i in n` to drive a sequence of host calls.

`fold(vector, initial, step)` calls `step(accumulator, item, index)` in order. `repeat(count, initial, step)` calls `step(accumulator, index)` with `u32` indices from zero up to but excluding `count`. Pass the function name without parentheses. The result type must match the accumulator. Zero iterations return the initial value.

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
