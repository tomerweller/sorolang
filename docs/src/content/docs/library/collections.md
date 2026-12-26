---
title: Collection APIs
---

Collection updates return a value. Keep the result, or the update is lost. See [iteration examples](/language/collections/#iteration) for callback signatures.

## Vectors

| Signature | Result |
| --- | --- |
| `[x, y]` | Vector of elements of the same type |
| `[] as [T]` | Empty typed sequence |
| `interop::values(…) → [Any]` | Raw arguments, possibly heterogeneous or empty |
| `len([T]) → u32` | Number of elements |
| `get([T], u32) → T` | Element at an index |
| `get(Bytes, u32) → u32` | Byte at an index, trapping if out of range |
| `push([T], T) → [T]`, `prepend([T], T) → [T]` | Insert at end or beginning |
| `vec_set([T], u32, T) → [T]` | Replace the indexed element |
| `remove([T], u32) → [T]` | Delete one element, shifting the suffix left |
| `slice([T], u32, u32) → [T]` | Start inclusive, end exclusive |
| `contains([T], T) → bool` | Membership |
| `index_of([T], T) → u32?` | First matching index, absent on a miss |
| `fold([T], A, step) → A` | Apply `step(A, T, u32) → A` in order |
| `fold(Bytes, A, step) → A` | Apply `step(A, u32, u32) → A` to each byte and its zero-based index |
| `repeat(u32, A, step) → A` | Apply `step(A, u32) → A` the specified number of times |
| `buffered_range(u32, A, step) → A` | Allocate and fill a temporary vector of `u32` values from zero up to the exclusive bound, then apply `step(A, u32) → A` in order |
| `repeat_while(u32, A, keep, step) → A` | Apply `step(A, u32) → A` while `keep(A, u32) → bool` holds, up to the given limit |

Indices are zero-based. Invalid positions or slice bounds can trap.

## Maps

```soro
contract Scores {
    pub view fn score(id: u32) -> i128 {
        let scores = put([:] as [u32: i128], 7, 42i128)
        return scores[id] ?? 0i128
    }
}
test "lookup" {
    assert score(7) == 42i128
    assert score(8) == 0i128
}
```

| Signature | Result |
| --- | --- |
| `m[k] ?? fallback → V` | Evaluate the map and key once. Evaluate the fallback only when the key is absent. |
| `require m[k] else Missing → V` | Return the value or fail if the key is absent |
| `[:] as [K: V]` | Construct an empty typed map, for example `[:] as [Address: [Bytes]]` |
| `put(M, K, V) → M` | Insert or replace a key in the same map type |
| `contains(M, K) → bool` | Whether the map contains the key |
| `keys(M) → [K]` | Keys in host map order |
| `len(M) → u32` | Entry count |
| `erase([K: V], K) → [K: V]` | Remove a key, trapping if absent |

`M` stands for `[K: V]`. Maps can also appear inside other types, such as `[Symbol: String]?` and `[u32: [Address]]`.

For a map of optional values, a present `none` is a hit. To check both kinds of absence, use `(m[k] ?? none) ?? fallback`. To evaluate a default even on a hit, bind it first: `let fallback = compute()` followed by `m[k] ?? fallback`. Inside an expression, `(let fallback = compute(); m[k] ?? fallback)` limits the binding to the parentheses. Bindings run once, from left to right.

## Options and storage

| Signature | Result |
| --- | --- |
| `some(T) → T?` | Present value |
| `none as T?` | Absent value |
| `is_some(T?) → bool` | Presence test |
| `require value else trap → T` | Return the value or trap on absence. A declared error can replace `trap`. |
| `value ?? fallback → T` | Return the value or evaluate the fallback on absence |
| `exists location → bool` | Existence of a ledger entry |
| `read location → T?` | Optional storage read. For `Unit` or option values, use `exists` to check membership instead. |

For a storage location holding `T`, `read location ?? fallback` returns `T` and evaluates the fallback only if the entry is absent. Use `read location else Missing` to fail instead.

An option can hold any valid value type `T` except `Unit`, `Any` and another option. Absence uses the host's void value. For example, `none as [Bytes32]?` represents an absent vector, distinct from `some([] as [Bytes32])`.

## Tuples

| Example | Result |
| --- | --- |
| `(a, b)` | Positional values; write `(a,)` for a single element |
| `get(item, 0)` | Field at a literal position in a tuple or tuple struct |
