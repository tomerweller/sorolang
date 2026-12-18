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
        return lookup(scores, id, 0i128)
    }
}
test "lookup" {
    assert score(7) == 42i128
    assert score(8) == 0i128
}
```

| Signature | Result |
| --- | --- |
| `lookup(M, K, V) → V` | Read the key or use the supplied default; arguments, including the default, are evaluated first |
| `[:] as [K: V]` | Construct an empty typed map, for example `[:] as [Address: [Bytes]]` |
| `put(M, K, V) → M` | Insert or replace a key in the same map type |
| `keys(M) → [K]` | Keys in host map order |
| `len(M) → u32` | Entry count |
| `erase([K: V], K) → [K: V]` | Remove a key, trapping if absent |

`M` stands for `[K: V]`. Maps can also appear inside other types, such as `[Symbol: String]?` and `[u32: [Address]]`.

## Options and storage

| Signature | Result |
| --- | --- |
| `some(T) → T?` | Present value |
| `none as T?` | Absent value |
| `is_some(T?) → bool` | Presence test |
| `unwrap(T?) → T` | Value, trapping on absence |
| `present(location) → bool` | Existence of a ledger entry |
| `optional(location) → T?` | Optional storage read. For `Unit` or option values, use `present` to check membership instead. |
| `read_or(location, fallback) → T` | Read a stored value, evaluating the fallback only on absence |

An option can hold any valid value type `T` except `Unit`, `Any` and another option. Absence uses the host's void value. For example, `none as [Bytes32]?` represents an absent vector, distinct from `some([] as [Bytes32])`.

## Tuples

| Example | Result |
| --- | --- |
| `(a, b)` | Positional values; write `(a,)` for a single element |
| `get(item, 0)` | Field at a literal position in a tuple or tuple struct |
