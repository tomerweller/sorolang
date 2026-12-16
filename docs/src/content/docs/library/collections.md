---
title: Collection APIs
---

Collection updates return a value. Keep the result, or the update is lost. See [iteration examples](/language/collections/#iteration) for callback signatures.

## Vectors

| Signature | Result |
| --- | --- |
| `vec(T, …) → Vec<T>` | One or more elements of the same type |
| `empty_vec::<T>() → Vec<T>` | Empty typed sequence |
| `values(…) → Vec<Val>` | Raw arguments, possibly heterogeneous or empty |
| `len(Vec<T>) → u32` | Number of elements |
| `get(Vec<T>, u32) → T` | Element at an index |
| `get(Bytes, u32) → u32` | Byte at an index, trapping if out of range |
| `push(Vec<T>, T)`, `prepend(Vec<T>, T) → Vec<T>` | Insert at end or beginning |
| `vec_set(Vec<T>, u32, T) → Vec<T>` | Replace the indexed element |
| `remove(Vec<T>, u32) → Vec<T>` | Delete one element, shifting the suffix left |
| `slice(Vec<T>, u32, u32) → Vec<T>` | Start inclusive, end exclusive |
| `contains(Vec<T>, T) → bool` | Membership |
| `index_of(Vec<T>, T) → Option<u32>` | First matching index, absent on a miss |
| `fold(Vec<T>, A, step) → A` | Apply `step(A, T, u32) → A` in order |
| `fold(Bytes, A, step) → A` | Apply `step(A, u32, u32) → A` to each byte and its zero-based index |
| `repeat(u32, A, step) → A` | Apply `step(A, u32) → A` the specified number of times |
| `buffered_range(u32, A, step) → A` | Allocate and fill a temporary vector of `u32` values from zero up to the exclusive bound, then apply `step(A, u32) → A` in order |
| `repeat_while(u32, A, keep, step) → A` | Apply `step(A, u32) → A` while `keep(A, u32) → bool` holds, up to the given limit |

Indices are zero-based. Invalid positions or slice bounds can trap. `empty_vec::<T>()` accepts the same element types as `Vec<T>`.

## Maps

```soro
contract Scores {
    pub view fn score(id: u32) -> i128 {
        let scores = put(empty_map::<u32,i128>(), 7, 42i128)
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
| `empty_map::<K,V>() → Map<K,V>` | Construct an empty typed map, for example `empty_map::<Address,Vec<Bytes>>()` |
| `put(M, K, V) → M` | Insert or replace a key in the same map type |
| `keys(M) → Vec<K>` | Keys in host map order |
| `len(M) → u32` | Entry count |
| `erase(Map<K,V>, K) → Map<K,V>` | Remove a key, trapping if absent |

`M` stands for `Map<K,V>`. Maps can also appear inside other types, such as `Option<Map<Symbol,String>>` and `Map<u32,Vec<Address>>`.

## Options and storage

| Signature | Result |
| --- | --- |
| `some(T) → Option<T>` | Present value |
| `none::<T>() → Option<T>` | Absent value |
| `is_some(Option<T>) → bool` | Presence test |
| `unwrap(Option<T>) → T` | Value, trapping on absence |
| `present(location) → bool` | Existence of a ledger entry |
| `optional(location) → Option<T>` | Optional storage read. For `Unit` or option values, use `present` to check membership instead. |
| `read_or(location, fallback) → T` | Read a stored value, evaluating the fallback only on absence |

`some(value)` and `none::<T>()` accept any valid value type `T` except `Unit`, `Val` and another `Option`. Absence uses the host's void value. For example, `none::<Vec<Bytes32>>()` represents an absent vector, distinct from `some(empty_vec::<Bytes32>())`.

## Tuples

| Signature | Result |
| --- | --- |
| `tuple(A, B, …) → Tuple<A,B,…>` | Positional values |
| `get(item, 0)` | Field at a literal position in a tuple or tuple struct |
