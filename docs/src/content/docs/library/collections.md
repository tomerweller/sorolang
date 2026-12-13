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
| `push(Vec<T>, T)`, `prepend(Vec<T>, T) → Vec<T>` | Insert at end or beginning |
| `vec_set(Vec<T>, u32, T) → Vec<T>` | Replace the indexed element |
| `remove(Vec<T>, u32) → Vec<T>` | Delete one element, shifting the suffix left |
| `slice(Vec<T>, u32, u32) → Vec<T>` | Start inclusive, end exclusive |
| `contains(Vec<T>, T) → bool` | Membership |
| `index_of(Vec<T>, T) → Option<u32>` | First matching index, absent on a miss |
| `fold(Vec<T>, A, step) → A` | Apply `step(A, T, u32) → A` in order |
| `fold(Bytes, A, step) → A` | Apply `step(A, u32, u32) → A` to each byte and its zero-based index |
| `repeat(u32, A, step) → A` | Apply `step(A, u32) → A` the specified number of times |

Indices are zero-based. Invalid positions or slice bounds can trap. `empty_vec` supports `Address`, `u32`, `i128`, `Val`, `String`, `Symbol`, `u256`, `Bytes`, fixed bytes, maps, records and tuple structs.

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

Existing code can mix these aliases with generic types without a conversion:

| Generic type | Alias | Constructor shorthand |
| --- | --- | --- |
| `Map<Address,i128>` | `AmountMap` | `empty_map()` |
| `Map<u32,i128>` | `IndexMap` | `empty_indices()` |
| `Map<u32,u64>` | `WeightMap` | `empty_weights()` |
| `Map<u32,Vec<Address>>` | `AddressListMap` | `empty_address_lists()` |
| `Map<u32,bool>` | `BoolMap` | — |
| `Map<Symbol,String>` | `StringMap` | — |

## Options and storage

| Signature | Result |
| --- | --- |
| `some(T) → Option<T>` | Present value |
| `none::<T>() → Option<T>` | Absent value |
| `is_some(Option<T>) → bool` | Presence test |
| `unwrap(Option<T>) → T` | Value, trapping on absence |
| `present(location) → bool` | Existence of a ledger entry |
| `optional(location) → Option<T>` | Optional storage read |

The explicit `some` and `none` constructors support `Address`, `u32`, `i128`, `Symbol`, `String`, `bool`, named records, fixed bytes and single-level vectors of valid elements. For example, `none::<Vec<Bytes32>>()` represents an absent vector, distinct from `some(empty_vec::<Bytes32>())`. Other operations can produce additional option types.

## Tuples

| Signature | Result |
| --- | --- |
| `tuple(A, B, …) → Tuple<A,B,…>` | Positional values |
| `get(item, 0)` | Field at a literal position in a named tuple struct |
| `pair(i128, i128) → Pair` | Two amounts |
| `pair(Address, i128) → AddressAmount` | An address and amount |
| `amount(AddressAmount) → i128` | Second field |
