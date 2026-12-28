---
title: Records, enums and unions
---

```soro example=records/records.soro
```

## Records and tuple structs

`record`, `pub enum` and `pub union` include types in the contract spec
even when only storage uses them. Clients can decode ledger keys and values
without a contract getter. Types referenced by a public type, signature or
event declaration enter the spec automatically. Publishing a type adds no
callable methods and does not change its encoding. Use `struct` for a
record that needs no explicit publication. Both forms accept named fields
or positional fields such as `record Price(Symbol, i128)`.

```soro
contract Registry {
    struct Entry { owner: Address }
    pub union Key { Current, Saved(Entry) }
    pub enum Status: u32 { Pending = 1, Active = 2 }
    persistent states[k: Key]: Status key ['states', k]
    pub view fn ready() -> bool { return exists states[Key.Current] }
}
```

The compiler can keep a struct in WASM memory when none of its values leave the contract's own functions. Add `local` to require this: `local struct` makes any other use a compile error. It suits temporary named records such as a loop cursor. Each immutable value stays in memory until the invocation ends. Each construction uses eight bytes per field; bound the number of iterations accordingly. A local record can contain 1–32 fields. Private helpers, `if` and `match` expressions can return it, and loops can use it as an accumulator. It cannot be stored, serialized, compared, put in a container, emitted or passed through a public or external signature. Convert the fields to a regular record to publish a result.

`Entry(amount: amount, status: Status.Open)` names each field in declaration order. `entry.status` reads a field by name. To replace fields on a local record, use `Entry(status: Status.Closed, ..entry)`. The base must be a local of the same type. Override expressions run once in declaration order. A tuple struct instead has numbered positions: `item[0]` requires an in-range literal index.

```soro
contract Prices {
    struct Price(Symbol, i128)
    pub view fn amount(n: i128) -> i128 {
        let price = Price('USD', n)
        return price[1]
    }
}
test "second field" { assert amount(7i128) == 7i128 }
```

## Matching

Fieldless enums use qualified values like `Status.Open` and unqualified arms like `Open => 1`. A `union` case may carry a payload supplied by a caller. Bind every field in order, or use `Case(..)` to explicitly ignore the entire payload.

```soro
contract Quotes {
    union Quote { Fixed(i128), Tagged(Symbol, i128), Missing }
    pub view fn amount(q: Quote) -> i128 {
        return match q {
            Fixed(n) => n,
            Tagged(..) => 0i128,
            Missing => 0i128
        }
    }
}
test "ignore both tagged fields" {
    assert amount(Quote.Tagged('USD', 5i128)) == 0i128
    assert amount(Quote.Fixed(5i128)) == 5i128
}
```

Each case must appear exactly once. Bindings are local to their arm and all arms must produce the same type. To keep the tagged amount instead, write `Tagged(label, n) => n`. There is no wildcard arm. Construct a case with its qualified name and typed payload, for example `Quote.Tagged('USD', 5i128)`.

## Numeric enums

Numeric enums declare explicit, unique `u32` discriminants. An unknown discriminant traps when matched.

```soro
contract Rankings {
    enum Rank: u32 { Low = 1, High = 2 }
    pub view fn weight(rank: Rank) -> u32 {
        return match rank { Low => 10, High => 20 }
    }
}
test "weights use the declared cases" {
    assert weight(Rank.Low) == 10
    assert weight(Rank.High) == 20
}
```

For `T?`, match `Some` and `None` as in the [options example](/language/collections/#options-and-tuples).
