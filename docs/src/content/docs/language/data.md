---
title: Records, enums and unions
---

```soro example=records/records.soro
```

## Records and tuple structs

`Entry(amount: amount, status: Status.Open)` names each field in declaration order. `entry.status` reads a field by name. To replace fields on a local record, use `Entry(status: Status.Closed, ..entry)`. The base must be a local of the same type. Override expressions run once in declaration order. A tuple struct instead has numbered positions: `get(item, 0)` requires an in-range literal index.

```soro
contract Prices {
    struct Price(Symbol, i128)
    pub view fn amount(n: i128) -> i128 {
        let price = Price('USD', n)
        return get(price, 1)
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
            Tagged(label, n) => n,
            Missing => 0i128
        }
    }
}
```

Each case must appear exactly once. Bindings are local to their arm and all arms must produce the same type. The arm `Tagged(..) => 0i128` would ignore both fields. There is no wildcard arm. Construct a case with its qualified name and typed payload, for example `Quote.Tagged('USD', 5i128)`.

## Numeric enums

`enum Rank: u32 { Low = 1, High = 2 }` declares explicit, unique numeric discriminants. Refer to a value as `Rank.Low`. Both numeric and fieldless enums support exhaustive `match`. Unknown numeric discriminants trap. For `Option<T>`, use `match value { Some(x) => x, None => fail Missing }`.
