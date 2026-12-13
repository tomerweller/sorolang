---
title: Records, enums and unions
---

```soro example=records.soro
```

## Records and tuple structs

`Entry(amount, Status.Open)` passes fields in declaration order. `entry.status` reads a field by name. To change a record, construct a replacement. A tuple struct instead has numbered positions: `get(item, 0)` requires an in-range literal index.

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

Fieldless enums use qualified values like `Status.Open` and unqualified arms like `Open => 1`. A `union` case may carry a payload supplied by a caller. Bind every field in order, or omit parentheses to ignore the entire payload.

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

Each case must appear exactly once. Bindings are local to their arm and all arms must produce the same type. A bare `Tagged => 0i128` would ignore both fields. There is no wildcard arm. Union declarations describe ABI data; the compiler does not provide general union constructors.

## Numeric enums

`enum Rank: u32 { Low = 1, High = 2 }` declares explicit, unique numeric discriminants. These are pass-through ABI types, not fieldless enums for `match`. Use `enum Rank { Low, High }` when you need to branch on named cases.
