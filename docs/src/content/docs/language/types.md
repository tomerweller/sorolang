---
title: Types and literals
---

Parameter, field, return and storage types are explicit. There is no implicit widening. Use `wide(n)` to convert a signed or unsigned 32-bit or 64-bit integer to `i128`.

```soro
contract Fees {
    pub view fn fee(n: u32) -> i128 {
        return wide(n) * 25i128
    }
}
test "two items" { assert fee(2) == 50i128 }
```

## Scalars

| Type | Literal or source | Meaning |
| --- | --- | --- |
| `u32` | `42`, `1_000`, `42u32`, `0x2a` | Unsigned integer, 0 through 4,294,967,295 |
| `i32`, `i128` | `42i32`, `42i128` | Signed integers; write `-1i128` for minus one |
| `u128` | `42u128` | Unsigned 128-bit integer with checked arithmetic |
| `u64`, `i64` | `42u64`, `-1i64` | Unsigned and signed 64-bit integers with checked arithmetic |
| `u256`, `i256` | `0xffu256`, `-42i256` | Unsigned and signed 256-bit integers with checked arithmetic |
| `bool` | `true`, `false` | Condition or comparison result |
| `Symbol` | `'Transfer'` | Soroban symbol, at most 32 ASCII letters, digits or underscores |
| `String` | `"Soro Dollar"` | Text |
| `Bytes`, `BytesN` | `empty_bytes()`, `hex("CAFE")` | Variable length or exactly N bytes; here `Bytes2` |
| `Address` | `self` or a parameter | Account or contract address |
| `MuxedAddress`, `Option<u64>` | `address(to)`, `muxed_id(to)` | Destination with optional `u64` ID; test presence with `is_some(muxed_id(to))` |
| `Unit` | `unit` | Explicit void value, useful as an accumulator or membership marker |
| `Val` | `void_val()` or a raw argument | Untyped Soroban host value |

`void` is the implicit function result when `-> Type` is omitted. Unlike `Unit`, it is not a parameter type. `BytesN` is notation: write a decimal length such as `Bytes32`, without leading zeroes.

`Val` and `Option<T>` support equality and inequality only. Decode a `Val` or unwrap an option before ordering its contents. Symbols compare lexicographically by ASCII character, including `_` between `Z` and `a`.

## Composite types

Use [records, tuple structs, enums and unions](/language/data/) for named types. [Collections](/language/collections/) include `Vec<T>`, `Map<K,V>`, `Tuple<A,B>` and `Option<T>`. Collection types can nest, for example `Vec<Tuple<Address,i128>>`. An option cannot wrap `Unit`, `Val` or another option because absence is encoded as void. Named records let you group more complex fields.

Declared and inferred types allow up to seven nested collection layers around a value. The expanded type name, without whitespace, can occupy at most 4,096 bytes. For example, `tuple(x, x)` includes the full type of `x` twice. Use a named record to refer to a large structure by name.

## ABI boundary

The compiler emits Soroban contract specifications for public functions. Records travel as maps keyed by field symbols; tuple structs use vectors, and union vectors start with a case symbol. Numeric enums use `u32`. An absent option uses the host void value.

Validation of nested data at the ABI boundary is partial. Check domain constraints, collection lengths and raw argument types before using caller-supplied values. See [decoding](/library/builtins/#conversion-and-decoding).
