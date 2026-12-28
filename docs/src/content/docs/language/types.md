---
title: Types and literals
---

Parameter, field, return and storage types are explicit. There is no implicit widening. Use `as` to convert a signed or unsigned 32-bit or 64-bit integer to another integer type. Conversion traps if the destination cannot represent the value, including a negative value converted to an unsigned type.

```soro
contract Fees {
    pub view fn fee(n: u32) -> i128 {
        return n as i128 * 25i128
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
| `Address` | `self`, a parameter, or `address(strkey)` | Account (`G…`) or contract (`C…`) address |
| `MuxedAddress` | `to: MuxedAddress` or `muxed_address(strkey)` | `address(to)` returns an `Address`; `muxed_id(to)` returns `u64?`; `strkey(to)` returns `String` |
| `Unit` | `unit` | Explicit void value, useful as an accumulator or membership marker |
| `Any` | `unit` or a raw argument | Dynamic Soroban value (`Val` in the ABI) |

`void` is the implicit function result when `-> Type` is omitted. Unlike `Unit`, it is not a parameter type. `BytesN` is notation: write a decimal length such as `Bytes32`, without leading zeroes.

`Any` and `T?` support equality and inequality only. Decode an `Any` or unwrap an option before ordering its contents. Symbols compare lexicographically by ASCII character, including `_` between `Z` and `a`.

## Composite types

Use [records, tuple structs, enums and unions](/language/data/) for named types. Write `[T]` for a vector, `[K: V]` for a map, `(A, B)` for a tuple and `T?` for an option. [Collections](/language/collections/) can nest, for example `[(Address, i128)]`. An option cannot wrap `Unit`, `Any` or another option because absence is encoded as void.

Declared and inferred types allow up to seven nested collection layers around a value. The expanded type can occupy at most 4,096 bytes in canonical Soro syntax, including delimiters and spaces after commas and colons. For example, `(x, x)` includes the full type of `x` twice. Use a named record to refer to a large structure by name.

## ABI boundary

The compiler emits Soroban contract specifications for public functions. Records travel as maps keyed by field symbols; tuple structs use vectors, and union vectors start with a case symbol. Numeric enums use `u32`. An absent option uses the host void value.

Soroban compares the entire record map. If a contract uses a record type as a storage index, map key, comparison operand or collection search value, Soro requires exactly its declared keys. This applies throughout the contract, including to nested record types. Supply an explicit void for an absent optional value. Adding one of these uses can make older inputs and stored values invalid.

Other records allow extra symbol keys and omitted optional fields. Use `unpack(row)` before reading an omitted field as `none`; a direct map lookup still requires the key. All record validation rejects non-symbol keys. Validation preserves the original map. Raw XDR, `Any` and whole collections can still contain extra fields. Construct a fresh record from the declared fields before using its serialized bytes as an identifier.

After an `if`, unpacking applies when every continuing arm unpacked the same record or field path. The compiler recognizes literal conditions, returns, `check false` and direct `fail` operands. If a helper or a more complex condition prevents a branch from continuing, unpack the record again after the `if`.

Fixed-shape values are validated recursively at public entry points, `unpack`, storage reads, casts and cross-contract results. Validation stops at vector and map boundaries; element checks happen on access. Check domain constraints, collection lengths and raw argument types before using caller-supplied values. See [decoding](/library/builtins/#conversion-and-decoding).
