---
title: Built-in functions
---

Built-ins are available without an import. Signatures below use `T` for a type and `N` for a byte count. Arguments are positional. See also [collections](/library/collections/) and [cryptography](/library/crypto/).

## Host values

Read these names without parentheses.

| Name | Type | Meaning |
| --- | --- | --- |
| `self` | `Address` | Current contract |
| `network_id` | `Bytes32` | Network identifier |
| `ledger_sequence` | `u32` | Current ledger number |
| `max_live_until_ledger` | `u32` | Latest permitted expiration ledger |
| `ledger_timestamp` | `u64` | Ledger close time in Unix seconds |
| `unit` | `Unit` | Explicit void value |
| `no_id` | `OptionalId` | Absent muxed ID |

## Arithmetic

```soro
contract Rates {
    pub view fn percent(amount: i128, rate: u32) -> i128 {
        return mul_div(amount, wide(rate), 100i128)
    }
}
test "quarter" { assert percent(80i128, 25) == 20i128 }
```

| Signature | Behavior |
| --- | --- |
| `wide(u32)`, `wide(u64) → i128` | Widen an unsigned integer |
| `as_u64(i128) → u64` | Trap outside the unsigned 64-bit range |
| `as_u128(i128) → u128` | Convert a nonnegative amount; negative values trap |
| `plus_seconds(u64, u32) → u64` | Checked timestamp addition |
| `mul_div(i128, i128, i128) → i128` | Multiply in `i256`, divide by the third operand and narrow |
| `mul_rem(i128, i128, i128) → i128` | Euclidean remainder of the wide product |
| `sqrt(i128) → i128` | Integer square root of a nonnegative value |
| `wrapping_add(u256, u256) → u256` | Add modulo 2²⁵⁶ |
| `leading_zeros(u32) → u32` | Count zero bits before the highest set bit |
| `bit_and(u32, u32)`, `bit_or(u32, u32) → u32` | Bitwise AND or OR |
| `shift_right(u32, u32) → u32` | Logical right shift; counts ≥ 32 trap |

Division by zero and out-of-range narrowing trap. Use `mul_div` when the product may exceed `i128` but the quotient fits.

## Conversion and decoding

| Signature | Behavior |
| --- | --- |
| `strkey(Address) → String` | Encode an address for display |
| `address(MuxedAddress) → Address` | Extract the base address |
| `muxed_id(MuxedAddress) → OptionalId` | Extract the optional ID |
| `to_xdr(T) → Bytes` | Serialize a host value as XDR |
| `from_xdr(Bytes) → Val` | Deserialize an XDR host value; invalid input traps |
| `void_val() → Val` | Raw void |
| `is_i128(Val)`, `is_bool(Val)`, `is_map(Val) → bool` | Test the host value type |
| `decode::<T>(Val) → T` | Decode `Symbol`, `Bytes`, `i128` or a named record |
| `decode::<Fields>(Val) → Map<Symbol,Val>` | Decode a field map for inspection |
| `decode::<Values>(Val) → Vec<Val>` | Decode a raw vector |

A failed type check during decoding traps. Nested shapes are not exhaustively validated. Check raw values before decoding where a predicate exists.

## Bytes and text

| Signature | Behavior |
| --- | --- |
| `empty_bytes() → Bytes` | Empty byte sequence |
| `hex("00ff") → Bytes2` | Nonempty literal of complete hexadecimal pairs; length inferred |
| `bytes(String)`, `bytes(BytesN) → Bytes` | Text bytes or remove a fixed-length type |
| `fixed::<Bytes32>(Bytes) → Bytes32` | Require exact length; substitute the desired `BytesN` |
| `utf8(Bytes) → String` | Convert bytes to text |
| `concat(Bytes, Bytes) → Bytes` | Append the second sequence |
| `reverse(Bytes) → Bytes` | Reverse byte order |
| `byte_at(Bytes, u32) → u32` | Read at a zero-based index |
| `base64url32(Bytes32) → Bytes` | Encode a 32-byte digest as 43 unpadded URL-safe Base64 characters |
| `set_byte(Bytes, u32, u32) → Bytes` | Return bytes with one position replaced |
| `from_be(Bytes) → u256` | Read a 32-byte big-endian integer |
| `to_be(u256) → Bytes` | Write a 32-byte big-endian integer |
| `len(Bytes) → u32`, `slice(Bytes, u32, u32) → Bytes` | Length and half-open subrange |

## Invocations and lifecycle

| Signature | Behavior |
| --- | --- |
| `invoke(Address, Symbol, Vec<Val>) → Val` | Invoke a method by name with raw arguments |
| `authorize_calls(Vec<Val>)` | Authorize a host invocation tree as this contract |
| `delegated_signers() → Vec<Address>` | Read delegates during account authentication |
| `delegate_auth(Address)` | Delegate the current account check |
| `deploy(Bytes32, Bytes32, Vec<Val>) → Address` | Deploy uploaded WASM by hash, salt and constructor arguments; also accepts a `Tuple` as the third argument |
| `deployed_address(Bytes32) → Address` | Predict the address for this deployer and salt without deploying |
| `upgrade(Bytes32)` | Schedule replacement of this contract's WASM by hash |
| `log("message", T)` | Log a literal message with one diagnostic value |

These operations depend on the target host. Protect deployment and upgrade entry points with [authorization](/language/auth/). An upgrade retains existing storage and does not run the new constructor.
