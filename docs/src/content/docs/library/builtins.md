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
| `wide(u32) → i128`, `wide(i32) → i128`, `wide(u64) → i128`, `wide(i64) → i128` | Widen a 32-bit or 64-bit integer |
| `builtin:as_i32`, `builtin:as_i64` | Trap outside the destination's signed range |
| `builtin:as_u256`, `builtin:as_i256` | Widen a 128-bit integer without changing signedness |
| `builtin:narrow_u128`, `builtin:narrow_i128` | Narrow a 256-bit integer, trapping if it does not fit |
| `builtin:as_u64` | Trap outside the unsigned 64-bit range |
| `builtin:as_u32` | Convert an `i128` to a `u32`, trapping on negative values or values above 4,294,967,295 |
| `builtin:as_u128` | Convert a nonnegative amount; negative values trap |
| `builtin:as_i128` | Convert an unsigned amount to a token amount; values above the signed maximum trap |
| `builtin:plus_seconds` | Checked timestamp addition |
| `builtin:mul_div` | Multiply in `i256`, divide by the third operand and narrow |
| `builtin:mul_rem` | Euclidean remainder of the wide product |
| `builtin:sqrt` | Integer square root of a nonnegative value |
| `builtin:wrapping_add` | Add modulo 2²⁵⁶ |
| `builtin:leading_zeros` | Count zero bits before the highest set bit |
| `builtin:bit_and`, `builtin:bit_or`, `builtin:bit_xor` | Bitwise AND, OR or exclusive OR |
| `builtin:bit_not` | Invert all 32 bits |
| `builtin:shift_left` | Logical left shift, discarding high bits; counts ≥ 32 trap |
| `builtin:shift_right` | Logical right shift; counts ≥ 32 trap |
| `builtin:shl256` | Logical left shift, discarding high bits; counts ≥ 256 trap |
| `builtin:shr256` | Logical right shift; counts ≥ 256 trap |

Division by zero and out-of-range narrowing trap. Use `mul_div` when the product may exceed `i128` but the quotient fits.

## Conversion and decoding

The executing host determines which StrKeys a contract can parse. Protocol 28 accepts `G…`, `C…` and `M…` in `muxed_address`; protocol 30 adds `W…`. A `protocol 28` test compiles for that target and rejects `W…` fixtures, but still runs contract code on the installed protocol 30 host. A successful contract call there does not establish that a protocol 28 host accepts the same input.

```soro
contract Strkeys {
    pub view fn roundtrip(addr: Address) -> Address {
        return address(strkey(addr))
    }
    pub view fn roundtrip_muxed(addr: MuxedAddress) -> MuxedAddress {
        return muxed_address(bytes(strkey(addr)))
    }
}
test "round trip" {
    let c = address(1)
    let g = account(1)
    let m = muxed_address(g, 7u64)
    let w = muxed_address(c, 9u64)
    assert roundtrip(c) == c
    assert roundtrip(g) == g
    assert roundtrip_muxed(m) == m
    assert roundtrip_muxed(w) == w
}
```

| Signature | Behavior |
| --- | --- |
| `builtin:strkey` | Encode an address (`G…`/`C…`) or muxed address (`G…`/`C…`/`M…`/`W…`, protocol 26+) as a Stellar StrKey |
| `builtin:address` | Extract the base address from a `MuxedAddress`, or parse a `G…`/`C…` StrKey; invalid input traps |
| `builtin:muxed_address` | Parse a `G…`, `C…`, `M…` or `W…` StrKey (protocol 26+; `W…` requires protocol 30) or widen an `Address`; invalid input traps |
| `builtin:muxed_id` | Extract the optional ID |
| `interop::to_xdr(T) → Bytes` | Serialize a host value as XDR |
| `builtin:interop::from_xdr` | Deserialize an XDR host value; invalid input traps |
| `builtin:interop::void_val` | Raw void |
| `builtin:is_i128`, `builtin:is_bool`, `builtin:is_map` | Test the host value type |
| `value as T` | Check the host representation of `T`, recursively for fixed-shape records, tuples and unions. Container elements are checked on access. |
| `value as [Symbol: Any]` | Decode a field map for inspection |
| `value as [Any]` | Decode a raw vector |
| `unpack(Record) → void` | Unpack and validate every field of a contract record map via `sparse_map_unpack_to_linear_memory` (protocol 28+) |

A failed type check during decoding traps. Fixed-shape nested fields are validated recursively; vector and map elements are checked on access. Check raw values before decoding where a predicate exists.

## Bytes and text

| Signature | Behavior |
| --- | --- |
| `builtin:empty_bytes` | Empty byte sequence |
| `hex("00ff") → Bytes2` | Nonempty literal of complete hexadecimal pairs; length inferred |
| `bytes(String) → Bytes`, `bytes(BytesN) → Bytes` | Text bytes or remove a fixed-length type |
| `data as Bytes32` | Require exact length; substitute the desired `BytesN` |
| `builtin:utf8` | Convert bytes to text |
| `concat(Bytes, Bytes) → Bytes`, `concat([T], [T]) → [T]` | Append the second sequence without changing either input |
| `builtin:reverse` | Reverse byte order |
| `builtin:byte_at` | Read at a zero-based index |
| `builtin:base64url32` | Encode a 32-byte digest as 43 unpadded URL-safe Base64 characters |
| `builtin:set_byte` | Return bytes with one position replaced |
| `builtin:from_be` | Read a 32-byte big-endian integer |
| `builtin:to_be` | Write a 32-byte big-endian integer |
| `len(Bytes) → u32`, `slice(Bytes, u32, u32) → Bytes` | Length and half-open subrange |

## Invocations and lifecycle

| Signature | Behavior |
| --- | --- |
| `builtin:interop::invoke` | Invoke a method by name with raw arguments |
| `builtin:interop::authorize_calls` | Authorize a host invocation tree as this contract |
| `builtin:delegated_signers` | Read delegates during account authentication |
| `builtin:delegate_auth` | Delegate the current account check |
| `host::deploy(Bytes32, Bytes32, [Any]) → Address` | Deploy uploaded WASM by hash, salt and constructor arguments; also accepts a tuple as the third argument |
| `builtin:deployed_address` | Predict the address for this deployer and salt without deploying |
| `builtin:contract_id` | Predict the address for a specified deployer and salt without deploying |
| `upgrade hash` | Schedule replacement of this contract's WASM by its `Bytes32` hash |
| `log("message", T) → void` | Log a literal message with one diagnostic value |

These operations depend on the target host. Protect deployment and upgrade entry points with [authorization](/language/auth/). An upgrade retains existing storage and does not run the new constructor.

Always use `host::deploy` for host deployment. In contract code, `deploy(...)` calls a function you declare. Both `host::deploy` and `deployed_address` use `self` as the deployer. Use `contract_id(deployer, salt)` to predict an address for another deployer.

Prefer a typed `call` when you know the interface. Use `interop::invoke(target, method, args)` for a dynamically selected method and `interop::values(...)` to encode mixed arguments. `interop::to_xdr` and `interop::from_xdr` cross the serialization boundary. Decode the resulting `Any` with `as` before using it as a concrete type.
