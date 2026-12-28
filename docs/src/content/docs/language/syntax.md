---
title: Syntax and bindings
---

An entry file contains one named `contract` followed by zero or more [test blocks](/start/#run-the-counter). A `use` fragment contains declarations without the contract wrapper. A `module` import loads a named contract. See [imports](/language/modules/) and [companion tests](/test-reference/#test-discovery).

```soro
contract Limits {
    /* Amounts are integers.
       /* This comment is nested. */
    */
    pub view fn double(n: u32) -> u32 {
        let factor = 2 // inferred u32
        return n * factor
    }
}
```

## SDK linker export

The pinned Governor (SDK 20.5.0) and Aquarius (SDK 22.0.6) builds export
a linker marker. When porting a contract, use
`{"linker_marker": ["Example"]}` in `soro.build.json` beside the entry
file only if the original WASM exports the SDK's `__link_sections` marker.
List contract names, not filenames. Keep this configuration with the source
when copying a port. This adds a local function named `_`
with no parameters, locals, instructions other than `end`, or result.
It has no contract-spec entry and does not change the target protocol.
Calling it through Soroban produces `WasmVm/UnexpectedSize` because
Soroban expects a return value. A public function named `_` is a real
entry point and cannot coexist with this marker.

## Native specifications

Put one optional `spec` block inside the root contract. It can contain invariants, method postconditions and named symbolic rules. `check` and `build` validate its syntax and types, then omit it from the WASM. Use executable `check` statements to reject inputs.

```soro
contract Score {
    errors { TooHigh = 1 }
    instance best: u32
    pub fn submit(n: u32) -> u32 {
        check n <= 100 else TooHigh
        if n > read best ?? 0 { write best = n }
        return read best ?? 0
    }
    spec {
        invariant read best ?? 0 <= 100
        rule reachable(n: u32) {
            assume n == 100
            call submit(n)
            satisfy result == 100
        }
        submit(n) {
            ensures result >= n
            ensures result >= old(read best ?? 0)
        }
    }
}

test "a lower score cannot replace the best" {
    assert submit(9) == 9
    assert submit(2) == 9
    assert submit(101) fails TooHigh
}
```

- Each `invariant` must hold after successful initialization and after every successful public method, including views. With no constructor the initial proof starts with empty storage.
- Name each specified public method once. Bind its parameters in order, without types. Names are local to the specification: `identity(x) { ensures result == x }` works even when the implementation calls its parameter `result`. All `ensures` clauses must hold. Use an invariant for initial state and a test for constructor arguments and errors.
- Inside `ensures`, `result` names the return value and is reserved. Reads use the post-state unless wrapped in `old(...)`. You cannot nest `old` or use `result` or `authorized(...)` inside it. `authorized(a)` asks whether the call requested authorization from `a`, not which arguments were signed.
- Expressions support mathematical integers, `bool` and `Address`, comparisons, `+`, `-`, `*`, `!`, `&&`, `||` and `if … { … } else { … }`. Use contract constants or unsuffixed numbers for mathematical predicates. An explicit suffix must fit its type, but arithmetic and equality still use mathematical values. You must list a `MuxedAddress` parameter but cannot use its value in a native expression. [Test muxed IDs directly](/test-reference/#values-and-assertions).
- Use `read location ?? fallback` for instance and persistent storage. A public getter can stand for this read if it uses its parameters as keys and has a Boolean or integer literal fallback. For an `i32` slot, `read n ?? -1` and `read n ?? -1i32` are equivalent. The getter may also renew the entry it returns, as in `let v = read location; if is_some(v) { extend location ... }; return v ?? fallback`. The observer reads snapshots without executing the getter or renewing TTL. For a stored address, `authorized(owner)` checks the owner at return and `authorized(old(owner))` checks the previous owner. Either condition fails if the address is absent in the selected state. Test temporary storage and expiry on the local host.

For a getter that renews storage, guard the extension with `if exists location` or the built-in `is_some` on the value you read. The guard, extension and return must refer to the same entry. The TTL and threshold can use arithmetic such as `100 + 100`. A helper call in the guard, key or lifetime could change state, so a getter with such a call cannot stand for a snapshot read.

Use `exists entry` to distinguish absence from a stored default. `old(exists entry)` inspects the state before the call. For an unindexed record with an address field, `authorized(current.seller)` checks the seller at return; `authorized(old(current.seller))` checks the seller before the call.

`rule name(parameter: Type, ...) { ... }` describes a symbolic scenario. Use `assume` to restrict inputs, `let` to bind values and `call` to invoke a method. End with `assert condition` for successful sequences, `satisfy condition` for an existential witness or `rejects` for non-return of the last call. Only the prover runs [named rules](/verification/); `test` and `verify --quick` do not.

Within a rule, `let amount = symbolic<u32>()` binds a fresh independent input. Later `assume` statements can refer to it and earlier returns. A terminal `if condition { ... } else { ... }` gives each path its own calls, goal and reachability witness. Both arms must be feasible. Use `let word = wasm_high(binding)` or `wasm_low(binding)` to inspect the 32-bit words of a tagged value. See the [branch example](https://github.com/tomerweller/sorolang/blob/main/spec/verification.md#conditional-paths-and-fresh-inputs).

The generated `.spec.lock` is a report. Its `guarantees Name` header, inferred-only clauses and policy annotations are not source syntax. See [runtime checks](/testing/#check-the-same-requirement-on-the-host-and-in-certora) and [formal verification](/verification/).

For example, the method can extract an address from a muxed destination, but the specification cannot compare the destination directly:

```soro compile_fail unsupported specification type MuxedAddress
contract Recipient {
    pub fn recipient(to: MuxedAddress) -> Address { return address(to) }
    spec { recipient(to) { ensures result == to } }
}
```

## Parameterized tests

After the contract or in its companion, put typed parameters after the test name: `test "positive" (n: u32) { … }`. Only parameterized tests allow `assume`. A false Boolean assumption discards that attempt, while a false `assert` fails the test. See the [executable property example](/testing/#turn-an-example-into-a-property).

## Tokens

Names are case-sensitive. Start with an ASCII letter or `_`, then use ASCII letters, digits or `_`, up to 32 characters. Function parameters, record and event fields, and variants of plain `enum` declarations are limited to 30. Numeric `enum …: u32` and `union` variants use the 32-character limit. Names of `record`, `struct`, `enum` and `union` types and [error case names](/language/events/#reject-an-invocation) can use up to 60 characters. Error group names and runtime symbols remain limited to 32. Contract function names beginning with `__` are reserved, and only the constructor can be named `init`. The compiler exports `init` as `__constructor` and `authorize` as `__check_auth`.

Separate statements with a newline or `;`. Delimited lists and incomplete expressions may continue across lines. Keep a call’s opening parenthesis on the same line as the name. A newline in a block comment also separates statements. Parameter and argument lists accept a trailing comma.

Expression nesting is limited to 64 levels. Each `else if` adds a level, and parentheses do not reset the depth of an operator or field chain. Split long expressions with `let` bindings.

`//` runs to the end of a line. `/* … */` may nest and span lines. Strings support `\"`, `\\`, `\n`, `\r` and `\t`. Use escapes instead of literal line breaks.

## Local values

`let name = expression` evaluates once and infers a fixed type. An annotation can supply a missing element type, as in `let ids: [u32] = []`, or the type of an unsuffixed integer, as in `let amount: i128 = 5`. A suffix always fixes the type: `5u32` cannot initialize an `i128`. A binding cannot shadow a parameter, constant, storage name, module alias, reserved value or previous binding. To transform a value, bind the result to a new name. `write entry = value` updates [storage](/language/storage/).

Declare integer constants at contract scope, for example `const LIMIT = 1_000i128` or `const OFFSET = -3i256`. The literal determines the type. Negative constants require a signed suffix. The reserved values include `true`, `false`, `unit` and the [host values](/library/builtins/#host-values). Constants are visible in specifications and tests. The names `result`, `events` and `auths` are reserved for the return value and test observations.

The compiler rejects the second `let` below with `duplicate binding`:

```soro compile_fail duplicate binding
contract Invalid {
    pub fn answer() -> u32 {
        let n = 1
        let n = 2
        return n
    }
}
```
