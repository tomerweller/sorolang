---
title: Syntax and bindings
---

An entry file contains one named `contract` followed by zero or more [test blocks](/start/#write-a-test). A `use` fragment contains declarations without the contract wrapper. A `module` import loads a named contract. See [imports](/language/modules/) and [companion tests](/testing/).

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

## Tokens

Names are case-sensitive. Start with an ASCII letter or `_`, then use ASCII letters, digits or `_`, up to 32 characters. Function parameters, record and event fields, and variants of plain `enum` declarations are limited to 30. Numeric `enum …: u32` and `union` variants use the 32-character limit. Function names beginning with `__` are reserved except for `__check_auth`.

Separate statements with a newline or `;`. Delimited lists and incomplete expressions may continue across lines. Keep a call’s opening parenthesis on the same line as the name. A newline in a block comment also separates statements. Parameter and argument lists accept a trailing comma.

`//` runs to the end of a line. `/* … */` may nest and span lines. Strings support `\"`, `\\`, `\n`, `\r` and `\t`. Use escapes instead of literal line breaks.

## Local values

`let name = expression` evaluates once and infers a fixed type. A binding cannot shadow a parameter, constant, storage name, reserved value or previous binding. To transform a value, bind the result to a new name. `write entry = value` updates [storage](/language/storage/).

Declare integer constants at contract scope, for example `const LIMIT = 1_000i128` or `const OFFSET = -3i256`. The literal determines the type. Negative constants require a signed suffix. The reserved values include `true`, `false`, `unit` and the [host values](/library/builtins/#host-values).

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
