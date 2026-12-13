---
title: Syntax and bindings
---

A source file contains one named `contract` followed by zero or more [test blocks](/start/#write-a-test). Declarations live inside the contract. [Imports](/language/modules/) load shared declarations or aliased contracts.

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

Names are case-sensitive. Start with an ASCII letter or `_`, then use letters, digits or `_`, up to 32 characters. Record field names and fieldless enum variants are limited to 30. Whitespace separates tokens; newlines do not end expressions. Function statements and storage declarations accept an optional trailing `;`.

`//` runs to the end of a line. `/* … */` may nest and span lines. Quoted literals end at the next matching quote; there are no escape sequences or multiline strings.

## Local values

`let name = expression` evaluates once and infers a fixed type. A binding cannot shadow a parameter, storage name, reserved value or previous binding. To transform a value, bind the result to a new name. Assignment without `let` writes [storage](/language/storage/).

There is no separate constant declaration. Use a literal, a local binding or a zero-argument view function. The reserved values include `true`, `false`, `unit`, `no_id` and the [host values](/library/builtins/#host-values).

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
