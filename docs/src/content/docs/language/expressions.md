---
title: Operators and control flow
---

`if` is an expression. Its condition must be `bool`; both branches must contain one expression of the same type. Only the chosen branch runs.

```soro
contract Ratio {
    pub view fn divide(n: u32, d: u32) -> u32 {
        return if d == 0 { 0 } else { n / d }
    }
}
test "integer division" {
    assert divide(5, 2) == 2
    assert divide(5, 0) == 0
}
```

## Precedence

From tightest to loosest. Binary operators within a row associate to the left. Parentheses override grouping.

| Operators | Result |
| --- | --- |
| `.` | Named field or enum case |
| `!` | Boolean negation |
| `*` `/` | Checked product or integer quotient |
| `+` `-` | Checked sum or difference |
| `??` | Storage value or fallback |
| `==` `!=` `<` `<=` `>` `>=` | Compare operands of the same type; return `bool` |
| `&&` | Evaluate the right operand only if the left is true |
| `\|\|` | Evaluate the right operand only if the left is false |

Arithmetic requires matching `u32`, `i32`, `u128` or `i128` operands. Overflow, unsigned underflow and division by zero trap. Options support only `==` and `!=`. `??` applies to a storage location, not an arbitrary option. Write `(count ?? 0) + 1`: `count ?? 0 + 1` adds only in the fallback.

## Branching and repetition

Use [match](/language/data/#matching) to select by variant, `check` to reject an invalid input and `require` for a mandatory storage read. Extract a helper when a branch needs several statements. Use [fold or repeat](/language/collections/#iteration) instead of loops or recursion.
