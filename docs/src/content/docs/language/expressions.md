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

From tightest to loosest. Arithmetic and Boolean operators within a row associate to the left. Comparisons never chain: write `low < n && n < high`, or use parentheses around an inner comparison, as in `(x < y) == expected`.

| Operators | Result |
| --- | --- |
| `.` `[]` | Field, enum case or indexed element |
| `as` | Checked conversion, for example `amount as u64` from `i128` |
| `!` `-` | Boolean negation or checked signed negation |
| `*` `/` `%` | Checked product, truncating integer quotient or remainder |
| `+` `-` `++` | Checked sum or difference; concatenate vectors or bytes |
| `??` | Fallback for an absent option or map key |
| `==` `!=` `<` `<=` `>` `>=` `in` | Compare operands or test collection membership; return `bool` |
| `&&` | Evaluate the right operand only if the left is true |
| `\|\|` | Evaluate the right operand only if the left is false |

Arithmetic requires operands of the same integer type, signed or unsigned, at 32, 64, 128 or 256 bits. Overflow, unsigned underflow and division by zero trap. Division truncates toward zero. The remainder has the sign of the dividend. The minimum signed integer modulo `-1` is zero. For `i128`, zero divisors in `/`, `%`, `mul_div` and `mul_rem` raise `Object/ArithDomain`.

Options support only `==` and `!=`. `(read count ?? 0) + 1` adds one whether the entry exists or not. The fallback runs only on absence.

## Branching and repetition

Use [match](/language/data/#matching) to select by variant, `check` to reject an invalid input and `read location else Missing` for a mandatory storage read. Use `fail Missing` or `fail trap` in place of a value in a branch. For several statements, use a conditional statement and return early. Use [fold or repeat](/language/collections/#iteration) instead of loops or recursion.
