---
title: Storage and TTL
---

```soro example=soroban-examples/ttl/ttl.soro
```

## Choose a lifetime

| Declaration | Lifetime | Typical use |
| --- | --- | --- |
| `instance` | Shared with the contract instance | Administrator or configuration |
| `persistent` | Per entry; archived on expiration, restorable | Balances |
| `temporary` | Per entry; deleted on expiration | Expiring permissions |

Storage starts absent. An archived entry needs restoration; it is not equivalent to a missing key. Time to live (TTL) is measured in ledgers, not seconds.

## Keys and indices

Scalar storage can omit `key`: `instance owner: Address` uses the symbol `'owner'`. Renaming the field changes this default. Use `key 'owner'` to keep the ledger key fixed. A symbol and a one-element vector such as `key ['owner']` are distinct keys. In a [module](/language/modules/), the alias prefixes default keys only.

Use `instance reserve: i128 key 2` to match a contract that stores a bare
`u32` key. The decimal number must fit in `u32` and is distinct from the
symbol `'2'`. Numeric keys are only available for unindexed storage.

`key "period"` uses a string rather than a symbol.

Indexed storage requires named indices and an explicit `key`. Use each index once, in declaration order. The names are local to the declaration. For example, `limits[alice, bob]` below selects the ledger key `['Grant', alice, bob]`.

```soro
contract Grants {
    persistent limits[owner: Address, spender: Address]: i128
        key ['Grant', owner, spender]
    pub fn set(owner: Address, spender: Address, amount: i128) {
        auth owner
        write limits[owner, spender] = amount
    }
    pub view fn limit(owner: Address, spender: Address) -> i128 {
        return optional(limits[owner, spender]) ?? 0i128
    }
}
```

Use a symbol followed by the indices in a vector to keep different collections distinct. Two other forms match contracts that omit the symbol:

| Declaration | Ledger key |
| --- | --- |
| `persistent totals[user: Address]: u32 key ['Counter', user]` | Vector containing the symbol and address |
| `persistent users[user: Address]: u32 key [user]` | One-element vector containing an `Address` |
| `temporary prices[time: u64]: i128 key time` | The index itself (`Address`, `u64` or `u128`) |

Storage names are unique, and keys cannot collide within a storage class. Only one collection per class can use a given bare index type. Changing a key, class or index order changes which entry you read.

## Read, write and delete

For a location `entry` holding `T`:

| Form | Behavior |
| --- | --- |
| `optional(entry) ?? fallback` | Return `T`, evaluating the fallback only on absence |
| `require optional(entry) else Missing` | Return `T` or fail with the declared error |
| `require optional(entry) else "missing entry"` | Return the stored `T` when present. Only an absent entry logs the message and traps. |
| `present(entry)` | Test existence without a fallback |
| `optional(entry)` | Read as `T?`. For `Unit` or an option, use `present` to check membership; `Unit?` and nested options are invalid. |
| `write entry = value` | Create or replace the stored value |
| `delete entry` | Remove the entry |

Substitute `limits[owner, spender]` for `entry` to address an indexed value. Indices are evaluated once, from left to right. A bare storage name is not an ordinary local value.

In `(optional(count) ?? 0) + 1`, the addition runs on both a hit and a miss. Without parentheses, `optional(count) ?? 0 + 1` adds only on a miss. An immediate `??` or `require` checks whether the entry exists, even when its stored value is `none`. The same rule applies to [map keys](/library/collections/#maps).

## Extend a lifetime

`extend durable(threshold: 1000, to: 5000)` requests a remaining lifetime of 5,000 ledgers when the host's threshold condition is met. `to` is a target, not a delta or absolute ledger number. Both arguments are `u32`. Use `extend instance(...)` for the instance and contract code together, not an individual instance field. Extensions are effects and cannot run in a view.
