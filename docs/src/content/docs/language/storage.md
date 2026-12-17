---
title: Storage and TTL
---

```soro example=ttl/ttl.soro
```

## Choose a lifetime

| Declaration | Lifetime | Typical use |
| --- | --- | --- |
| `instance` | Shared with the contract instance | Administrator or configuration |
| `persistent` | Per entry; archived on expiration, restorable | Balances |
| `temporary` | Per entry; deleted on expiration | Expiring permissions |

Storage starts absent. An archived entry needs restoration; it is not equivalent to a missing key. Time to live (TTL) is measured in ledgers, not seconds.

## Keys and indices

The name supplies the default key. `key 'Counter'` selects an explicit symbol. On unindexed storage `key ['Counter']` instead uses a one-element vector, useful for matching existing SDK layouts. A symbol and a vector containing that symbol are distinct ledger keys.

Use `instance reserve: i128 key 2` to match a contract that stores a bare
`u32` key. The decimal number must fit in `u32` and is distinct from the
symbol `'2'`. Numeric keys are only available for unindexed storage.

`key "period"` uses a string rather than a symbol. For a single `Address`,
`u64` or `u128` index, `layout raw` uses the index itself without a vector or
prefix. For example, `temporary prices[u64]: i128 layout raw` stores each price
under its timestamp. Only one raw index of each type can exist per storage class.
For a one-field SDK tuple struct wrapping an address, `layout singleton` stores
the address in a one-element vector without a leading symbol.

```soro
contract Grants {
    persistent limits[Address, Address]: i128 key 'Grant'
    entry set(owner: Address, spender: Address, amount: i128) {
        auth owner
        write limits[owner, spender] = amount
    }
    view limit(owner: Address, spender: Address) -> i128 {
        return read_or(limits[owner, spender], 0i128)
    }
}
```

By default, indexed keys are vectors: the key symbol followed by the typed indices in order. `layout raw` and `layout singleton` omit the symbol. Do not add brackets around the symbol in the default encoding. Storage names are unique, and keys cannot collide within a storage class. Changing a key, class or index order changes which entry you read.

## Read, write and delete

For a location `entry` holding `T`:

| Form | Behavior |
| --- | --- |
| `read_or(entry, fallback)` | Return `T`, evaluating the fallback only on absence |
| `require entry else Missing` | Return `T` or fail with the declared error |
| `require entry else "missing entry"` | Return the stored `T` when present. Only an absent entry logs the message and traps. |
| `present(entry)` | Test existence without a fallback |
| `optional(entry)` | Read as `Option<T>`. For `Unit` or an option, use `present` to check membership; `Option<Unit>` and nested options are invalid. |
| `write entry = value` | Create or replace the stored value |
| `delete entry` | Remove the entry |

Substitute `limits[owner, spender]` for `entry` to address an indexed value. Indices are evaluated once, from left to right. A bare storage name is not an ordinary local value.

In `read_or(count, 0) + 1`, the addition runs on both a hit and a miss. Only the second argument of `read_or` is conditional. In contrast, [map lookup](/library/collections/#maps) evaluates its default even when the key exists.

## Extend a lifetime

`extend durable(threshold: 1000, to: 5000)` requests a remaining lifetime of 5,000 ledgers when the host's threshold condition is met. `to` is a target, not a delta or absolute ledger number. Both arguments are `u32`. Use `extend instance(...)` for the instance and contract code together, not an individual instance field. Extensions are effects and cannot run in a view.
