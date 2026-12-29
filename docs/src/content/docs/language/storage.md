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

Storage fields cannot be named `as`, `in`, `else` or `threshold`. These words can follow a local named `read` or `exists` as operators or delimiters. To keep an existing ledger key, give the field a different name and specify the key, for example `instance minimum: u32 key 'threshold'`.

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
        return read limits[owner, spender] ?? 0i128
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

Certora rules have space for 32 key elements. A tagged vector uses one
element for its symbol, leaving at most 31 indices. Contract code can still
access a longer key, but a specification that uses it fails at the clause
that references the key.

## Read, write and delete

The declaration names a location and gives the type of its contents. It does not create an entry. `read` fetches the value; `exists` tests membership without decoding the value. For a location `entry` holding `T`:

| Form | Behavior |
| --- | --- |
| `read entry ?? fallback` | Return `T`, evaluating the fallback only on absence |
| `read entry else Missing` | Return `T` or fail with the declared error |
| `read entry else trap` | Return `T` or trap on absence |
| `read entry else "missing entry"` | Return the stored `T` when present. Only an absent entry logs the message and traps. |
| `exists entry` | Test existence without a fallback |
| `read entry` | Read as `T?`. For `Unit` or an option, use `exists` to check membership; `Unit?` and nested options are invalid. |
| `write entry = value` | Create or replace the stored value |
| `delete entry` | Remove the entry |

Substitute `limits[owner, spender]` for `entry` to address an indexed value. Indices are evaluated once, from left to right. A bare storage name is not an ordinary local value.

In `(read count ?? 0) + 1`, the addition runs on both a hit and a miss. Without parentheses, `read count ?? 0 + 1` adds only on a miss.

For `instance saved: u32?`, a stored `none` is a hit. `exists saved` is true and both `read saved ?? some(7)` and `read saved else Missing` return `none`. A standalone `read saved` would require a nested option and is rejected. Use `require value else Missing` for an ordinary option or [map lookup](/library/collections/#maps).

An `else` immediately after a location belongs to the read. In `check read enabled else Missing else Disabled`, an absent key fails with `Missing` and a stored `false` fails with `Disabled`. To compare options, close the read first: `check expected == (read count) else Mismatch`. For field access, use `(read config else Missing).limit`.

## Extend a lifetime

`extend durable to 5000 threshold 1000` requests 5,000 remaining ledgers when the entry has **1,000 or fewer** left. `to` is a target, not a delta or absolute ledger number. An extension never shortens an entry's lifetime.

In `extend balances[user] to target threshold limit`, Soro evaluates the indices, target and threshold once each, in that order. Both TTL expressions must be `u32`. Use `extend instance to 100 threshold 50` for the instance and contract code together, not an individual instance field. The host checks their thresholds separately. Extensions are effects and cannot run in a view.
