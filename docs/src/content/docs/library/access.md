---
title: Access control
---

Use `Pause` to gate operations, `OzOwnable` for one owner or `OzAccess` for roles. The listings include the module's types and errors because they share the parent contract's namespace.

## Pause

The initial state is unpaused. `pause` and `unpause` authorize the configured owner and reject a redundant transition. The module does not automatically stop unrelated methods. Use `when !paused() else Paused` in the protected module's [policy](/language/modules/#classify-operations).

```soro api=soro/pause
```

## OzOwnable

Call `only_owner()` before protected work. Ownership transfer takes two invocations: the current owner nominates an address, then the nominee authorizes acceptance by the inclusive deadline. A deadline of zero cancels a matching pending transfer. Renunciation removes the owner; `get_owner()` then returns absence.

```soro api=openzeppelin/ownable
```

### Owner-only counter

```soro example=openzeppelin/ownable/ownable.soro
```

## OzAccess

`init` seeds the given role with `initial` members and the `executor` role with `executors`. `has_role` returns an optional member index; test presence with `is_some`. It does not authenticate the account. Require `auth caller` too when protecting a parent operation.

`export AccessControl from roles` exposes all public non-constructor methods. The role queries can renew TTL, so classify them in the policy unless marked `view`. Role administration and administrator transfer are separate operations. See the [upgrade example](/library/tokens/#upgrade-example).

```soro api=openzeppelin/access
```

`ownable` and `access` share the pending transfer record, its errors and the rules for nominating and cancelling:

```soro api=openzeppelin/role_transfer
```
