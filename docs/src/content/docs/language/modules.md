---
title: Modules and policies
---

```soro example=harbor.soro
```

`module token = soro/token/Fungible()` expands a bundled implementation into this contract. It shares the host invocation and needs no separate deployment. `Harbor` pauses transfers, burns and minting while still allowing approvals.

## Package imports

The first path segment selects the package. `stellar` supplies [client interfaces](/library/tokens/#stellar-clients) and authentication schemas, `soro` contains reusable contract components, and `openzeppelin` contains OpenZeppelin implementations.

Use `use stellar/token { Token }` to bring declarations into the contract's scope. For a stateful module with its own policy, write `module token = openzeppelin/token/Fungible()`. Run `soro modules` for paths and short names. `OzFungible()` and `openzeppelin/token/Fungible()` select the same implementation; `Fungible()` selects `soro/token/Fungible()`.

## Initialize

Give each import an alias. Call `alias.init(...)` exactly once inside the parent constructor. The schema-only `OzAccountTypes` needs neither initialization nor a policy. For a constructorless upgrade, `module roles = OzAccess(existing)` reuses prior storage and still requires a policy.

## Classify operations

Every public non-view module method except the constructor needs exactly one rule, including methods you do not export. Do not list views or private helpers.

- `always: approve` adds no parent check. The module's own authorization still applies.
- `when !paused() else Paused: transfer, burn` inserts a check before either operation. Use a zero-argument Boolean view predicate, optionally negated.

An operation may look like a query but extend TTL. Follow the actual `view` annotation in the [API listings](/library/tokens/).

## Export and call

`export paused from control` exposes the method under its original name. Call it locally as `paused()`. A parent can also use `alias.method(...)` as a statement for a public void operation. Both paths use the guarded implementation. Private helpers and constructors cannot be exported.

Group exports from one module with commas: `export balance, allowance from token`. To bring a set of contract members into the enclosing scope, see [OpenZeppelin extensions](/library/extensions/).

`SEP41`, `AccessControl` and `NonFungibleToken` are export groups. Duplicate exports and clashes with parent functions are errors. `Pause` and `Fungible` prefix storage keys with the alias. The OpenZeppelin modules retain SDK keys for upgrades; key, schema and error collisions are rejected.
