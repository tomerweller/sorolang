---
title: Modules and policies
---

```soro example=harbor/harbor.soro
```

`module token = "soro/fungible"()` expands a local implementation into this contract. It shares the host invocation and needs no separate deployment. `Harbor` pauses transfers, burns and minting while still allowing approvals.

## Package imports

Imports name files without the `.soro` extension. There is no manifest or install step.

| Import | Source |
| --- | --- |
| `use "./math"` | `math.soro` beside the importing file |
| `use "stellar/token"` | [SEP-41 client](/library/tokens/#stellar-clients) built into Soro |
| `use "openzeppelin/access_control"` | `packages/openzeppelin/access_control.soro` in the project |
| `module token = "openzeppelin/fungible"()` | `packages/openzeppelin/fungible.soro` as an isolated module |

Starting at the entry file's directory, Soro looks upward for the nearest `packages/` directory. All package imports in that build use this directory. `./` always resolves relative to the importing file. Paths use letters, digits, underscores, hyphens and slashes. Absolute paths and `..` are rejected. `stellar/` and `std/` are reserved for the standard library.

A `use` file contains declarations without a `contract` wrapper. Its functions, types and storage share the caller's scope, so public functions add entry points. Shared dependencies are included once per scope. Cycles and conflicting declarations are errors. A `module` file contains a contract and each alias creates a separate instance. The compiler checks all declarations and emits only functions reachable from public entry points.

Copy [the source packages](https://github.com/tomerweller/sorolang/tree/main/packages) into your project or use Git submodules to pin them. Soro reads local files only. `soro modules` lists standard imports that need no project files.

## Initialize

Give each import an alias. If the module declares a constructor, call `alias.init(...)` exactly once inside the parent constructor. The schema-only `OzAccountTypes` needs neither initialization nor a policy. For a constructorless upgrade, `module roles = "openzeppelin/access"(existing)` reuses prior storage and still requires a policy.

## Classify operations

Every public non-view module method except the constructor needs exactly one rule, including methods you do not export. Do not list views or private helpers.

- `always: approve` adds no parent check. The module's own authorization still applies.
- `when !paused() else Paused: transfer, burn` inserts a check before either operation. Use a zero-argument Boolean view predicate, optionally negated.

An operation may look like a query but extend TTL. Follow the actual `view` annotation in the [API listings](/library/tokens/).

## Export and call

`export paused from control` exposes the method under its original name. Call it locally as `paused()`. A parent can call public module methods without exporting them: use `alias.method(...)` as a statement for a void operation or in an expression for a return value. For example, `is_some(roles.has_role(operator, 'minter'))` checks membership without adding `has_role` to the public API.

Qualified and exported calls use the same guarded implementation and have the same effects. A lookup that extends TTL cannot be called from a `view` function. Private helpers are inaccessible and `alias.init(...)` is only valid as a constructor statement. See [Contract composition](/composition/) for guidance on forwarding and wrapping methods.

Group exports from one module with commas: `export balance, allowance from token`. To bring a set of contract members into the enclosing scope, see [OpenZeppelin extensions](/library/extensions/).

Both fungible token packages declare `SEP41` as an ordinary export group. You can also classify a group of public non-view methods in one rule, for example `policy roles { always: RoleOperations }`. Overlapping rules and unclassified mutations are errors. Modules can define their own groups, for example `group Admin { pause, unpause }`. Duplicate exports and clashes with parent functions are errors. Implicit storage keys are prefixed with the alias. An explicit `key` keeps its wire name for upgrades; key, schema and error collisions are rejected.
