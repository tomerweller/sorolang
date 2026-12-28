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
| `use "stellar/token"` | [SEP-41 client](/library/tokens/#token-calls-and-sac-administration) built into Soro |
| `use "stellar/sac_admin"` | [Stellar Asset Contract administration](/library/tokens/#token-calls-and-sac-administration) built into Soro |
| `use "openzeppelin/access_control"` | `packages/openzeppelin/access_control.soro` in the project |
| `module token = "openzeppelin/fungible"()` | `packages/openzeppelin/fungible.soro` as an isolated module |

Starting at the entry file's directory, Soro looks upward for the nearest `packages/` directory. All package imports in that build use this directory. `./` always resolves relative to the importing file. Paths use letters, digits, underscores, hyphens and slashes. Absolute paths and `..` are rejected. `stellar/` and `std/` are reserved for the standard library.

Unknown imports under `stellar/` or `std/` are errors even if a matching file exists in `packages/`. An explicit relative path such as `./std/local` still refers to a local file.

A `use` file contains declarations without a `contract` wrapper. Its functions, types and storage share the caller's scope, so public functions add entry points. Shared dependencies are included once per scope. Cycles and conflicting declarations are errors. A `module` file contains a contract and each alias creates a separate instance. The compiler checks all declarations and emits only functions reachable from public entry points.

Imports can nest 32 levels deep. Soro expands at most 256 imports per entry point, counting each module instance and each shared dependency once per scope.

Copy [the source packages](https://github.com/tomerweller/sorolang/tree/main/packages) into your project or use Git submodules to pin them. Soro reads local files only. `soro modules` lists standard imports that need no project files.

An imported module must declare its own dependencies. A helper in the parent cannot satisfy a missing reference or shadow a built-in inside the module. A module helper can share a built-in's name when the argument counts differ. Collection syntax such as `key in map` and `items[i]` keeps its meaning whatever functions a module declares. Parameters and local bindings retain their meaning through nested imports, even when an intermediate module has a constant or storage field of the same name.

The parent can use an exported view as a policy predicate even if its `export` comes after the policy.

## Initialize

Choose an alias distinct from parameters, local bindings, storage, constants, types and events, including types and events from other imports. This keeps `items.append(x)` unambiguous when a module also defines an `append` method.

If the module declares a constructor, call `alias.init(...)` exactly once inside the parent constructor. The schema-only `OzAccountTypes` needs neither initialization nor a policy. For a constructorless upgrade, `module roles = "openzeppelin/access"(existing)` reuses prior storage and still requires a policy. Every enclosing contract must also be constructorless.

## Classify operations

Every public non-view module method except the constructor needs exactly one rule, including methods you do not export. Do not list views or private helpers.

- `always: approve` adds no parent check. The module's own authorization still applies.
- `when !paused() else Paused: transfer, burn` inserts a check before either operation. Use a zero-argument Boolean view predicate, optionally negated.

An operation may look like a query but extend TTL. Follow the actual `view` annotation in the [API listings](/library/tokens/).

## Export and call

`export paused from control` exposes the method under its original name. Call it locally as `paused()`. A parent can call public module methods without exporting them: use `alias.method(...)` as a statement for a void operation or in an expression for a return value. For example, `is_some(roles.has_role(operator, 'minter'))` checks membership without adding `has_role` to the public API.

Qualified and exported calls use the same guarded implementation and have the same effects. A lookup that extends TTL cannot be called from a `view` function. Private helpers are inaccessible and `alias.init(...)` is only valid as a constructor statement. See [Contract composition](/composition/) for guidance on forwarding and wrapping methods.

Group exports from one module with commas: `export balance, allowance from token`. To bring a set of contract members into the enclosing scope, see [OpenZeppelin extensions](/library/extensions/).

### Documentation on exports

Exports inherit the module's documentation. Put `///` lines before an `export` to replace the function description for every method in that declaration. A bare `///` clears it. Parameter descriptions are inherited independently. To document methods differently, export them separately instead of exporting their group.

For example, put `/// Returns the current delegate.` above `export get_delegate from votes`, or a bare `///` above `export SEP41 from token` to clear all the group's method descriptions.

`export error FungibleTokenError.MathOverflow from token` changes only the description of an existing imported case. It requires a documentation comment, the enum and case names, and a single unambiguous source module. A bare `///` clears the description. The code and case order stay the same.

Only export descriptions interpret `\x20` as a space and `\\` as a literal backslash. For example, `/// Queue\x20` ends in a space, while `/// Queue\\x20` ends in the four characters `\x20`. The 1,024-byte UTF-8 limit applies after decoding. These changes affect the enclosing contract's published spec, not the shared module.

## Named groups

Declare `group Admin { pause, unpause }` inside the module. A parent can then use `export Admin from control` to expose both methods. Both fungible token packages declare `SEP41` this way.

A group used in a policy must contain only public non-view methods. For example, `policy roles { always: RoleOperations }` covers the OpenZeppelin role operations, while the `AccessControl` export group also includes the view `get_admin`. Overlapping rules, uncovered mutations, duplicate exports and clashes with parent functions are errors. There is no wildcard rule.

The alias prefixes default scalar storage keys. Explicit keys, including all indexed keys, keep their declared ledger representation. The compiler rejects key, schema and error collisions. When the parent and a module declare the same wire type, the parent's documentation takes precedence in the published contract spec.
