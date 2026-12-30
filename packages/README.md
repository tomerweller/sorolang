# Source packages

Each library is a `.soro` file. Copy the files your project uses into `packages/`, or check out a Git submodule there. Commit the source or the submodule revision with your project. Soro reads files during compilation and never fetches dependencies.

- [OpenZeppelin](openzeppelin/): contracts and extensions adapted from OpenZeppelin Stellar Contracts v0.8.0 ([MIT license](../examples/openzeppelin/LICENSE)).
- [Soro](soro/): a [fungible token module](soro/fungible.soro) and pause control, composed in [Harbor](../examples/harbor/harbor.soro), plus a [nested authorization fragment](soro/invocation.soro). The module and [Token example](../examples/token/token.soro) share [the token implementation](soro/token.soro) and declare their own storage keys.
- [Soroswap](soroswap/) and [Aquarius](aquarius/): [market maker fragments](../docs/src/content/docs/library/amm.md) for pools, routing and rewards.
- [UltraHonk](ultrahonk/): a proof verifier, used by the [UltraHonk example](../examples/ultrahonk/).
- [Exchange](exchange/settle.soro): the settlement helper used by the [Swap example](../examples/swap/).
- [Reflector](reflector/) and [Governor](governor/): [oracle and voting fragments](../docs/src/content/docs/library/protocols.md).

The compiler embeds [Stellar](../stdlib/stellar/) interfaces and authentication schemas. Run `soro modules` to list them. Imports beginning with `stellar/` always use these built-ins.

## Write a library

`packages/math/double.soro` contains declarations, without a contract wrapper:

```soro
view fn double(n: u32) -> u32 { return n + n }
```

In `main.soro`:

```soro
contract Calculator {
    use "math/double"
    pub view fn twice(n: u32) -> u32 { return double(n) }
}
```

Run `soro build main.soro`. Editing `double.soro` takes effect on the next build. For a sibling file, use `use "./double"` instead. Imports omit the `.soro` suffix. The nearest ancestor of the entry file containing `packages/` sets the package root for the whole compilation.

## Compose a contract

Use `module token = "openzeppelin/fungible"()` to import a file with a `contract` wrapper. The parent chooses the policy and public exports. See [modules and policies](../docs/src/content/docs/language/modules.md). Explicit storage keys keep their wire names; implicit keys are prefixed with the alias. Collisions are errors.

`use "openzeppelin/auditor"` brings declarations into the enclosing scope. See the [auditor example](../examples/openzeppelin/confidential/auditor.soro) for its authorization hook. Importing a file this way twice in the same scope contributes its members once.
