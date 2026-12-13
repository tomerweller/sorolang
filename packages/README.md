# Soro packages

- [stellar](stellar/package.txt): SEP-41 calls, Stellar Asset Contract administration and typed host authorization contexts.
- [soro](soro/package.txt): reusable token and pause implementations.
- [openzeppelin](openzeppelin/package.txt): OpenZeppelin Stellar Contracts v0.8.0 modules and extensions.

Use `use stellar/token { Token }` for a client interface or `use openzeppelin/access { AccessControl }` to bring contract members into scope. For an isolated module, use `module token = openzeppelin/token/Fungible()` and declare its policy. The short names below are also accepted.

Run `soro modules` to list import paths. Each package declares its members in `package.txt`, one per line: `module` or `use`, relative import path, unique short name and source file. `fixed-keys` preserves existing ledger keys. `Group=method,method` defines an export group; `*` selects all public methods except the constructor and `*!method` excludes one additional method. Rebuild the CLI after changing a manifest or source. Resolution uses the embedded sources, with no network access.

An interface can declare `interface-group=SEP41` to make its method names available to `export SEP41 from token`. The compiler checks that each exported method exists and is public.

Modules are compiled into the importing contract. Use the registered module
name, not a file path. For example, [Harbor](../examples/harbor.soro) combines
`Pause()` with `Fungible()` and guards token operations with `!paused()`.
Run `soro analyze examples/harbor.soro` from the repository root to inspect
the expanded contract.

| Module | Source | Purpose |
| --- | --- | --- |
| `Pause` | [pause.soro](soro/pause.soro) | Owner-controlled pause state |
| `Fungible` | [fungible.soro](soro/fungible.soro) | Token with an initial supply |
| `OzFungible` | [oz_fungible.soro](openzeppelin/oz_fungible.soro) | Balances, supply, approvals and shares |
| `OzNft` | [oz_nft.soro](openzeppelin/oz_nft.soro) | Ownership, metadata and approvals by token ID |
| `OzOwnable` | [oz_ownable.soro](openzeppelin/oz_ownable.soro) | Ownership transfer and acceptance |
| `OzAccess` | [oz_access.soro](openzeppelin/oz_access.soro) | Role membership and administration |
| `OzVotes` | [oz_votes.soro](openzeppelin/oz_votes.soro) | Delegation and voting checkpoints |
| `OzGovernor` | [oz_governor.soro](openzeppelin/oz_governor.soro) | Proposal and voting lifecycle |
| `OzAccountTypes` | [oz_account_types.soro](openzeppelin/oz_account_types.soro) | Account schemas, no initialization or policy |
| `OzSigners` | [oz_signers.soro](openzeppelin/oz_signers.soro) | Signer uniqueness; also import `OzAccountTypes` |
| `OzCountries` | [oz_countries.soro](openzeppelin/oz_countries.soro) | Country policies by token |
| `OzTokenBinder` | [oz_token_binder.soro](openzeppelin/oz_token_binder.soro) | Linked token registry |

## Integration rules

Initialize each stateful import once inside the parent constructor. Classify
all public non-view methods, even those you do not export. `always` adds no
parent guard; the parent still needs to protect privileged helpers. During
an upgrade, `existing` reuses prior storage without a parent constructor.
The OpenZeppelin modules retain explicit ledger keys; check for collisions
when composing modules. See [module syntax](../docs/src/content/docs/language/modules.md)
and the [OpenZeppelin license](../examples/openzeppelin/LICENSE).

## Contract extensions

The [OpenZeppelin extensions](openzeppelin/extensions/) supply contract members in the
enclosing scope. For example, `use OzAuditor` implements key registration
and rotation. The [auditor contract](../examples/openzeppelin/auditor.soro)
provides the authorization hook and initializes `OzAccessControl`.
See the [extension APIs](../docs/src/content/docs/library/extensions.md)
and [registry](openzeppelin/package.txt).
