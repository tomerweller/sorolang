# Bundled Soro modules

Modules are compiled into the importing contract. Use the registered module
name, not a file path. For example, [Harbor](../examples/harbor.soro) combines
`Pause()` with `Fungible()` and guards token operations with `!paused()`.
Run `soro analyze examples/harbor.soro` from the repository root to inspect
the expanded contract.

| Module | Source | Purpose |
| --- | --- | --- |
| `Pause` | [pause.soro](pause.soro) | Owner-controlled pause state |
| `Fungible` | [fungible.soro](fungible.soro) | Token with an initial supply |
| `OzFungible` | [oz_fungible.soro](oz_fungible.soro) | Balances, supply, approvals and shares |
| `OzNft` | [oz_nft.soro](oz_nft.soro) | Ownership, metadata and approvals by token ID |
| `OzOwnable` | [oz_ownable.soro](oz_ownable.soro) | Ownership transfer and acceptance |
| `OzAccess` | [oz_access.soro](oz_access.soro) | Role membership and administration |
| `OzVotes` | [oz_votes.soro](oz_votes.soro) | Delegation and voting checkpoints |
| `OzGovernor` | [oz_governor.soro](oz_governor.soro) | Proposal and voting lifecycle |
| `OzAccountTypes` | [oz_account_types.soro](oz_account_types.soro) | Account schemas, no initialization or policy |
| `OzSigners` | [oz_signers.soro](oz_signers.soro) | Signer uniqueness; also import `OzAccountTypes` |
| `OzCountries` | [oz_countries.soro](oz_countries.soro) | Country policies by token |
| `OzTokenBinder` | [oz_token_binder.soro](oz_token_binder.soro) | Linked token registry |

## Integration rules

Initialize each stateful import once inside the parent constructor. Classify
all public non-view methods, even those you do not export. `always` adds no
parent guard; the parent still needs to protect privileged helpers. During
an upgrade, `existing` reuses prior storage without a parent constructor.
The OpenZeppelin modules retain explicit ledger keys; check for collisions
when composing modules. See [module syntax](../docs/src/content/docs/language/modules.md)
and the [OpenZeppelin license](../examples/openzeppelin/LICENSE).

## Contract extensions

The [OpenZeppelin extensions](extensions/) supply contract members in the
enclosing scope. For example, `use OzAuditor` implements key registration
and rotation. The [auditor contract](../examples/openzeppelin/auditor.soro)
provides the authorization hook and initializes `OzAccessControl`.
See the [extension APIs](../docs/src/content/docs/library/extensions.md)
and [registry](../src/modules/extensions.rs).

## Maintaining the bundle

Run `soro modules` to see the registry embedded in the CLI. Register new
modules in [the expander](../src/modules.rs), add an example,
and document the API using the [source inclusion syntax](../docs/README.md).
Run `cargo test --locked --test modules` and the documentation checks.

The four `.xdr` files hold Poseidon and Poseidon2 constants. After Cargo has
cached `soroban-poseidon` 28.0.0, run `python3 stdlib/poseidon.py` from the
root. The [generator](poseidon.py) verifies the crate archive checksum and
rewrites the tables and [license](poseidon.LICENSE).
