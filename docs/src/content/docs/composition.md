---
title: Composing OpenZeppelin tokens
description: Combine voting, allowlisting and pausing in one Soro contract, then build a capped token with role-based minting.
---

Suppose a transfer must check both accounts, respect a pause switch and move voting power with the tokens. OpenZeppelin's allowlist and voting extensions both define `transfer`. Importing both with `use` would give the contract two functions with the same name.

Give each operation **one public entry point**. In this example the allowlist owns the public `transfer`. It calls a voting token through a module alias. The voting token owns the balance change and the corresponding vote update. A policy on that module blocks the operation while paused. All three run in a single contract invocation.

## Run the examples

From the repository root with `soro` on your `PATH`, run:

```sh
soro test examples/composition/governance.soro
soro test examples/composition/capped.soro
```

To use the examples in your own project, copy the [OpenZeppelin](https://github.com/tomerweller/sorolang/tree/main/packages/openzeppelin) and [Soro](https://github.com/tomerweller/sorolang/tree/main/packages/soro) directories into `packages/`. The OpenZeppelin components use Stellar Contracts v0.8.0 storage keys.

## Put the allowlist in front of the voting token

```soro example=composition/governance.soro
```

`use "openzeppelin/fungible_allowlist"` brings the [allowlist implementation](https://github.com/tomerweller/sorolang/blob/main/packages/openzeppelin/fungible_allowlist.soro) into the contract. It expects a module named `token` and a function named `authorize`. The parent supplies both. The constructor adds the owner to the list and starts with zero supply. The owner can then mint to listed accounts.

Follow a call to `transfer`:

1. The allowlist checks the sender and the underlying address of the muxed recipient. It calls `token.transfer` with the original recipient, preserving the muxed ID.
2. The `policy token` guard checks `!paused()` before entering the module. If the recipient is unlisted and the contract is paused, the membership check fails first.
3. The [voting module](https://github.com/tomerweller/sorolang/blob/main/packages/openzeppelin/voting_fungible.soro) calls the ledger, which requires the sender's authorization and moves the balance. It then moves voting units and updates checkpoints for the affected delegates. A failure rolls back the invocation.

The voting module combines `openzeppelin/voting_token` and `openzeppelin/voting_burn`. Its mint and burn functions use the ledger's untracked operations because voting checkpoints already track supply. Use `get_total_supply()` to read that supply. Holders need to delegate, including to themselves, before their units count toward a delegate's votes.

| Operation | Membership check | While paused |
| --- | --- | --- |
| Mint | Recipient | Blocked |
| Transfer, including `transfer_from` | Balance owner and recipient | Blocked |
| Burn, including `burn_from` | Balance owner | Blocked |
| Approve | Balance owner | Allowed |
| Delegate, manage membership, read balances or votes | None | Allowed |

An allowance spender need not be listed. The ledger still requires the spender's authorization and checks the allowance. Only the owner can manage membership: `token.get_owner()` checks the operator's identity and `auth operator` requires authorization. The owner also controls pausing. This example does not expose ownership changes.

### Review the public API

- `use` contributes public methods automatically. Here it supplies `allow_user`, `disallow_user`, `allowed`, `approve`, both transfers and both burns. The parent adds `mint`.
- `module` makes public methods available locally. Only `export` forwards them to callers. Exporting the entire `SEP41` group here would conflict with the allowlist wrappers. Forward only the remaining queries and the voting and pause APIs.
- `policy` classifies every public non-view module operation, even one you never export. `always` adds no parent guard; it neither exports a method nor removes its own authorization. Queries such as `balance` can renew ledger entries, so they also need a rule.

Check the [companion tests](https://github.com/tomerweller/sorolang/blob/main/examples/composition/governance.test.soro) for delegated transfers, rejected burns, allowance rollback and historical votes. The compiler checks policy coverage. The tests check that each movement updates the right balances and votes.

## Change the minting rule

For a capped token, the ledger can supply all the standard token entry points directly. Only `mint` needs an application-specific wrapper.

```soro example=composition/capped.soro
```

The admin controls pausing and role assignments. The initial minter can be a different account. `roles.has_role` returns an optional membership index, so `is_some` tests membership even for index zero. The lookup stays internal. `auth operator` separately requires the minter to authorize the call.

The cap applies to outstanding supply. Checking the remaining capacity before issuance avoids adding two potentially large amounts. Burning tokens frees capacity. The raw `issue` method stays behind `mint`, so external callers cannot skip its role or cap checks.

For another composition, start with the public operations, decide which component owns each state change, then choose what to forward. Use [module policies](/language/modules/) for shared zero-argument guards and ordinary functions for checks that depend on arguments. See the [OpenZeppelin extension reference](/library/extensions/) for other components.
