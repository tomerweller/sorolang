---
title: OpenZeppelin extensions
---

Use `use` inside a contract to bring in a source implementation. An extension contributes its public methods, private helpers, types and storage to the contract. The compiler rejects duplicate declarations. Unlike an aliased `module`, an extension shares names with the enclosing contract. Its public methods become entry points automatically.

For example, this auditor stores and validates Grumpkin keys. The contract decides which operators can register and rotate them. `openzeppelin/auditor` calls `authorize`, and `openzeppelin/access_control` provides the `roles` module and exports the role-management API.

```soro example=openzeppelin/confidential/auditor.soro
```

Review the public methods and required hooks before composing extensions. A missing hook fails type checking; a hook that omits `auth` can leave an operation unprotected. Copy the [OpenZeppelin source directory](https://github.com/tomerweller/sorolang/tree/main/packages/openzeppelin) into `packages/openzeppelin/`. The examples below use OpenZeppelin Stellar Contracts v0.8.0 storage keys.

## Roles and forwarding

```soro api=openzeppelin/access_control
```

`manager` supplies the `authorize(operator)` hook for contracts whose operators hold the `manager` role. Import it with `access_control`.

```soro api=openzeppelin/manager
```

Use `fixed_roles` when the constructor assigns all roles and callers only need membership checks. It shares the membership ledger with the full access-control implementation.

```soro api=openzeppelin/fixed_roles
```

```soro api=openzeppelin/role_membership
```

```soro api=openzeppelin/fee_forwarder_permissioned
```

Both fee forwarders share these errors, events and token client:

```soro api=openzeppelin/fee_abstraction
```

## Tokens

The [contract composition guide](/composition/#worked-example-openzeppelin-voting-token) puts an allowlist and pause guard in front of `openzeppelin/voting_fungible`. Its mint and burn functions use the ledger's untracked operations because voting checkpoints already track supply. Use `get_total_supply()` to read that supply. Holders need to delegate, including to themselves, before their units count toward a delegate's votes.

`openzeppelin/voting_token` combines ownership, balances and voting checkpoints. The constructor sets metadata and initializes each module. Burns are optional; the [voting token example](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_votes/fungible_votes.soro) updates voting units when burning.

```soro example=openzeppelin/governance/governance_token.soro
```

```soro api=openzeppelin/voting_token
```

Add `voting_burn` alongside `voting_token` when the contract should support both burn operations. The extension uses the same `token` and `votes` modules as `voting_token`.

```soro api=openzeppelin/voting_burn
```

For a nested module, `voting_fungible` provides both sets of methods above and the following constructor. It starts with zero supply and seven decimal places.

```soro api=openzeppelin/voting_fungible
```

```soro api=openzeppelin/fungible_allowlist
```

```soro api=openzeppelin/fungible_blocklist
```

```soro api=openzeppelin/fungible_vault
```

### Token errors and events

The fungible and NFT examples publish the error types and events their interfaces use. Mint and burn declarations are separate so a contract can expose only the operations it supports. Fungible and NFT burns have different payloads.

```soro api=openzeppelin/fungible_errors
```

```soro api=openzeppelin/fungible_mint
```

```soro api=openzeppelin/fungible_burn
```

```soro api=openzeppelin/nft_interface
```

```soro api=openzeppelin/nft_burn
```

`nft_base` holds the metadata, balances and approvals that the standard and consecutive NFTs share. Each of them records token ownership in its own way.

```soro api=openzeppelin/nft_base
```

`nft_sequential` hands out token IDs 0, 1, 2 and so on for contracts that mint one token at a time.

```soro api=openzeppelin/nft_sequential
```

The Merkle airdrop examples share errors and events for setting a root and marking a claim.

```soro api=openzeppelin/merkle_distribution
```

### NFT extensions

```soro api=openzeppelin/nft_consecutive
```

```soro api=openzeppelin/nft_enumerable
```

```soro api=openzeppelin/nft_royalties
```

### Capped token

This contract forwards the standard token entry points and wraps issuance. The admin controls pausing and role assignments. The initial minter can be a different account.

```soro example=composition/capped.soro
```

`roles.has_role` returns an optional membership index, so `is_some` tests membership even for index zero. The lookup stays internal. `auth operator` separately requires the minter to authorize the call.

The cap applies to outstanding supply. Checking the remaining capacity before issuance avoids adding two potentially large amounts. Burning tokens frees capacity. The raw `issue` method stays behind `mint`, so external callers cannot skip its role or cap checks. Run `soro test examples/composition/capped.soro` from the repository root.

## Smart accounts

The multisig extension uses the SDK account schemas and signer checks. The constructor creates the default rule. The policy examples supply their own enforcement and removal methods.

```soro example=openzeppelin/multisig_smart_account/multisig_account.soro
```

```soro api=openzeppelin/multisig_account
```

```soro api=openzeppelin/weighted_threshold_policy
```

```soro api=openzeppelin/spending_limit_policy
```

```soro api=openzeppelin/webauthn_verifier
```

## Identity and regulated assets

```soro api=openzeppelin/identity
```

```soro api=openzeppelin/identity_registry
```

`registry_contract` combines the identity registry with token binding. `IdentityRegistry` uses fixed manager membership to match the SDK interface. `IdentityRegistryExtended` also exports role administration.

```soro api=openzeppelin/registry_contract
```

```soro api=openzeppelin/identity_verifier
```

```soro api=openzeppelin/claim_issuer
```

```soro api=openzeppelin/claim_topics_and_issuers
```

```soro api=openzeppelin/rwa_token
```

`rwa_token` and `identity_verifier` share these errors:

```soro api=openzeppelin/rwa_errors
```

```soro api=openzeppelin/compliance
```

The compliance contract and its extensions take the same hook arguments:

```soro api=openzeppelin/compliance_types
```

The extensions share the following policy errors. `privileged` identifies issuer seizures and recoveries, which bypass investor policy:

```soro api=openzeppelin/compliance_module
```

`compliance_dispatcher` records the one compliance contract that may run a token's hooks. Changing it requires the admin.

```soro api=openzeppelin/compliance_dispatcher
```

Extensions that limit investors rather than wallets look up identities through `compliance_registry`. `compliance_preset` lets the manager seed existing state until it ends the preset phase. In both, the parent defines `authorize` to protect the changes.

```soro api=openzeppelin/compliance_registry
```

```soro api=openzeppelin/compliance_preset
```

```soro api=openzeppelin/compliance_initial_lockup_period
```

```soro api=openzeppelin/compliance_max_balance
```

```soro api=openzeppelin/compliance_supply_limit
```

```soro api=openzeppelin/compliance_time_transfers_limits
```

```soro api=openzeppelin/compliance_transfer_allow
```

## Confidential transfers

The token calls an external proof verifier. The [registry example](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/confidential/verifier.soro) stores a verification key per circuit and runs the UltraHonk verifier. Its manager can replace keys. Register and update require authorization; checking a proof does not. Check the returned Boolean before continuing: a successful call can return `false`.

Use the same circuit identifiers and errors when defining a registry or client.

```soro api=openzeppelin/verifier_types
```

```soro api=openzeppelin/compliant_token
```

```soro api=openzeppelin/allowlist_policy
```

```soro api=openzeppelin/auditor
```
