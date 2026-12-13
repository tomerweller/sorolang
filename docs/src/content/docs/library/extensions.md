---
title: OpenZeppelin extensions
---

Use `use` inside a contract to bring in a bundled implementation. An extension contributes its public methods, private helpers, types and storage to the contract. The compiler rejects duplicate declarations. Unlike an aliased `module`, an extension shares names with the enclosing contract. Its public methods become entry points automatically.

For example, this auditor stores and validates Grumpkin keys. The contract decides which operators can register and rotate them. `OzAuditor` calls `authorize`, and `OzAccessControl` provides the `roles` module and exports the role-management API.

```soro example=openzeppelin/auditor.soro
```

Review the public methods and required hooks before composing extensions. A missing hook fails type checking; a hook that omits `auth` can leave an operation unprotected. Run `soro modules` to locate the bundled source. The examples below use OpenZeppelin Stellar Contracts v0.8.0 storage keys.

## Roles and forwarding

```soro api=OzAccessControl
```

```soro api=OzFeeForwarderPermissioned
```

## Tokens

`OzVotingToken` combines ownership, balances and voting checkpoints. The constructor sets metadata and initializes each module. Burns are optional; the [voting token example](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/fungible_votes.soro) updates voting units when burning.

```soro example=openzeppelin/governance_token.soro
```

```soro api=OzVotingToken
```

```soro api=OzFungibleAllowlist
```

```soro api=OzFungibleBlocklist
```

```soro api=OzFungibleVault
```

```soro api=OzNftConsecutive
```

```soro api=OzNftEnumerable
```

```soro api=OzNftRoyalties
```

## Smart accounts

The multisig extension uses the SDK account schemas and signer checks. The constructor creates the default rule. The policy examples supply their own enforcement and removal methods.

```soro example=openzeppelin/multisig_account.soro
```

```soro api=OzMultisigAccount
```

```soro api=OzWeightedThresholdPolicy
```

```soro api=OzSpendingLimitPolicy
```

```soro api=OzWebauthnVerifier
```

## Identity and regulated assets

```soro api=OzIdentity
```

```soro api=OzIdentityRegistry
```

```soro api=OzIdentityVerifier
```

```soro api=OzClaimIssuer
```

```soro api=OzClaimTopicsAndIssuers
```

```soro api=OzRwaToken
```

```soro api=OzCompliance
```

```soro api=OzComplianceInitialLockupPeriod
```

```soro api=OzComplianceMaxBalance
```

```soro api=OzComplianceSupplyLimit
```

```soro api=OzComplianceTimeTransfersLimits
```

```soro api=OzComplianceTransferAllow
```

## Confidential transfers

The token calls an external proof verifier. The test fixtures use mock verifiers.

```soro api=OzCompliantToken
```

```soro api=OzAllowlistPolicy
```

```soro api=OzAuditor
```
