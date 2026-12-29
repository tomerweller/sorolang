---
title: Token modules
---

The listings below come from the package source. They show schemas, error codes, constructors and public signatures. Use [module policies](/language/modules/) to control which operations run and exports to choose the external API.

## Token calls and SAC administration

Use `Token` for balances, transfers and other SEP-41 operations on any compatible token. Transfers use ordinary `Address` recipients.

A Stellar Asset Contract (SAC) also supports `SacAdmin` for authorization checks, minting and clawbacks. Both calls below use **the same contract address**, `sac`. The example returns the owner's balance if they're authorized to hold the asset, or zero otherwise.

```soro
contract Portfolio {
    use "stellar/token"
    use "stellar/sac_admin"

    pub fn authorized_balance(
        sac: Address,
        owner: Address
    ) -> i128 {
        let ok =
            call SacAdmin(sac).authorized(owner)
        return if ok {
            call Token(sac).balance(owner)
        } else { 0i128 }
    }
}
```

These interfaces add no entry points or storage.

```soro api=stellar/token
```

```soro api=stellar/sac_admin
```

## Swap settlement

Both swap examples import `stellar/token` and share this private function.
After checking prices and requesting both authorizations, each contract
calls `settle` once per asset. It collects the seller's offer, pays the
buyer the amount due and returns the remainder to the seller.

```soro api=exchange/settle
```

## Fungible

`"soro/fungible"()` initializes the administrator and credits the initial supply. It uses seven decimals, the name “Soro Dollar” and symbol `SRD`. The owner authorizes minting. Transfers authorize the sender; delegated transfers and burns use the spender's allowance. An allowance is valid through its expiration ledger.

The module uses `['token_balances', user]` and `['token_grants', owner, spender]` as explicit ledger keys. Check the deployed keys before an upgrade.

`export SEP41 from token` exposes `allowance`, `approve`, `balance`, `transfer`, `transfer_from`, `burn`, `burn_from`, `decimals`, `name` and `symbol`. Export `mint` or `total_supply` separately. See [Harbor](/language/modules/) for a complete policy.

Cross-contract token calls are checked on the local host; see [verification scope](/verification/host/#domain-bounds-and-unmodeled-host-functions).

```soro api=soro/fungible
```

The module and the Token example below both import `soro/token`. The fragment defines the `Grant` type, events, errors and operations. The enclosing contract supplies the four storage declarations, so the example can use shorter keys.

```soro example=token/token.soro
```

```soro api=soro/token
```

## OzFungible

`"openzeppelin/fungible"()` preserves OpenZeppelin ledger keys. Call `set_metadata` from the parent initializer. `balance` and `total_supply` can renew storage, so include them in the policy. Use `issue` for a tracked mint. The untracked helpers move balances without updating total supply; `increase_supply` changes supply separately. Share operations support vaults with their own events. Authorize administration and issuance in the parent rather than exporting raw issuance helpers.

```soro api=openzeppelin/fungible
```

### Upgrade example

`TokenV2` reuses two initialized modules. Its migration adds the old supply to the current one so intervening mints are retained.

```soro example=openzeppelin/upgradeable/upgradeable_v2.soro
```

## OzNft

`"openzeppelin/nft"()` manages ownership, approval deadlines, operator approvals, metadata and burning. The parent chooses the mint policy and ID. `NonFungibleToken` exports `balance`, `owner_of`, `transfer`, `transfer_from`, `approve`, `approve_for_all`, `get_approved`, `is_approved_for_all`, `name`, `symbol` and `token_uri`. Minting and burns are separate.

```soro api=openzeppelin/nft
```

The parent must supply a unique ID to `mint_with_id`. The NFT and consecutive-mint modules share a helper that appends the decimal token ID to the URI prefix.

```soro api=openzeppelin/nft_uri
```

### Sequential IDs

```soro example=openzeppelin/nft_sequential_minting/nft_sequential_minting.soro
```

## OzVotes

`"openzeppelin/votes"()` records voting units, delegation and historical checkpoints. Call `transfer_voting_units` from the parent’s mint, transfer and burn operations. An absent sender means minting and an absent recipient means burning. For a worked integration see `examples/openzeppelin/fungible_votes/fungible_votes.soro`.

```soro api=openzeppelin/votes
```

## OzGovernor

`"openzeppelin/governor"()` tracks proposals, ballots and quorum against a voting token. Pass the voting delay and duration in ledgers. Supply a controller for queued execution or `none as Address?` for direct execution. `export Governor` omits the constructor, `timelock`, `proposals_need_queuing`, `queue`, `execute` and `cancel`. Export the operations you need separately, as in the [governance contract](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/governance/governor.soro).

```soro example=openzeppelin/governance/governor.soro
```

```soro api=openzeppelin/governor
```
