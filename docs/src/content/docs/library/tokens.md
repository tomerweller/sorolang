---
title: Token modules
---

The listings below come from the bundled source. They show schemas, error codes, constructors and public signatures. Use [module policies](/language/modules/) to control which operations run and exports to choose the external API.

## Fungible

`Fungible()` initializes the administrator and credits the initial supply. It uses seven decimals, the name “Soro Dollar” and symbol `SRD`. The owner authorizes minting. Transfers authorize the sender; delegated transfers and burns use the spender's allowance. An allowance is valid through its expiration ledger.

`export SEP41 from token` exposes `allowance`, `approve`, `balance`, `transfer`, `transfer_from`, `burn`, `burn_from`, `decimals`, `name` and `symbol`. Export `mint` or `total_supply` separately. See [Harbor](/language/modules/) for a complete policy.

```soro api=Fungible
```

## OzFungible

`OzFungible()` preserves OpenZeppelin ledger keys. Call `set_metadata` from the parent initializer. `balance` and `total_supply` can renew storage, so include them in the policy. Use `issue` for a tracked mint. The untracked helpers move balances without updating total supply; `increase_supply` changes supply separately. Share operations support vaults with their own events. Authorize administration and issuance in the parent rather than exporting raw issuance helpers.

```soro api=OzFungible
```

### Upgrade example

`TokenV2` reuses two initialized modules. Its migration adds the old supply to the current one so intervening mints are retained.

```soro example=openzeppelin/upgradeable_v2.soro
```

## OzNft

`OzNft()` manages ownership, approval deadlines, operator approvals, metadata and burning. The parent chooses the mint policy and ID. `NonFungibleToken` exports `balance`, `owner_of`, `transfer`, `transfer_from`, `approve`, `approve_for_all`, `get_approved`, `is_approved_for_all`, `name`, `symbol` and `token_uri`. Minting and burns are separate.

```soro api=OzNft
```

### Sequential IDs

```soro example=openzeppelin/nft_sequential_minting.soro
```
