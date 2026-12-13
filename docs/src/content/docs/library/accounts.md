---
title: Accounts and compliance
---

## Stellar authentication contexts

`use stellar/auth { AuthContext }` supplies the host's typed `Vec<Context>` for `__check_auth`. It can be used independently of OpenZeppelin. `OzAccountTypes` already imports these schemas.

```soro api=AuthContext
```

## OzAccountTypes

`module types = OzAccountTypes()` imports the SDK authentication schemas. It requires no constructor, exports or policy. A delegated signer names an address; an external signer also supplies bytes. Match `Context` to distinguish a call from deployment with or without constructor arguments.

```soro api=OzAccountTypes
```

Use these definitions in a [custom account](/language/auth/#custom-accounts) or a policy. For example:

```soro
contract Inspect {
    use stellar/auth { AuthContext }
    pub view fn is_call(ctx: Context) -> bool {
        return match ctx {
            Contract => true,
            CreateContractHostFn => false,
            CreateContractWithCtorHostFn => false
        }
    }
}
```

## OzSigners

Use `OzSigners()` with `OzAccountTypes()` to check for duplicate signers. `validate_unique` compares delegated addresses directly. It groups external keys by verifier and compares the canonical keys returned by each verifier. See `examples/openzeppelin/account_factory.soro`.

A [proof about external keys](/verification/host/#external-contracts) must account for each verifier's behavior.

```soro api=OzSigners
```

## OzCountries

Configure the compliance controller and identity registry for each token. The allow and restrict lists use `u32` country codes. Use the corresponding list update methods to add or remove codes. `receive` and `transfer` consult the registry; the `restrict` flag selects the restriction policy. The parent must protect configuration and list changes. Lookups can renew storage.

```soro api=OzCountries
```

## OzTokenBinder

The parent authorizes the manager. `bind_token` adds a unique address, `bind_tokens` checks the whole batch for duplicates, and `unbind_token` removes a binding. The limit is 75 addresses. `linked_tokens` returns an empty vector before any binding and renews stored entries when present.

```soro api=OzTokenBinder
```

The `Oz` modules follow OpenZeppelin Stellar Contracts v0.8.0. See [the upstream license included in the repository](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/LICENSE).
