---
title: Accounts and compliance
---

## Stellar authentication contexts

`use "stellar/auth"` supplies the host's typed `[Context]` for `__check_auth`. It can be used independently of OpenZeppelin. `OzAccountTypes` already imports these schemas.

The `CreateContractWithCtorHostFn` variant carries a `CreateContractWithConstructorHostFnContext`. Its `constructor_args` field contains the arguments supplied when the contract was created.

```soro api=stellar/auth
```

## Nested call authorization

`use "soro/invocation"` imports `stellar/auth` and adds `SubContractInvocation` for `interop::authorize_calls`. The context identifies the contract, method and arguments. Set `sub_invocations` to `interop::values()` for a leaf, as in [the nested authorization example](https://github.com/tomerweller/sorolang/blob/main/examples/soroban-examples/deep_contract_auth/a.soro).

```soro api=soro/invocation
```

## OzAccountTypes

`module types = "openzeppelin/account_types"()` imports the SDK authentication schemas. It requires no constructor, exports or policy. A delegated signer names an address; an external signer also supplies bytes. Match `Context` to distinguish a call from deployment with or without constructor arguments.

```soro api=openzeppelin/account_types
```

Use these definitions in a [custom account](/language/auth/#custom-accounts) or a policy. For example:

```soro
contract Inspect {
    use "stellar/auth"
    pub view fn is_call(ctx: Context) -> bool {
        return match ctx {
            Contract(..) => true,
            CreateContractHostFn(..) => false,
            CreateContractWithCtorHostFn(..) => false
        }
    }
}
```

## OzSigners

Use `"openzeppelin/signers"()` to check for duplicate signers. It imports `"openzeppelin/account_types"()` itself. `validate_unique` compares delegated addresses directly. It groups external keys by verifier and compares the canonical keys returned by each verifier. See `examples/openzeppelin/multisig_smart_account/account_factory.soro`.

External verifier calls are checked on the local host; see [verification scope](/verification/host/#domain-bounds-and-unmodeled-host-functions).

```soro api=openzeppelin/signers
```

## OzCountries

Configure the compliance controller and identity registry for each token. The allow and restrict lists use `u32` country codes. Use the corresponding list update methods to add or remove codes. `receive` and `transfer` consult the registry; the `restrict` flag selects the restriction policy. The parent must protect configuration and list changes. Lookups can renew storage.

```soro api=openzeppelin/countries
```

## OzTokenBinder

The parent authorizes the manager. `bind_token` adds a unique address, `bind_tokens` checks the whole batch for duplicates, and `unbind_token` removes a binding. The limit is 75 addresses. `linked_tokens` returns an empty vector before any binding and renews stored entries when present.

```soro api=openzeppelin/token_binder
```

The `Oz` modules follow OpenZeppelin Stellar Contracts v0.8.0. See [the upstream license included in the repository](https://github.com/tomerweller/sorolang/blob/main/examples/openzeppelin/LICENSE).
