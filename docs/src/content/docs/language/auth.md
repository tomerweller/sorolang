---
title: Authorization
---

`auth user` asks the host to verify an `Address` for the current invocation. A caller-supplied address alone establishes no authority. To restrict an operation to an administrator, read the stored administrator and authorize that address.

```soro example=deployer/deployer.soro
```

## Scoped authorization

`auth user for (a, b)` selects the ordered arguments covered by that authorization. Use parameters or numeric, Boolean, symbol or string literals, as in `auth who for (n, -1i32, true, 'ok', "hi")`. Local bindings and computed expressions are invalid. Include every term the signer needs to constrain.

```soro example=swap/swap.soro
```

Each trader commits to the assets, their offer and their own minimum receipt. The checks enforce both minima. The call to the token contract still runs its own authorization logic. Missing authorization fails the invocation.

## Custom accounts

The host calls `pub fn __check_auth(payload: Bytes32, signatures: T, contexts: Vec<Val>)` with no result or a [fallible signature](/language/events/#reject-an-invocation) such as `-> Unit throws Error`. The contract chooses the signature type. Import [Stellar authentication contexts](/library/accounts/#stellar-authentication-contexts) to use `Vec<Context>` instead. A successful return accepts authorization; reject invalid inputs before returning.

```soro example=modular_account/modular_account.soro
```

This example requires at least one delegate, validates membership for the whole list, then delegates each authorization. For contract-initiated nested calls see [authorization built-ins](/library/builtins/#invocations-and-lifecycle).

For formal verification, see [how Certora models authorization and scoped credentials](/verification/host/#domain-bounds-and-unmodeled-host-functions). A blanket allow-list is useful for testing arithmetic but bypasses scoped credential checks.
