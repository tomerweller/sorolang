---
title: Authorization
---

`auth user` asks the host to verify an `Address` for the current invocation. A caller-supplied address alone establishes no authority. To restrict an operation to an administrator, read the stored administrator and authorize that address.

```soro example=soroban-examples/deployer/deployer.soro
```

## Scoped authorization

`auth user for (a, b)` selects the ordered arguments covered by that authorization. Use parameters, named integer constants or numeric, Boolean, symbol or string literals, as in `auth who for (n, LIMIT, -1i32, true, 'ok', "hi")`. Local bindings and computed expressions are invalid. Include every term the signer needs to constrain.

```soro example=swap/swap.soro
```

Each trader commits to the assets, their offer and their own minimum receipt. The checks enforce both minima. The call to the token contract still runs its own authorization logic. Missing authorization fails the invocation.

## Custom accounts

The host calls `authorize(payload: Bytes32, signatures: T, contexts: [Any])` with no result or a [fallible signature](/language/events/#reject-an-invocation) such as `-> Unit throws Error`. The contract chooses the signature type. Import [Stellar authentication contexts](/library/accounts/#stellar-authentication-contexts) to use `[Context]` instead. A successful return accepts authorization; reject invalid inputs before returning.

```soro example=soroban-examples/modular_account/modular_account.soro
```

This example requires at least one delegate, validates membership for the whole list, then delegates each authorization. For contract-initiated nested calls see [authorization built-ins](/library/builtins/#invocations-and-lifecycle).

For formal verification, see [how Certora models authorization and scoped credentials](/verification/host/#domain-bounds-and-unmodeled-host-functions). A blanket allow-list is useful for testing arithmetic but bypasses scoped credential checks.

## Authorizing a subcall

When a downstream contract needs the current contract's authorization, declare the exact method and arguments. `authorize call` registers the leaf of the invocation tree; it does not execute the call. The interface checks the arguments. `soro/invocation` supplies the wire records.

```soro
contract Sponsor {
    use "soro/invocation"
    instance owner: Address
    init(admin: Address) { write owner = admin }
    interface Merchant { fn pay(from: Address, amount: i128) }
    interface Router { fn settle(merchant: Address, amount: i128) }
    pub fn settle(router: Address, merchant: Address, amount: i128) {
        auth (read owner else trap)
        authorize call Merchant(merchant).pay(self, amount)
        call Router(router).settle(merchant, amount)
    }
}
```
