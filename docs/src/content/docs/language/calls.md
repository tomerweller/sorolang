---
title: Cross-contract calls
---

```soro example=soroban-examples/cross_contract/contract_b.soro
```

Declare a local `interface` with the expected method signatures. `call Adder(contract).add(x, y)` supplies an `Address`, then the positional arguments. The compiler checks them against the declaration. It does not look up the deployed contract at build time. An ordinary call propagates failures. For a void method use the call as a statement.

## Recoverable calls

```soro
contract Reader {
    interface Source { fn price() -> i128 }
    pub fn quote(target: Address) -> i128? {
        return try call Source(target).price()
    }
}
```

For any integer type, `Address` or `bool`, `try call` yields `T?`. A recoverable child failure produces absence. A successful invocation with the wrong result type traps rather than silently yielding absence. Other non-void result types are rejected.

For a void interface method, match the reserved `Outcome` enum:

```soro
contract Watch {
    interface Child { fn run() }
    pub fn attempt(target: Address) -> u32 {
        return match try call Child(target).run() {
            Ok => 0,
            ContractError => 1,
            InvokeError => 2,
            DecodeError => 3
        }
    }
}
```

`Ok` means a successful void return. `ContractError` is a child contract error; `InvokeError` is another recoverable invocation failure. `DecodeError` means the child succeeded but returned a non-void value. The numbers above are chosen by `Watch`, not host error codes.

For a dynamically selected method use [`interop::invoke`](/library/builtins/#invocations-and-lifecycle). All these calls are effects, even when the remote method is a view.

When [verifying contracts with external calls](/verification/host/#domain-bounds-and-unmodeled-host-functions), distinguish a successful child with a bad receipt from a rejected child. Only the first can leave changes for a successful parent to commit.
