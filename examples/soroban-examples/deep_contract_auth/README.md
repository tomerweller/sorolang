# Authorization across three contracts

Run `soro test examples/soroban-examples/deep_contract_auth/deep_contract_auth.soro` from the
repository root. The [matched port](deep_contract_auth.soro) exports all three
methods in one WASM, just like the SDK. Its [tests](deep_contract_auth.test.soro)
deploy that code at three distinct addresses with no external authorizations.
They also exercise a failed nested call and unauthorized direct calls.

The [split example](a.test.soro) deploys three different modules. Run
`soro test examples/soroban-examples/deep_contract_auth/a.soro` to follow each role separately.

1. [A](a.soro) builds a permission for C’s `authorized_fn_c` with A as the
   only argument and no further calls. A then calls B.
2. [B](b.soro) checks A’s authority. A is its immediate caller. B forwards
   the same address to C.
3. [C](c.soro) asks for A’s authorization again. B is now the caller, so
   this check depends on the nested permission A supplied.

Compare the address, method symbol and argument vector in A with the call
in B.
