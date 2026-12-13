# Authorization across three contracts

Run `soro test examples/deep_contract_auth/a.soro` from the repository root.
The [test](a.test.soro) deploys the other two contracts and calls `call_b`.

1. [A](a.soro) builds a permission for C’s `authorized_fn_c` with A as the
   only argument and no further calls. A then calls B.
2. [B](b.soro) checks A’s authority. A is its immediate caller. B forwards
   the same address to C.
3. [C](c.soro) asks for A’s authorization again. B is now the caller, so
   this check depends on the nested permission A supplied.

Compare the address, method symbol and argument vector in A with the call
in B. The [linked Lean example](../../lean/NetworkSpec.lean) models these
contracts with separate addresses.
