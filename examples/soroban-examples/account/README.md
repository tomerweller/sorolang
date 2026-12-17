# Account authorization

The [account](account.soro) publishes the typed authorization contexts and
errors of the [pinned SDK example](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/account/src/lib.rs).
The following protections deliberately differ from the unchanged SDK. The
security check reports them separately from exact matches:

- Empty deployment fails with `Context/InvalidAction` and leaves no instance.
  The SDK deploys with count zero. On the unsigned `ping` callback Soro returns
  `Contract(1)` while the SDK accepts.
- Duplicate keys count once in Soro. The SDK stores the input length, so a
  valid signature for the only distinct key authorizes a self-call in Soro
  but returns `Contract(1)` in the SDK. Both accept it with a single registered
  key, reject it with two distinct keys, and reject a repeated signature.
- Soro charges `burn(from, amount)` against the token limit using argument
  index 1. With one of two signatures and a limit of 100, Soro accepts 60 and
  100, rejects 101 and two burns totaling 120 with `Contract(1)`, and rejects
  −1 with `Contract(2)`. An unsigned burn returns `Contract(1)`. The SDK reads
  index 2 even for a two-argument burn and traps with `WasmVm/InvalidAction`.
  Both accept the signed burn of 60 before the limit is set. These are
  authorization decisions; the callback does not transfer or burn tokens.

On host 30.0.1 with protocol 30, the 25 stock invocations include **11
exact matches and 14 approved differences**. The latter include deployments
where the stored signer count differs even if both calls succeed. These
checks are separate from the benchmark totals.

Run `soro test examples/soroban-examples/account/account.soro` for the local security tests.
Run `python3 conformance/security.py` after Stellar replay for independent
comparisons with the unmodified SDK WASM. The
[manifest](../../../conformance/security.py) binds every argument, authorization
tree, ledger key and value by SHA-256 of its XDR, including the
temporary authorization nonce. Each JSON record includes both outcomes,
live-until ledgers, rollback and the two resource vectors in `meter::costs`
order. Any other difference, missing observation or higher cost fails.
