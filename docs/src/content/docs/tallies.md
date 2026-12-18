---
title: Per-address storage and authorization
sidebar:
  label: Per-address tallies
---

The [counter](/start/) shares one instance value. [Tallies](https://github.com/tomerweller/sorolang/blob/main/examples/tallies/tallies.soro) stores a persistent entry per address and requires that address to authorize each increment.

```soro example=tallies/tallies.soro
```

`totals[user]` selects the [storage key](/language/storage/#keys-and-indices) formed from `'Counter'` and `user`. `pub view fn` exposes a read-only method. `pub fn` exposes a method that can change state. `auth user` requests [authorization](/language/auth/) for the current invocation, including `value`.

## Test the authorization request

From the repository root, pass the contract path. The runner discovers [tallies.test.soro](https://github.com/tomerweller/sorolang/blob/main/examples/tallies/tallies.test.soro) beside it.

```sh
soro test examples/tallies/tallies.soro
```

```soro example=tallies/tallies.test.soro
```

Expect `2 tests passed`. The first test uses `mock auth` to record requests without checking signatures. `alice authorizes self.increment(alice, 5)` describes the expected request: address 2 authorizes `increment` on `self` with arguments `[address 2, 5]` and no child invocations. Comparing the entire `auths` vector also catches extra requests. See [authorization helpers](/test-reference/#authorization-and-diagnostics).

The second test generates two addresses and an amount. `assume alice != bob` discards cases where the addresses coincide. Put assumptions first, before setup or calls. The two assertions then check that Alice’s tally increased and Bob’s stayed at zero.

In the companion test, change `total(bob)` to `total(alice)` and rerun. A nonzero `n` breaks the assertion. Restore the original assertion.

## Check a change

For your own contract, keep `main.soro` and `main.test.soro` together. Run these commands in their directory:

```sh
soro check
soro test
soro build
```

Use [local packages](/language/modules/#package-imports) for dependencies. Look up signatures with `soro --help builtins` and `soro --help testing`.

For generated host calls and static review, run `soro verify --quick`. It skips proofs. See [testing profiles](/testing/) or [prove the successful increment properties](/verification/).
