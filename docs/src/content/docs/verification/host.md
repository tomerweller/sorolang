---
title: Host assumptions and linked contracts
sidebar:
  label: Host assumptions
description: Choose external contract models, inspect authorization and cryptographic assumptions, and reason about rollback.
---

What does a successful swap guarantee? The caller can check prices and request transfers. Whether balances actually move depends on the contracts at the two token addresses.

```sh
soro lean-assumptions examples/swap/swap.soro
```

Look for `external: Token.transfer`. The inventory covers all branches of this contract. It cannot tell you which branches your theorem reaches or whether a particular token honors its interface. Inspect each linked contract too.

## External contracts

Choose a model for each destination. The interface name alone grants no trust.

| Question | Environment |
| --- | --- |
| Can the caller tolerate a dishonest token? | Quantify over a typed `Hooks` field, such as `call_Token_transfer`. State any restrictions on the returned `World` explicitly. |
| Does settlement conserve balances for standard tokens? | Bind specific addresses in `Frame.assets`. Seed `funds` and state the authorization and balance assumptions. |
| Does this particular implementation behave correctly? | Generate both contracts with `--shared`. Register each `contractModel` by address in a `Network`. |

The following frame opts into the asset abstraction for two addresses. Put it in a module with `import SoroHost` and `open Soro`.

```lean4
def initial : Frame := {
  assets := fun t => if t == "x" || t == "y" then some {sac := true} else none
  funds := fun t owner =>
    if t == "x" && owner == "alice" then 1000
    else if t == "y" && owner == "bob" then 5000 else 0
  allowed := ["alice", "bob"]
}
```

This assumes blanket authorization for Alice and Bob. It is useful for settlement arithmetic, not a proof of their consent. The SEP-41 model tracks balances, allowances, expiration, transfers and burns. `sac := true` adds Stellar Asset Contract administration. It omits classic trustlines, reserves, issuer rules and detailed token events. An asset binding takes precedence over code at the same address.

## Calls and rollback

`Network.register` binds an address to code. `net.invoke frame target method args` takes a list of logical `Val` arguments. On `.ok value world`, use `{frame with toWorld := world}` for the next transaction. Linked storage lives in `world.cells`, indexed by address and location. Standalone models use typed `s_` fields instead.

For a single entry action `a` and initial state `s`:

| Expression | What to inspect |
| --- | --- |
| `a.run s` | Success with a value and post-state, or the failure reason |
| `step a s` | Result and committed state, including the original state on failure |
| `a.attempted s` | Observations in this frame, including actions attempted before failure |

A rejected child contributes no writes. A successful child with an unreadable return **did** commit its writes: a void `try call` can observe `DecodeError` and continue. If the parent later fails, its rollback includes those child writes.

An unbound destination, exhausted model depth or missing interpretation can produce `.unmodeled`. Treat this as a gap in the model. Counting it as a real rejection can make a security claim vacuously true.

## Authorization

`permit` overrides the default policy. Otherwise the model considers `allowed`, the immediate caller and preauthenticated credentials with principal, invocation, nonce, expiration and descendant paths. For scoped `auth`, check the exact argument order. Use fresh `Network.invoke` calls with the committed world to test replay.

The [linked example](https://github.com/tomerweller/sorolang/blob/main/lean/NetworkSpec.lean) runs three contracts, checks a missing authorization, then exercises nonce replay and allowance expiry. Run `python3 lean/check.py` at the repository root to build the models and execute its `#guard` checks. These checks cover specific traces; the [Tallies theorems](/verification/) quantify over inputs.

## Cryptography and wire values

The model computes SHA-256, Keccak-256, BN254 scalar arithmetic and the bundled Poseidon permutations. Use canonical StrKeys for address serialization. Short names such as `"alice"` are convenient for logical tests but cannot be serialized as Stellar addresses.

Signature checks, group operations and pairings require an explicit hook or a `CryptoFact` matching the operation and arguments. A signature fact with `.boolean false` models an invalid signature; a missing fact supplies no answer. Proving that a call needs a positive verification result does not prove unforgeability.

For scope and reproducible host comparisons, see the [verification evidence](https://github.com/tomerweller/sorolang/blob/main/spec/lean-manifest.md).
