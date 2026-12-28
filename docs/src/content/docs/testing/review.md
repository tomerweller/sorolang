---
title: Reviewing a change
description: Turn a changed requirement, audit finding or proof gap into a repeatable regression check.
---

## Compare two ways to reach the same state

Suppose splitting a deposit should preserve the final balance. Compare related inputs to one implementation (a **metamorphic test**). This is different from replaying the same inputs against two implementations with `--reference`.

```soro
contract Deposits {
    instance balance: u32
    pub fn deposit(amount: u32) -> u32 {
        let next = (read balance ?? 0) + amount
        write balance = next
        return next
    }
}
```

```soro companion
test "splitting a deposit preserves the balance" (a: u32, b: u32) {
    assume a <= 4294967295 - b
    let together = deposit(a + b)
    reset()
    assert deposit(a) == a
    assert deposit(b) == together
}
```

Run `soro test`. `reset()` gives the split deposits a fresh host but retains `together`. The assumption excludes overflow. If each call charges a fee, this relation is wrong: write the expected fee into the comparison. Keep a separate example for overflow.

## Exercise a dependency failure

Start with the [mock and malformed response examples](/test-reference/#multiple-contracts-and-mocks). Replace the malformed response with `'reject'` and check the caller's error. Try `'noop'` for a unit-returning transfer. A successful return need not move any funds. Deploy the real dependency and compare balances before and after the transfer to check settlement. For a failed call, check the retained state and the exact error independently.

## Review both baselines

From a project containing `main.soro`:

```sh
soro analyze
soro audit
soro verify --quick
soro verify
```

1. For a changed storage key, inspect the encoded key, storage class and index types. Test a read from existing storage before accepting the change. `soro audit --lock` replaces the static baseline.
2. For a changed postcondition, inspect `soro verify --infer` alongside the old `.spec.lock`. Add an independent assertion if the new guarantee merely describes the implementation. Review skips and reachability before `soro verify --lock`. Both commands require the prover and skip host and audit checks. If you accept the [bundle-wide `i128` bound](/verification/host/#domain-bounds-and-unmodeled-host-functions), pass `--bounded-i128` consistently across proof runs and locks.
3. Rerun `soro verify` and review both lock diffs. Archive [reports and failing inputs](/testing/#read-the-report-and-retain-failures) before another run overwrites them. A missing baseline cannot detect drift.

## Upgrade an audit lock

Version 3 records `env(self)` for `deployed_address` and `host::deploy`. Version 2 could miss the removal of a dependency on the current contract address. Unversioned locks could also miss changes to ledger reads. Editing the header by hand can hide these changes.

1. Restore the previously reviewed contract and its imports. Change any calls to the old deployment built-in to `host::deploy`, leaving calls to declared functions unchanged. Run `soro audit` with the current compiler. It prints the review and rejects the old lock.
2. Replace calls to removed built-ins with [collection syntax and casts](/library/collections/), such as `key in map` for `contains(map, key)` and `x as i128` for `wide(x)`. `in` evaluates the key first. A call to one of the old names now always means a function you declare. Test the intended behavior before relocking.
3. Inspect the environment reads and dynamic calls. Run `soro audit --lock` on those reviewed sources and save the regenerated `.audit.lock` separately from the proposed code changes.
4. Apply the proposed changes with the regenerated lock in place. Run `soro audit` and `soro verify --quick` to check for drift. If the reviewed sources are unavailable, review the full contract and its imports before establishing a new baseline.

## What the repository checks

| Evidence | Pull requests | Pushes to main | Reproduce locally |
| --- | --- | --- | --- |
| Rust tests, companion discovery and imported names | Every PR | Yes | `cargo test --locked` |
| Executable reference and site links | Every PR | Reference workflow via CI | Build the CLI, then run `npm --prefix docs run check` and `npm --prefix docs run build` |
| Locked proofs, reachability and negative controls | Selected inputs including compiler, library, contract and proof locks | Yes | `python3 tests/verify_ci.py` and `cargo test --locked --test certora -- --ignored` |
| Differential runs, SDK replay and resource comparisons | Selected compiler, contract, inventory and comparison inputs | Yes | [Conformance setup](https://github.com/tomerweller/sorolang/tree/main/conformance) |
| PageBook SDK replay | Every PR | Yes | `python3 examples/pagebook/replay.py` |

The [workflow filters](https://github.com/tomerweller/sorolang/blob/main/.github/workflows/ci.yml) select jobs, not proof coverage for every contract. A passing imported-name inventory does not establish that all upstream assertions ran. The [local Sunbeam probe](https://github.com/tomerweller/sorolang/tree/main/correctness/sunbeam) is separate from CI.

**Mutation** has three meanings here. Deep verification edits a contract to assess its tests. The proof suite deliberately changes obligations and checks the expected verdict changes. Compiler mutation tests edit the compiler and require targeted regressions to fail. See [verification status](/verification/status/) and the [contributor test guide](https://github.com/tomerweller/sorolang/blob/main/tests/README.md) for evidence and commands.
