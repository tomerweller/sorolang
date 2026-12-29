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

1. For a storage change, inspect the encoded key, storage class, index and value types. The audit lock includes the named types reachable from those indices and values, so a nested field or enum change appears in the diff. Test a read from existing storage before accepting the change. For events with map data, check each field name against its value. Reordering fields of the same type can change which key receives each value. `soro audit --lock` replaces the static baseline.
2. For a changed postcondition, inspect `soro verify --infer` alongside the old `.spec.lock`. Add an independent assertion if the new guarantee merely describes the implementation. Review skips and reachability before `soro verify --lock`. Both commands require the prover and skip host and audit checks. If you accept the [bundle-wide `i128` bound](/verification/host/#domain-bounds-and-unmodeled-host-functions), pass `--bounded-i128` consistently across proof runs and locks.
3. Rerun `soro verify` and review both lock diffs. Archive [reports and failing inputs](/testing/#read-the-report-and-retain-failures) before another run overwrites them. A missing baseline cannot detect drift.

If Soro rejects an audit lock's format, regenerate it from the previously reviewed sources and imports. Inspect environment reads and dynamic calls before running `soro audit --lock`. Editing the header by hand can hide changes to those effects.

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
