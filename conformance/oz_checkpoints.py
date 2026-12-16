"""Run supplemental governor token histories against the pinned SDK WASM."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from replay import CASES
from upstream import PINS, REFERENCE, ROOT, cache_matches, tool_stamp

CASE = "examples/fungible-governor/token"
ACCOUNT = "env::address(6)"
HISTORIES = (
    (f"'DelegateCheckpoint', {ACCOUNT}", f"get_votes_at_checkpoint({ACCOUNT}, "),
    ("'TotalSupplyCheckpoint'", "get_total_supply_at_checkpoint("),
)


def check_latest(count, ledger, votes):
    yield f"assert env::read('Persistent', env::vec('NumCheckpoints', {ACCOUNT})) == {count}"
    yield f"assert env::read('Instance', env::vec('NumTotalSupplyCheckpoints')) == {count}"
    for key, _ in HISTORIES:
        yield (f"assert env::read('Persistent', env::vec({key}, {count - 1})) == "
               f"env::map('ledger', {ledger}, 'votes', {votes}u128)")


def minted():
    """Build real history. Leave a gap between ledgers for intermediate queries."""
    yield "env::mock_auth()"
    yield "env::ledger(100, 0u64)"
    yield "assert env::init(env::address(1)) == unit"
    yield f"assert mint({ACCOUNT}, 1i128) == unit"
    yield f"assert delegate({ACCOUNT}, {ACCOUNT}) == unit"
    for i in range(1, 1025):
        yield f"env::ledger({100 + 2 * i}, 0u64)"
        yield f"assert mint({ACCOUNT}, 1i128) == unit"
        if i & (i - 1) == 0:
            yield f"assert get_votes_at_checkpoint({ACCOUNT}, 100) == 1u128"
    # A second mint at ledger 2148 replaces, rather than appends, both records.
    yield f"assert mint({ACCOUNT}, 7i128) == unit"
    yield "env::ledger(2150, 0u64)"
    for key, method in HISTORIES:
        for ledger, votes in [(99, 0), (101, 1), (2146, 1024), (2148, 1032), (2149, 1032)]:
            yield f"assert {method}{ledger}) == {votes}u128"
        yield f"assert env::fails({method}2150)) == env::error(4100)"
        # The first and last records were extended at ledgers 102 and 2148.
        yield f"assert env::ttl('Persistent', env::vec({key}, 0)) == 516352"
        yield f"assert env::ttl('Persistent', env::vec({key}, 1024)) == 518398"
    yield f"assert env::ttl('Persistent', env::vec('NumCheckpoints', {ACCOUNT})) == 516352"
    yield from check_latest(1025, 2148, 1032)


def sparse():
    """Construct only the live footprint of a restored, maximally deep search."""
    # Host 30.0.1 checks sequence + max_entry_ttl - 1 fits in u32.
    sequence = 2**32 - 6_312_000
    count = sequence - 1  # One checkpoint per prior positive ledger.
    yield "env::mock_auth()"
    yield f"env::ledger({count}, 0u64)"
    yield "assert env::init(env::address(1)) == unit"
    yield f"assert mint({ACCOUNT}, {count}i128) == unit"
    yield f"assert delegate({ACCOUNT}, {ACCOUNT}) == unit"
    # Reproduce the pinned upper-midpoint search for the penultimate record.
    low, high = 0, count - 1
    path = []
    while low < high:
        mid = high - (high - low) // 2
        path.append(mid)
        if mid <= count - 2:
            low = mid
        else:
            high = mid - 1
    if len(path) != 32 or low != count - 2:
        raise ValueError("expected a 32-step checkpoint lookup")
    yield f"env::store('Persistent', env::vec('NumCheckpoints', {ACCOUNT}), {count})"
    yield f"env::store('Instance', env::vec('NumTotalSupplyCheckpoints'), {count})"
    for key, _ in HISTORIES:
        for i in sorted({0, count - 1, *path}):
            yield (f"env::store('Persistent', env::vec({key}, {i}), "
                   f"env::map('ledger', {i + 1}, 'votes', {i + 1}u128))")
    yield f"assert mint({ACCOUNT}, 7i128) == unit"
    yield f"env::ledger({sequence}, 0u64)"
    yield from check_latest(count, count, count + 7)
    for key, method in HISTORIES:
        yield f"assert {method}{count - 1}) == {count - 1}u128"
        yield f"assert {method}{count}) == {count + 7}u128"
        yield f"assert env::fails({method}{sequence})) == env::error(4100)"
        yield f"assert env::ttl('Persistent', env::vec({key}, {count - 1})) == 518399"
        yield f"assert env::ttl('Persistent', env::vec({key}, {count - 2})) == 518400"


def build_runner():
    result = subprocess.check_output(
        ["cargo", "test", "--locked", "-j2", "--lib", "--no-run", "--message-format=json"],
        cwd=ROOT, text=True)
    runner, = [row["executable"] for row in map(json.loads, result.splitlines()) if row.get("executable")]
    return Path(runner)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", choices=["minted", "sparse"])
    parser.add_argument("--runner", type=Path, help="prebuilt cargo test --lib executable")
    args = parser.parse_args()
    refs = REFERENCE / "matched"
    artifacts = [refs / case / "reference.wasm" for case, _, _ in CASES["oz"]]
    if not cache_matches(refs / ".stamp-oz", tool_stamp(PINS["oz"][1], CASES["oz"]), artifacts):
        raise SystemExit("Run the pinned OpenZeppelin replay first")
    runner = args.runner.resolve() if args.runner else build_runner()
    label = "local::governor_checkpoints_" + args.history
    checks = minted() if args.history == "minted" else sparse()
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as directory:
        work = Path(directory)
        (work / "target").mkdir()
        (work / "target/reference").symlink_to(REFERENCE)
        for name in ["conformance", "packages"]:
            (work / name).symlink_to(ROOT / name)
        examples = Path("examples/openzeppelin")
        shutil.copytree(ROOT / examples, work / examples)
        tests = work / examples / "governance/governance_token.test.soro"
        with tests.open("a") as f:
            print(f'\ntest "{label}" {{', file=f)
            for check in checks:
                print("    " + check, file=f)
            print("}", file=f)
        result = subprocess.run(
            [runner, "paired_invocations", "--ignored", "--nocapture", "--test-threads=1"],
            cwd=work, stdout=subprocess.PIPE, text=True,
            env=dict(os.environ, SORO_STRICT_PARITY="1", SORO_METER_CASE=CASE,
                     SORO_METER_LOCAL=label, RUST_TEST_THREADS="1"))
        print(result.stdout, end="")
        result.check_returncode()
        if f'PAIRED {CASE} "{label}"' not in result.stdout:
            raise SystemExit(f"Runner did not measure {label}")


if __name__ == "__main__":
    main()
