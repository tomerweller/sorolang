"""Run supplemental governor token histories against the pinned SDK WASM."""

import argparse
import json
import os
from pathlib import Path
import re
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


# Host 30.0.1 checks sequence + max_entry_ttl - 1 fits in u32.
LAST_LEDGER = 2**32 - 6_312_000


def seed(count, key, first=1, step=1):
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
    if low != count - 2 or (count == LAST_LEDGER - 1 and len(path) != 32):
        raise ValueError("unexpected checkpoint search path")
    if key == HISTORIES[0][0]:
        yield f"env::store('Persistent', env::vec('NumCheckpoints', {ACCOUNT}), {count})"
    else:
        yield f"env::store('Instance', env::vec('NumTotalSupplyCheckpoints'), {count})"
    for i in sorted({0, count - 1, *path}):
        yield (f"env::store('Persistent', env::vec({key}, {i}), "
               f"env::map('ledger', {first + step * i}, 'votes', {i + 1}u128))")


def sparse():
    """Construct only the live footprint of a restored, maximally deep search."""
    count = LAST_LEDGER - 1  # One checkpoint per prior positive ledger.
    yield "env::mock_auth()"
    yield f"env::ledger({count}, 0u64)"
    yield "assert env::init(env::address(1)) == unit"
    yield f"assert mint({ACCOUNT}, {count}i128) == unit"
    yield f"assert delegate({ACCOUNT}, {ACCOUNT}) == unit"
    for key, _ in HISTORIES:
        yield from seed(count, key)
    yield f"assert mint({ACCOUNT}, 7i128) == unit"
    yield f"env::ledger({LAST_LEDGER}, 0u64)"
    yield from check_latest(count, count, count + 7)
    for key, method in HISTORIES:
        yield f"assert {method}{count - 1}) == {count - 1}u128"
        yield f"assert {method}{count}) == {count + 7}u128"
        yield f"assert env::fails({method}{LAST_LEDGER})) == env::error(4100)"
        yield f"assert env::ttl('Persistent', env::vec({key}, {count - 1})) == 518399"
        yield f"assert env::ttl('Persistent', env::vec({key}, {count - 2})) == 518400"


def boundary(count, key, method):
    first, step, sequence = (100, 2, 2150) if count == 1025 else (1, 1, count + 1)
    yield "env::mock_auth()"
    yield f"env::ledger({sequence}, 0u64)"
    yield "assert env::init(env::address(1)) == unit"
    yield from seed(count, key, first, step)
    last = first + step * (count - 1)
    yield f"assert {method}{last - step}) == {count - 1}u128"
    yield f"assert {method}{first - 1}) == 0u128"
    yield f"assert {method}{last}) == {count}u128"
    if step > 1:
        yield f"assert {method}{last - 1}) == {count - 1}u128"
    yield f"assert env::ttl('Persistent', env::vec({key}, {count - 2})) == 518400"


def scenarios(history):
    account, supply = "get_votes_at_checkpoint", "get_total_supply_at_checkpoint"
    if history == "boundaries":
        for count in (1025, 4095, 518400, 6311999, LAST_LEDGER - 1):
            for (key, method), op in zip(HISTORIES, (account, supply), strict=True):
                yield f"{op}_{count}", boundary(count, key, method), [
                    "__constructor", *[op] * (4 if count == 1025 else 3)]
        return
    expected = ["__constructor", "mint", "delegate"]
    if history == "minted":
        # One lookup after each power of two additional mints.
        for mints in (1, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512):
            expected.extend(["mint"] * mints + [account])
        yield history, minted(), expected + ["mint"] + [account] * 6 + [supply] * 6
    else:
        yield history, sparse(), expected + ["mint"] + [account] * 3 + [supply] * 3


def check_inventory(output, label, methods):
    rows = []
    for line in output.splitlines():
        if f'"{label}"' not in line:
            continue
        match = re.fullmatch(
            rf'(CONSTRUCTOR|PAIRED) {re.escape(CASE)} "{label}" #(\d+) (\w+) \d+ \d+ '
            r'(\[.*?\]) (\[.*?\])', line)
        if not match:
            raise SystemExit(f"Unexpected measurement: {line}")
        kind, index, op, a, b = match.groups()
        if len(json.loads(a)) != 16 or len(json.loads(b)) != 16:
            raise SystemExit(f"Incomplete cost vectors: {line}")
        rows.append((kind, int(index), op))
    expected = [("CONSTRUCTOR" if i == 0 else "PAIRED", i, op) for i, op in enumerate(methods)]
    if rows != expected:
        raise SystemExit(f"{label}: unexpected operation sequence ({len(rows)}/{len(expected)} rows)")


def build_runner():
    result = subprocess.check_output(
        ["cargo", "test", "--locked", "-j2", "--lib", "--no-run", "--message-format=json"],
        cwd=ROOT, text=True)
    runner, = [row["executable"] for row in map(json.loads, result.splitlines()) if row.get("executable")]
    return Path(runner)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", choices=["minted", "sparse", "boundaries"])
    parser.add_argument("--runner", type=Path, help="prebuilt cargo test --lib executable")
    args = parser.parse_args()
    refs = REFERENCE / "matched"
    artifacts = [refs / case / "reference.wasm" for case, _, _ in CASES["oz"]]
    if not cache_matches(refs / ".stamp-oz", tool_stamp(PINS["oz"][1], CASES["oz"]), artifacts):
        raise SystemExit("Run the pinned OpenZeppelin replay first")
    runner = args.runner.resolve() if args.runner else build_runner()
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as directory:
        work = Path(directory)
        (work / "target").mkdir()
        (work / "target/reference").symlink_to(REFERENCE)
        for name in ["conformance", "packages"]:
            (work / name).symlink_to(ROOT / name)
        examples = Path("examples/openzeppelin")
        shutil.copytree(ROOT / examples, work / examples)
        tests = work / examples / "governance/governance_token.test.soro"
        original = tests.read_text()
        for name, checks, methods in scenarios(args.history):
            label = "local::governor_checkpoints_" + name
            body = "\n".join("    " + check for check in checks)
            tests.write_text(original + f'\ntest "{label}" {{\n{body}\n}}\n')
            result = subprocess.run(
                [runner, "paired_invocations", "--ignored", "--nocapture", "--test-threads=1"],
                cwd=work, stdout=subprocess.PIPE, text=True,
                env=dict(os.environ, SORO_STRICT_PARITY="1", SORO_METER_CASE=CASE,
                         SORO_METER_LOCAL=label, RUST_TEST_THREADS="1"))
            print(result.stdout, end="")
            result.check_returncode()
            check_inventory(result.stdout, label, methods)


if __name__ == "__main__":
    main()
