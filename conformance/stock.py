"""Stock-host observations are separate from exact differential totals."""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import tomllib
from itertools import zip_longest
from pathlib import Path

from paired import unique
from upstream import PINS, ROOT

REVISION = "53536cff84f45f2a436f00afd3a9e7eb208cc783"
INSTANCE = "3c22913ac813dc98dc96286c65e129be3abfa22e6787800ec89efbc5b9ee5809"
DEPLOYER = "ab73cee2e10a2d800af1fe7345f2102126eecdf434e6f67e92c78117ac9968b3"
CPU = 100_000_000
MEMORY = 40 * 1024 * 1024


def expected(outcome, before, after, auth):
    success = not outcome.startswith("Error(")
    return dict(outcome=outcome, success=success, effects=dict(
        target="7e622eccd6f44c3fb09142c5380fbd55e1559fcae063f36b8ed1127da7053e62",
        ledger=0, code_ttl=4095, before=before, after=after, auth=auth,
        events=[], upgrade=None, rollback=not success))


def validate(suite, pins, spec, row):
    case, ordinal, operation, args, left, right = spec
    if not isinstance(row, dict) or not all(isinstance(row.get(s), dict) for s in ("soro", "sdk")):
        return "MISMATCH"
    sides = [row.get(k, {}) for k in ("soro", "sdk")]
    vectors = [s.get("costs") for s in sides]
    if not all(isinstance(v, list) and len(v) == 16 and
               all(type(n) is int and 0 <= n < 2**63 for n in v) and
               v[0] > 0 and 0 < v[1] <= MEMORY and v[12] > 0 for v in vectors):
        return "MISMATCH"
    if any(s > r for s, r in zip(*vectors)):
        return "MISMATCH"
    for oracle, costs in zip((left, right), vectors):
        exhausted = oracle["outcome"] == "Error(Budget(ExceededLimit))"
        if (costs[0] > CPU) != exhausted or (exhausted and suite != "alloc"):
            return "MISMATCH"
    want = dict(version=1, kind="call", suite=suite,
                case=case, ordinal=ordinal, operation=operation, input=args,
                soro=dict(left, sha256=pins[0], costs=vectors[0]),
                sdk=dict(right, sha256=pins[1], costs=vectors[1]))
    # Strict JSON equality: neither missing fields nor e.g. 1 for true.
    if json.dumps(want, sort_keys=True) != json.dumps(row, sort_keys=True):
        return "MISMATCH"
    return "EXACT" if left == right else "APPROVED_DIFFERENCE"


def observations(path):
    # Keep a bad line at its original position so later calls are still checked.
    def invalid_number(value):
        raise ValueError(f"expected integer, got {value}")

    with path.open("rb") as file:
        for line in file:
            try:
                if line.endswith(b"\n"):
                    yield json.loads(line.decode(), object_pairs_hook=unique,
                                     parse_float=invalid_number, parse_constant=invalid_number)
                    continue
            except ValueError:
                pass
            yield {"malformed": line.decode(errors="replace")}


def report(suite, pins, specs, rows, output):
    counts = {"EXACT": 0, "APPROVED_DIFFERENCE": 0, "MISMATCH": 0}
    for spec, row in zip_longest(specs, rows):
        disposition = validate(suite, pins, spec, row) if spec else "MISMATCH"
        counts[disposition] += 1
        print(json.dumps(dict(
            version=1, kind="comparison",
            suite=suite, reference_role="unchanged Stellar SDK", revision=REVISION,
            host="30.0.1", protocols=[30, 30], cpu_limit=CPU, memory_limit=MEMORY,
            disposition=disposition, actual=row,
            expected=None if not spec else dict(
                case=spec[0], ordinal=spec[1], operation=spec[2], input=spec[3],
                soro=dict(spec[4], sha256=pins[0]), sdk=dict(spec[5], sha256=pins[1]))
        )), file=output)
    print(f"{suite}: " + ", ".join(f"{n} {k}" for k, n in counts.items()))
    return bool(rows) and not counts["MISMATCH"]


def run(suite, pins, specs, test, **env):
    root = ROOT / "target/stock"
    root.mkdir(parents=True, exist_ok=True)
    name = env.get("ACCOUNT_CASE", suite).removeprefix("local::")
    directory = Path(tempfile.mkdtemp(prefix=f"{name}-", dir=root))
    print(f"Stock evidence: {directory}", flush=True)
    path = directory / f"{name}.jsonl"
    host = [p["version"] for p in tomllib.loads((ROOT / "Cargo.lock").read_text())["package"]
            if p["name"] == "soroban-env-host"]
    reference = ROOT / f"target/reference/matched/{suite}/reference.wasm"
    with (directory / f"{name}-report.jsonl").open("x") as output:
        if (host != ["30.0.1"] or PINS["stellar"][1] != REVISION or not reference.is_file() or
                hashlib.sha256(reference.read_bytes()).hexdigest() != pins[1]):
            print(f"MISMATCH: {suite} host or reference changed", file=sys.stderr)
            return report(suite, pins, specs, [], output)
        result = subprocess.run(
            ["cargo", "test", "--locked", "--lib", f"test_runner::meter::{test}",
             "--", "--exact", "--ignored", "--test-threads=1"],
            cwd=ROOT, env=dict(os.environ, SORO_STOCK_EVIDENCE=str(directory), **env))
        rows = list(observations(path)) if path.is_file() else []
        return report(suite, pins, specs, rows, output) and result.returncode == 0
