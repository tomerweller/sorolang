"""Combine successful Certora matrix jobs for the required check and docs."""
import json
import os
from pathlib import Path
import sys

from verify_ci import EXPECTED_COVERAGE, MUTANT_REPORT, expected_mutant_rules, unique


def reports():
    counts = {}
    for path in Path("target/verification").glob("*/report.json"):
        report = json.loads(path.read_text())
        if report["contract"] != path.parent.name:
            raise ValueError(f"wrong contract in {path}")
        counts[report["contract"]] = len(report["certora"]["rules"])
    return counts


def aggregate(outputs):
    # Each whole bundle has already passed prove_bundle's exact rule, witness
    # and process checks. Require the exact partition, not just a total count.
    expected = {"pausable": {}, "other": {}, "controls": "passed",
                "mutations": expected_mutant_rules()}
    for contract, _, rules, _ in EXPECTED_COVERAGE.values():
        suite = "pausable" if contract == "PausableToken" else "other"
        expected[suite][contract] = rules
    actual = {suite: json.loads(value, object_pairs_hook=unique) for suite, value in outputs.items()}
    if actual != expected:
        raise ValueError(f"incomplete verification: expected {expected}, got {actual}")
    locks = sorted(str(Path(source).with_suffix(".spec.lock")) for source in EXPECTED_COVERAGE)
    rules = sum(actual["pausable"].values()) + sum(actual["other"].values())
    return {"count": len(locks), "rules": rules, "specs": locks}


if __name__ == "__main__":
    key = sys.argv[1]
    if key == "aggregate":
        key = "models"
        value = aggregate(json.loads(os.environ["SUITES"], object_pairs_hook=unique))
    elif key == "controls":
        value = "passed"
    elif key == "mutations":
        value = json.loads(MUTANT_REPORT.read_text(), object_pairs_hook=unique)
    elif key in ("pausable", "other"):
        value = reports()
    else:
        raise ValueError(key)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"{key}={json.dumps(value)}", file=out)
