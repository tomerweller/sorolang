"""Combine successful Certora matrix jobs for the required check and docs."""
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.request import Request, urlopen

from verify_ci import EXPECTED_COVERAGE, MUTANT_REPORT, expected_mutant_rules, unique


LOCKED_DIRS = {Path(source).parent for source in EXPECTED_COVERAGE}


def needs_proofs(path):
    p = Path(path)
    if p.parts[0] in {"src", "stdlib", "crates", ".cargo"} or path.startswith(("tests/certora/", ".github/actions/")):
        return True
    if path in {"Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.rs",
                ".github/workflows/ci.yml", "tests/certora.rs", "tests/verify_ci.py",
                "tests/proof_ci.py", "tests/test_proof_ci.py", "tests/changes_ci.py",
                "tests/test_changes_ci.py"}:
        return True
    if p.parts[0] not in {"examples", "packages"}:
        return False
    # Additions and deletions change the inventory even outside known roots.
    if path.endswith(".spec.lock") or p.name == "soro.build.json":
        return True
    if p.parts[0] == "examples":
        return any(directory in p.parents for directory in LOCKED_DIRS)
    # Keep whole package families for the token and exchange imports.
    return p.parent == Path("packages") or p.parts[1] in {"openzeppelin", "exchange", "stellar"}


def previous_run(api, repo, head, tree):
    """Only trust a completed owner PR run on the merged head and exact tested tree."""
    owner = repo.split("/")[0]
    runs = api(f"actions/workflows/ci.yml/runs?event=pull_request&status=success&head_sha={head}")
    for run in runs["workflow_runs"][:3]:
        if (run["head_sha"] != head or run["event"] != "pull_request"
                or run["conclusion"] != "success" or run["path"] != ".github/workflows/ci.yml"
                or run["head_repository"]["full_name"] != repo
                or run["actor"]["login"] != owner or run["triggering_actor"]["login"] != owner):
            continue
        run_id = int(run["id"])
        jobs = api(f"actions/runs/{run_id}/attempts/{int(run['run_attempt'])}/jobs?per_page=100")
        successful = {job["name"]: job for job in jobs["jobs"] if job["conclusion"] == "success"}
        if not all(f"certora ({suite})" in successful
                   for suite in ("pausable", "mutations", "other", "controls")):
            continue
        for step in successful.get("proofs", {}).get("steps", []):
            if step["name"] == f"Verified tree {tree}" and step["conclusion"] == "success":
                return run_id


def previous():
    repo = os.environ["GITHUB_REPOSITORY"]

    def api(path):
        request = Request(f"https://api.github.com/repos/{repo}/{path}",
                          headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"]})
        with urlopen(request, timeout=10) as response:
            return json.load(response)

    tree, *parents = subprocess.check_output(
        ["git", "show", "-s", "--format=%T %P", "HEAD"], text=True).split()
    if len(parents) == 2:
        try:
            return previous_run(api, repo, parents[1], tree)
        except (OSError, ValueError, KeyError, TypeError) as exc:
            print(f"Proof lookup failed ({exc}); running fresh proofs")


def reports():
    counts = {}
    for path in Path("target/verification").glob("*/report.json"):
        report = json.loads(path.read_text())
        if report["contract"] != path.parent.name:
            raise ValueError(f"wrong contract in {path}")
        counts[report["contract"]] = len(report["certora"]["rules"])
    return counts


def aggregate(outputs, result="success", reuse=None):
    if reuse:
        if result != "skipped" or os.environ["GITHUB_EVENT_NAME"] != "push":
            raise ValueError("unexpected proof reuse")
        print(f"Verified in https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{reuse}")
        return models(int(reuse))
    if result != "success":
        raise ValueError(f"Certora jobs: {result}")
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
    return models(int(os.environ["GITHUB_RUN_ID"]))


def models(run):
    locks = sorted(str(Path(source).with_suffix(".spec.lock")) for source in EXPECTED_COVERAGE)
    rules = sum(entry[2] for entry in EXPECTED_COVERAGE.values())
    return {"count": len(locks), "rules": rules, "specs": locks, "run": run}


if __name__ == "__main__":
    key = sys.argv[1]
    if key == "previous":
        run = previous()
        if run:
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print(f"run={run}", file=out)
        sys.exit()
    elif key == "aggregate":
        key = "models"
        value = aggregate(json.loads(os.environ["SUITES"], object_pairs_hook=unique),
                          os.environ["RESULT"], os.environ.get("REUSE"))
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
