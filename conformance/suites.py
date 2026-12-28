"""Run conformance tests and require the complete set of passing names."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from paired import NATIVE, SUPPLEMENTAL, meter_env, read_runs, report
from upstream import ROOT, STELLAR_MODULES


def evidence_path(suite, filename=""):
    # Rust creates files exclusively. Keep the directory through validation
    # and artifact upload, even when another invocation starts in this checkout.
    root = ROOT / "target/benchmarks"
    root.mkdir(parents=True, exist_ok=True)
    path = Path(tempfile.mkdtemp(prefix=f"{suite}-", dir=root)) / filename
    print(f"{suite} evidence: {path}", flush=True)
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as file:
            print(f"{suite}={path.relative_to(ROOT)}", file=file)
    return path


def run_tests(expected, *args, env=None):
    result = subprocess.run(
        ["cargo", "test", "--locked", *args],
        cwd=ROOT, env=env,
        text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout, flush=True)
    result.check_returncode()
    # Each binary prints its captured observations before its result summary.
    passed = [line.removeprefix("test ").removesuffix(" ... ok")
              for binary in result.stdout.split("\ntest result: ")
              for line in binary.partition("\nsuccesses:\n")[0].splitlines()
              if line.startswith("test ") and line.endswith(" ... ok")]
    if sorted(passed) != sorted(expected):
        raise ValueError(f"expected tests {sorted(expected)}, passed {sorted(passed)}")
    return passed


def run_meter(path, selection=None):
    env = meter_env(path)
    if selection is not None:
        env["SORO_METER_CASE"], env["SORO_METER_LOCAL"] = selection
    run_tests(["paired_invocations"], "-p", "soro-conformance", "--lib", "--", "--exact", "--ignored",
              "--show-output", "--test-threads=1", "paired_invocations", env=env)


def native_journal():
    path = evidence_path("native", "native-costs.jsonl")
    run_meter(path)
    return path


def supplemental():
    directory = evidence_path("supplemental")
    failures = []
    for name, (case, label) in SUPPLEMENTAL.items():
        path = directory / f"{name}.jsonl"
        try:
            run_meter(path, (case, label))
            run, = read_runs(path, NATIVE, case, local=label)
            report(run)
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            error.add_note(name)
            failures.append(error)
    if failures:
        raise ExceptionGroup("failed supplemental comparisons", failures)


def check(suite):
    if suite == "supplemental":
        return supplemental()
    if suite == "graphs":
        tests = ["children::paired_child_roles", "children::sibling::paired_sdk_sibling"]
    elif suite in ("matched", "differential"):
        tests = [f"abi::metadata::{suite}_metadata"]
    else:
        raise SystemExit("expected matched, differential, graphs or supplemental")
    env = dict(os.environ, SORO_STELLAR_MODULES=" ".join(STELLAR_MODULES))
    env.pop("SORO_METER_CASE", None)
    run_tests(tests, "-j2", "-p", "soro-conformance", "--lib", "--",
              "--exact", "--ignored", "--show-output", "--test-threads=1", *tests, env=env)


if __name__ == "__main__":
    check(sys.argv[1])
