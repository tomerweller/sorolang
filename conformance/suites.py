"""Run conformance tests and require the complete set of passing names."""
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from paired import NATIVE, SUPPLEMENTAL, meter_env, read_runs, report
from upstream import ROOT, STELLAR_MODULES


@contextmanager
def evidence_path(suite, filename=""):
    # Rust creates files exclusively. Keep the directory through validation
    # and artifact upload, even when another invocation starts in this checkout.
    root = ROOT / "target/benchmarks"
    root.mkdir(parents=True, exist_ok=True)
    path = Path(tempfile.mkdtemp(prefix=f"{suite}-", dir=root)) / filename
    print(f"{suite} evidence: {path}", flush=True)
    try:
        yield path
    finally:
        # A failed test can leave useful partial evidence. A failed build
        # may never start the writer, so there is nothing for CI to upload.
        if (output := os.environ.get("GITHUB_OUTPUT")) and (
                path.is_file() if filename else any(p.is_file() for p in path.iterdir())):
            with open(output, "a") as file:
                print(f"{suite}={path.relative_to(ROOT)}", file=file)


@contextmanager
def attempt(failures, name):
    """Keep independent checks running, including after a script's SystemExit."""
    try:
        yield
    except (Exception, SystemExit) as error:
        error.add_note(name)
        failures.append(error)


def run_tests(expected, *args, env=None, runner=None, cwd=None):
    command = [runner] if runner else ["cargo", "test", "--locked"]
    result = subprocess.run(
        [*command, *args],
        cwd=cwd or ROOT, env=env,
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


def run_meter(path, selection=None, *, runner=None, cwd=None, test="paired_invocations"):
    env = meter_env(path)
    if selection is not None:
        env["SORO_METER_CASE"], env["SORO_METER_LOCAL"] = selection
    args = () if runner else ("-p", "soro-conformance", "--lib", "--")
    run_tests([test], *args, "--exact", "--ignored", "--show-output", "--test-threads=1", test,
              env=env, runner=runner, cwd=cwd)


def native_journal():
    with evidence_path("native", "native-costs.jsonl") as path:
        run_meter(path)
    return path


def supplemental():
    failures = []
    with evidence_path("supplemental") as directory:
        for name, (case, label) in SUPPLEMENTAL.items():
            path = directory / f"{name}.jsonl"
            with attempt(failures, name):
                run_meter(path, (case, label))
                run, = read_runs(path, NATIVE, case, local=label)
                report(run)
    if failures:
        raise BaseExceptionGroup("failed supplemental comparisons", failures)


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
