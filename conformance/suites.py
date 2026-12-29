"""Run conformance tests and require the complete set of passing names."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from paired import NATIVE, SUITES, SUPPLEMENTAL, check_suite, check_supplemental, meter_env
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
        if isinstance(error, SystemExit):
            # Preserve termination signals from scratch. An ordinary script
            # failure must remain catchable when a nested suite groups it.
            if isinstance(error.code, int) and error.code >= 128:
                raise
            cause = error
            error = RuntimeError(str(cause))
            error.__cause__ = cause
        error.add_note(name)
        failures.append(error)


def passed_tests(output, *, targets=1, filtered=False):
    """Require one complete libtest run per target, including empty library targets."""
    names = []
    runs = 0
    count = None
    for line in output.splitlines():
        if not line:
            continue
        if line.startswith("running "):
            header = re.fullmatch(r"running (\d+) tests?", line)
            if count is not None or not header:
                raise ValueError(f"unexpected libtest header: {line}")
            count = int(header[1])
            start = len(names)
            captured = False
        elif count is None:
            raise ValueError(f"unexpected output outside libtest run: {line}")
        elif line.startswith("test result:"):
            summary = re.fullmatch(
                rf"test result: ok\. {count} passed; 0 failed; 0 ignored; 0 measured; "
                r"(\d+) filtered out; finished in \d+\.\d+s", line)
            if not summary or len(names) - start != count or (not filtered and int(summary[1])):
                raise ValueError(f"incomplete libtest run: {line}")
            runs += 1
            count = None
        elif line == "successes:":
            # --show-output prints arbitrary captured text before the summary.
            captured = True
        elif not captured:
            if match := re.fullmatch(r"test (.+) \.\.\. ok", line):
                names.append(match[1])
            elif not re.fullmatch(r"test .+ has been running for over \d+ seconds", line):
                raise ValueError(f"unexpected libtest result: {line}")
    if count is not None or runs != targets or len(set(names)) != len(names):
        raise ValueError(f"expected {targets} complete libtest runs with unique tests, got {runs}: {names}")
    return names


def run_tests(expected, *args, env=None, runner=None, cwd=None):
    command = [runner] if runner else ["cargo", "test", "--locked"]
    result = subprocess.run(
        [*command, *args],
        cwd=cwd or ROOT, env=env,
        text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout, flush=True)
    result.check_returncode()
    expected = sorted(expected)
    cargo, harness = ((), args) if runner else (args, ())
    if "--" in args:
        split = args.index("--")
        cargo, harness = args[:split], args[split + 1:]
    targets = cargo.count("--test") + cargo.count("--lib") or 1
    filtered = "--ignored" in harness or ("--exact" in harness and any(name in harness for name in expected))
    passed = passed_tests(result.stdout, targets=targets, filtered=filtered)
    if not expected or sorted(passed) != expected:
        raise ValueError(f"expected tests {expected}, passed {sorted(passed)}")
    return passed


def run_meter(path, case=None, local=None, *, runner=None, cwd=None, test="paired_invocations", release=False):
    env = meter_env(path)
    if case:
        env["SORO_METER_CASE"] = case
    if local:
        env["SORO_METER_LOCAL"] = local
    args = () if runner else (*(["--release"] if release else []), "-p", "soro-conformance", "--lib", "--")
    run_tests([test], *args, "--exact", "--ignored", "--show-output", "--test-threads=1", test,
              env=env, runner=runner, cwd=cwd)


def native_journal():
    with evidence_path("native", "native-costs.jsonl") as path:
        run_meter(path)
    return path


def measure(suite):
    """Record one suite's paired calls, then check the journal."""
    profiles, case = SUITES[suite]
    optimized = profiles != NATIVE  # Share the release build with the other pinned SDK 30 suites.
    test = f"{profiles[0]}_invocations" if optimized else "paired_invocations"
    with evidence_path(suite, f"{suite}-costs.jsonl") as path:
        run_meter(path, case, test=test, release=optimized)
        check_suite(suite, path, details=not optimized)


def supplemental():
    failures = []
    with evidence_path("supplemental") as directory:
        for name, selection in SUPPLEMENTAL.items():
            with attempt(failures, name):
                run_meter(directory / f"{name}.jsonl", *selection)
                check_supplemental(name, directory)
    if failures:
        raise ExceptionGroup("failed supplemental comparisons", failures)


def missing_builds(required):
    """In CI only use references validated by successful steps in this job."""
    if "SORO_BUILDS" not in os.environ:
        return set()
    return set(required).difference(os.environ["SORO_BUILDS"].split())


def check(suite):
    if suite == "supplemental":
        return supplemental()
    if suite in SUITES:
        return measure(suite)
    missing = set()
    if suite == "graphs":
        tests = ["children::paired_child_roles", "children::sibling::paired_sdk_sibling"]
    elif suite == "matched":
        tests = [f"abi::metadata::matched_{name}_metadata" for name in ("stellar", "oz", "votes")]
    elif suite == "differential":
        required = ("stellar", "blend", "generated")
        missing = missing_builds(required)
        tests = [f"abi::metadata::{name}_metadata" for name in required if name not in missing]
    else:
        raise SystemExit(f"expected matched, differential, graphs, supplemental, {', '.join(SUITES)}")
    if tests:
        env = dict(os.environ, SORO_STELLAR_MODULES=" ".join(STELLAR_MODULES))
        env.pop("SORO_METER_CASE", None)
        run_tests(tests, "-j2", "-p", "soro-conformance", "--lib", "--",
                  "--exact", "--ignored", "--show-output", "--test-threads=1", *tests, env=env)
    if missing:
        raise ValueError(f"missing reference builds: {sorted(missing)}")


if __name__ == "__main__":
    check(sys.argv[1])
