"""Run conformance tests and require the complete set of passing names."""
import os
import subprocess
import sys

from upstream import STELLAR_MODULES


def run_tests(expected, *args, env):
    result = subprocess.run(
        ["cargo", "test", "--locked", *args, "--test-threads=1"],
        env=env,
        text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout)
    result.check_returncode()
    # --show-output keeps observations separate from libtest's result lines.
    results = result.stdout.partition("\nsuccesses:\n")[0]
    passed = [line.removeprefix("test ").removesuffix(" ... ok") for line in results.splitlines()
              if line.startswith("test ") and line.endswith(" ... ok")]
    if sorted(passed) != sorted(expected):
        raise ValueError(f"expected tests {sorted(expected)}, passed {sorted(passed)}")


def check(suite):
    if suite == "graphs":
        tests = ["children::paired_child_roles", "children::sibling::paired_sdk_sibling"]
    elif suite in ("matched", "differential"):
        tests = [f"abi::metadata::{suite}_metadata"]
    else:
        raise SystemExit("expected matched, differential or graphs")
    env = dict(os.environ, SORO_STELLAR_MODULES=" ".join(STELLAR_MODULES))
    env.pop("SORO_METER_CASE", None)
    run_tests(tests, "-j2", "-p", "soro-conformance", "--lib", "--",
              "--exact", "--ignored", "--show-output", *tests, env=env)


if __name__ == "__main__":
    check(sys.argv[1])
