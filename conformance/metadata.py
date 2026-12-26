"""Run the complete interface gate for the artifacts available in each CI job."""
import os
import subprocess
import sys

from upstream import STELLAR_MODULES


def check(suite):
    if suite not in ("matched", "differential"):
        raise SystemExit("expected matched or differential")
    test = f"abi::metadata::{suite}_metadata"
    result = subprocess.run(
        ["cargo", "test", "--locked", "-p", "soro-conformance", "--lib", test,
         "--", "--exact", "--ignored", "--nocapture"],
        env=dict(os.environ, SORO_STELLAR_MODULES=" ".join(STELLAR_MODULES)),
        text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout)
    result.check_returncode()
    if f"test {test} ... ok" not in result.stdout.splitlines():
        raise SystemExit(f"missing metadata test: {test}")


if __name__ == "__main__":
    check(sys.argv[1])
