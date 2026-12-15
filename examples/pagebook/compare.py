"""Run the repository's paired host checks against a PageBook SDK WASM."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    reference = parser.parse_args().wasm.resolve(strict=True)
    root = Path(__file__).resolve().parents[2]
    build = subprocess.check_output(
        ["cargo", "test", "--locked", "--lib", "--no-run", "--message-format=json"],
        cwd=root, text=True,
    )
    (runner,) = [
        row["executable"] for row in map(json.loads, build.splitlines())
        if row.get("executable") and row["target"]["name"] == "soro"
    ]
    # The meter resolves both its inventory and its artifacts from cwd.
    # Keep this optional comparison independent of the protocol benchmarks.
    (root / "target").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / "target") as tmp:
        work = Path(tmp)
        (work / "examples").symlink_to(root / "examples", target_is_directory=True)
        matched = work / "target/reference/matched/pagebook"
        matched.mkdir(parents=True)
        (matched / "reference.wasm").symlink_to(reference)
        (work / "conformance").mkdir()
        suite = root / "examples/pagebook/pagebook.test.soro"
        count = sum(line.startswith("test ") for line in suite.read_text().splitlines())
        (work / "conformance/protocol-tests.txt").write_text(
            f"pagebook\tpagebook/pagebook.soro\t{count}\n"
        )
        run = subprocess.run(
            [runner, "test_runner::meter::protocol_invocations", "--exact", "--ignored", "--nocapture"],
            cwd=work, text=True, stdout=subprocess.PIPE,
        )
        print(run.stdout, end="")
        run.check_returncode()
        paired = {line.split()[2] for line in run.stdout.splitlines() if line.startswith("PAIRED pagebook ")}
        if not count or len(paired) != count:
            raise SystemExit(f"Expected {count} PageBook cases, compared {len(paired)}")


if __name__ == "__main__":
    main()
