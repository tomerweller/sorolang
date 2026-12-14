"""Measure artifact identity and structural replay, not execution preservation."""
import argparse
import collections
import concurrent.futures
import json
from pathlib import Path
import subprocess
import tempfile


def measure(source, executable, protocol):
    with tempfile.TemporaryDirectory() as tmp:
        normal = Path(tmp) / "normal.wasm"
        certified = Path(tmp) / "certified.wasm"
        cmd = [executable, "build", source, "--protocol", str(protocol), "--out"]
        for destination, extra in [(normal, []), (certified, ["--prove-translation"])]:
            result = subprocess.run(
                [*cmd, destination, *extra], text=True, capture_output=True
            )
            if result.returncode:
                message = result.stdout + result.stderr
                if destination == normal:
                    return "build failed", message
                if "outside translation proof coverage" in message:
                    return "unsupported", ""
                return "proof failed", message
        if normal.read_bytes() != certified.read_bytes():
            return "byte mismatch", ""
        replay = subprocess.run(
            [executable, "check-translation", source, "--protocol", str(protocol),
             "--artifact", certified],
            text=True, capture_output=True
        )
        if replay.returncode:
            return "replay failed", replay.stdout + replay.stderr
        return "replayed", ""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soro", default="target/debug/soro")
    parser.add_argument("--protocol", type=int, choices=[28, 30], default=30)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    files = sorted(p for p in Path("examples").rglob("*.soro")
                   if not p.name.endswith(".test.soro"))
    if not files:
        parser.error("run from the repository root")
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda p: measure(p, args.soro, args.protocol), files))
    counts = collections.Counter(status for status, _ in results)
    print(json.dumps({
        "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "protocol": args.protocol, "total": len(files), "counts": counts,
        "files": {str(p): {"status": status, "error": error}
                  for p, (status, error) in zip(files, results)}
    }, indent=2))
    if set(counts) - {"replayed", "unsupported"}:
        raise SystemExit(1)
