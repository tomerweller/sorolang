"""Build protocol references, including all three upstream Votes profiles."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

from upstream import PINS, REFERENCE as REF, ROOT, artifact_stamp, cache_matches, ensure_source, tool_stamp

SUITES = ("reflector", "governor")
ROWS = [line.split() for line in (ROOT / "conformance/protocol-tests.txt").read_text().splitlines()]


def inventory(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown protocol suite: {suite}")
    rows = [row for row in ROWS if row and row[0].startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    return rows


def build(suite):
    rows = [(case, artifact, REF / "matched" / case / "reference.wasm")
            for case, _, artifact in inventory(suite)]
    revision = tool_stamp(PINS[suite][1], hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), ROWS)
    if all(cache_matches(out.with_suffix(".revision"), revision + case + "\n", [out])
           for case, _, out in rows):
        return
    tree = ensure_source(suite)
    release = tree / "target/wasm32v1-none/release"
    env = dict(os.environ, CARGO_TARGET_DIR=str(tree / "target"))
    if suite == "reflector":
        subprocess.run(["stellar", "contract", "build", "--locked"], cwd=tree, env=env, check=True)
    else:
        # Governor imports the bonding client at compile time.
        rows.sort(key=lambda row: row[0] == "governor_core")
    for case, artifact, out in rows:
        wasm = release / f"{artifact}.wasm"
        if suite == "governor":
            package = {"governor_core": "soroban-governor", "governor_subcall": "mock-subcall"}.get(case, "soroban-votes")
            features = {"governor_admin": "clawback", "governor_token": "sep-0041"}.get(case)
            args = ["--no-default-features", "--features", features] if features else []
            subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none",
                            "-p", package, *args], cwd=tree, env=env, check=True)
            wasm = release / (package.replace("-", "_") + ".wasm")
            if case == "governor_bonding":
                imports = tree / "target/wasm32-unknown-unknown/release"
                imports.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(wasm, imports / wasm.name)
        subprocess.run(["wasm-tools", "validate", wasm], check=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, out)
        out.with_suffix(".revision").write_text(artifact_stamp(revision + case + "\n", [out]))


if __name__ == "__main__":
    for name in sys.argv[1:] or SUITES:
        build(name)
