"""Build the pinned upstream examples with the official optimizing CLI."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from scratch import build_dirs
from upstream import (REFERENCE as ROOT, PINS, STELLAR_MODULES, artifact_stamp,
                      cache_matches, ensure_source, tool_stamp)

force = "--force" in sys.argv[1:]
args = [a for a in sys.argv[1:] if a != "--force"]
SRC = ensure_source("stellar", Path(args[0]).resolve() if args else None)


def run(*args):
    subprocess.run(args, check=True)


ROOT.mkdir(parents=True, exist_ok=True)
stamp_path = ROOT / ".stellar-build-stamp"
stamp = tool_stamp(PINS["stellar"][1], *STELLAR_MODULES)
outputs = [ROOT / (case.split("/")[-1] + ".wasm") for case in STELLAR_MODULES]
if not force and cache_matches(stamp_path, stamp, outputs):
    sys.exit(0)
os.environ.update(build_dirs(ROOT / "build"))
for case in STELLAR_MODULES:
    manifest = SRC / case / "Cargo.toml"
    package = tomllib.loads(manifest.read_text())["package"]["name"].replace("-", "_")
    run("stellar", "contract", "build", "--locked", "--manifest-path", manifest, "--out-dir", ROOT, "-q")
    wasm = ROOT / (package + ".wasm")
    run("wasm-tools", "validate", wasm)
    output = ROOT / (Path(case).name + ".wasm")
    if wasm != output:
        shutil.copyfile(wasm, output)
    # Some contractimport! paths are relative to the original crate.
    if case in {"atomic_swap", "cross_contract/contract_a", "deployer/contract"}:
        dest = manifest.parent / "target/wasm32v1-none/release"
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, dest / wasm.name)
stamp_path.write_text(artifact_stamp(stamp, outputs))
