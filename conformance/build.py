"""Build the pinned upstream examples with the official optimizing CLI."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from upstream import REFERENCE as ROOT, REPOS, STELLAR_MODULES, source_tree

SRC = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "upstream"


def run(*args):
    subprocess.run(args, check=True)


ROOT.mkdir(parents=True, exist_ok=True)
if not SRC.exists():
    repo, revision = REPOS["stellar"]
    run("git", "clone", f"https://github.com/{repo}.git", SRC)
    run("git", "-C", SRC, "checkout", "--detach", revision)
source_tree("stellar", SRC)
os.environ["CARGO_TARGET_DIR"] = str(ROOT / "build")
for case in STELLAR_MODULES:
    manifest = SRC / case / "Cargo.toml"
    package = tomllib.loads(manifest.read_text())["package"]["name"].replace("-", "_")
    run("stellar", "contract", "build", "--locked", "--manifest-path", manifest, "--out-dir", ROOT, "-q")
    wasm = ROOT / (package + ".wasm")
    run("wasm-tools", "validate", wasm)
    shutil.copyfile(wasm, ROOT / (case.split("/")[-1] + ".wasm"))
    # Some contractimport! paths are relative to the original crate.
    if case in {"atomic_swap", "cross_contract/contract_a", "deployer/contract"}:
        dest = manifest.parent / "target/wasm32v1-none/release"
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, dest / wasm.name)
