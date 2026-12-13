"""Build the pinned upstream examples with the official optimizing CLI."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from upstream import REFERENCE as ROOT, REPOS, source_tree

SRC = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "upstream"
CASES = """increment auth hello_world custom_types events errors ttl cross_contract/contract_a
cross_contract/contract_b atomic_swap token timelock atomic_multiswap liquidity_pool
deployer/contract deployer/deployer upgradeable_contract/old_contract
upgradeable_contract/new_contract account""".split()


def run(*args):
    subprocess.run(args, check=True)


ROOT.mkdir(parents=True, exist_ok=True)
if not SRC.exists():
    repo, revision = REPOS["stellar"]
    run("git", "clone", f"https://github.com/{repo}.git", SRC)
    run("git", "-C", SRC, "checkout", "--detach", revision)
source_tree("stellar", SRC)
os.environ["CARGO_TARGET_DIR"] = str(ROOT / "build")
for case in CASES:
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
