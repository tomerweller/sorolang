"""Build the pinned upstream examples with the official optimizing CLI."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

REV = "53536cff84f45f2a436f00afd3a9e7eb208cc783"
ROOT = Path(__file__).resolve().parents[1] / "target" / "reference"
SRC = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "upstream"
CASES = """increment auth hello_world custom_types events errors ttl cross_contract/contract_a
cross_contract/contract_b atomic_swap token timelock atomic_multiswap liquidity_pool
deployer/contract deployer/deployer upgradeable_contract/old_contract
upgradeable_contract/new_contract account""".split()


def run(*args):
    subprocess.run(args, check=True)


ROOT.mkdir(parents=True, exist_ok=True)
if not SRC.exists():
    run("git", "clone", "https://github.com/stellar/soroban-examples.git", SRC)
    run("git", "-C", SRC, "checkout", "--detach", REV)
assert subprocess.check_output(["git", "-C", SRC, "rev-parse", "HEAD"], text=True).strip() == REV
run("git", "-C", SRC, "diff", "--exit-code", "HEAD")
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
