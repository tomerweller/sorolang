"""Build the SDK counterpart of the package-level Votes test contract."""
import os
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import tempfile

from upstream import REFERENCE, extract_archive


def build():
    # Use the pinned workspace's dependencies, lockfile and release profile.
    # The production token is a different role: never overwrite its artifact.
    wrapper = Path(__file__).with_name("votes.rs")
    dest = REFERENCE / "matched/packages/governance/votes"
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
        tree = Path(tmp)
        extract_archive("oz", tree)
        crate = tree / "examples/fungible-votes"
        shutil.copyfile(wrapper, crate / "src/lib.rs")
        subprocess.run(
            ["stellar", "contract", "build", "--locked", "--manifest-path",
             crate / "Cargo.toml", "--out-dir", tree, "-q"],
            env=dict(os.environ, CARGO_TARGET_DIR=str(REFERENCE / "votes-build")),
            check=True,
        )
        wasm = tree / "fungible_votes_example.wasm"
        subprocess.run(["wasm-tools", "validate", wasm], check=True)
        expected = wrapper.with_suffix(".sha256").read_text().strip()
        actual = sha256(wasm.read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"Votes SDK digest {actual} does not match {expected}")
        shutil.copyfile(wasm, dest / "reference.wasm")


if __name__ == "__main__":
    build()
