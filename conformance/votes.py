"""Build the SDK counterpart of the package-level Votes test contract."""
import os
from pathlib import Path
import shutil
import tempfile

from adapters import sdk30
from upstream import REFERENCE, extract_archive


def build():
    # Use the pinned workspace's dependencies, lockfile and release profile.
    # The production token is a different role: never overwrite its artifact.
    wrapper = Path(__file__).with_name("votes.rs")
    dest = REFERENCE / "matched" / sdk30.VOTES
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
        tree = Path(tmp)
        extract_archive("oz", tree)
        crate = tree / "examples/fungible-votes"
        shutil.copyfile(wrapper, crate / "src/lib.rs")
        env = dict(os.environ, CARGO_TARGET_DIR=str(REFERENCE / "votes-build"))
        wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, env)
        sdk30.verify(wasm, wrapper.with_suffix(".sha256").read_text().strip())
        shutil.copyfile(wasm, dest / "upstream.wasm")
        with sdk30.test_host(tree, "oz"):
            wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, env)
        sdk30.verify(wasm, sdk30.pins("oz", "sdk30")[sdk30.VOTES])
        shutil.copyfile(wasm, dest / "reference.wasm")


if __name__ == "__main__":
    build()
