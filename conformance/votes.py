"""Build the SDK counterpart of the package-level Votes test contract."""
import os
from pathlib import Path
import shutil

from adapters import sdk30
from scratch import build_dirs, scratch
from upstream import REFERENCE, VOTES, extract_archive


def build():
    # Use the pinned workspace's dependencies, lockfile and release profile.
    # The production token is a different role: never overwrite its artifact.
    wrapper = Path(__file__).with_name("votes.rs")
    dest = REFERENCE / "matched" / VOTES
    dest.mkdir(parents=True, exist_ok=True)
    with scratch("build-votes", REFERENCE) as tree:
        extract_archive("oz", tree)
        crate = tree / "examples/fungible-votes"
        shutil.copyfile(wrapper, crate / "src/lib.rs")
        env = dict(os.environ, **build_dirs(tree / "target"))
        wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, env)
        sdk30.verify(wasm, wrapper.with_suffix(".sha256").read_text().strip())
        shutil.copyfile(wasm, dest / "upstream.wasm")
        with sdk30.test_host(tree, "oz"):
            wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, env)
        sdk30.verify(wasm, sdk30.pins(wrapper.with_name("oz-sdk30.txt"))[VOTES])
        shutil.copyfile(wasm, dest / "reference.wasm")


if __name__ == "__main__":
    build()
