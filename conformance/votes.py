"""Build the SDK counterpart of the package-level Votes test contract."""
from pathlib import Path
import shutil

from adapters import sdk30
from scratch import scratch
from upstream import REFERENCE, VOTES, extract_archive


def build():
    # Use the pinned workspace's dependencies, lockfile and release profile.
    # The production token is a different role: never overwrite its artifact.
    wrapper = Path(__file__).with_name("votes.rs")
    dest = REFERENCE / "matched" / VOTES
    dest.mkdir(parents=True, exist_ok=True)
    # Invalidate restored outputs before either build. Publish only a verified pair.
    for name in ("upstream.wasm", "reference.wasm"):
        (dest / name).unlink(missing_ok=True)
    with scratch("build-votes", REFERENCE) as tree:
        extract_archive("oz", tree)
        staged = tree / "votes-pair"
        staged.mkdir()
        crate = tree / "examples/fungible-votes"
        shutil.copyfile(wrapper, crate / "src/lib.rs")
        wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, tree / "target")
        sdk30.verify(wasm, wrapper.with_suffix(".sha256").read_text().strip())
        wasm.rename(staged / "upstream.wasm")
        with sdk30.test_host(tree, "oz"):
            wasm = sdk30.build_wasm(crate / "Cargo.toml", tree, tree / "target")
        sdk30.verify(wasm, sdk30.pins(wrapper.with_name("oz-sdk30.txt"))[VOTES])
        wasm.rename(staged / "reference.wasm")
        staged.replace(dest)


if __name__ == "__main__":
    build()
