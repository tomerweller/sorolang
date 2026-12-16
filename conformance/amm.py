"""Build pinned SDK contracts for the paired AMM invocation tests."""
from pathlib import Path
import os
import shutil
import subprocess
import hashlib
import tempfile

from upstream import PINS, REFERENCE, ROOT, artifact_stamp, cache_matches, extract_archive, tool_stamp

SUITES = ("soroswap", "aquarius")


def build(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown AMM suite: {suite}")
    rows = [line.split() for line in (ROOT / "conformance/amm-tests.txt").read_text().splitlines()
            if line.startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    stamp_value = tool_stamp(PINS[suite][1], hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), rows)

    def cached(case):
        wasm = REFERENCE / "matched" / case / "reference.wasm"
        stamp = wasm.with_suffix(".revision")
        return (cache_matches(stamp, stamp_value + case + "\n", [wasm])
                and subprocess.run(["wasm-tools", "validate", wasm]).returncode == 0)

    if all(cached(case) for case, _, _ in rows):
        return
    REFERENCE.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
        source = Path(tmp)
        extract_archive(suite, source)
        build_contracts(suite, source, rows, stamp_value)


def build_contracts(suite, source, rows, stamp_value):
    if suite == "aquarius":
        # The audit fork exports two unrelated DataKey types in the same
        # spec. Keep the upgrade storage enum private for contractimport!.
        storage = source / "upgrade/src/storage.rs"
        text = storage.read_text()
        if "pub enum DataKey" in text:
            storage.write_text(text.replace("pub enum DataKey", "enum DataKey"))
    for case, path, artifact in rows:
        output = REFERENCE / "matched" / case / "reference.wasm"
        stamp = output.with_suffix(".revision")
        crate = source / ("contracts" if suite == "soroswap" else "") / Path(path).stem
        if case == "aquarius_plane":
            crate = source / "liquidity_pool_plane"
        target = source / "target"
        # SDK 20 emits cfg(testutils) in downstream crates with deny(warnings).
        subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none",
                        "--target-dir", target.resolve()], cwd=crate, check=True,
                       env={**os.environ, "RUSTFLAGS": "--cap-lints=warn"})
        wasm = target / "wasm32v1-none/release" / f"{artifact}.wasm"
        subprocess.run(["wasm-tools", "validate", wasm], check=True)
        if suite == "soroswap":
            # contractimport! uses fixed paths from the pre-wasm32v1 build.
            imports = crate / "target/wasm32-unknown-unknown/release"
            imports.mkdir(parents=True, exist_ok=True)
            name = "soroswap_factory.optimized.wasm" if case == "soroswap_factory" else wasm.name
            shutil.copyfile(wasm, imports / name)
        else:
            imports = target / "wasm32-unknown-unknown/release"
            imports.mkdir(parents=True, exist_ok=True)
            name = "soroban_locker_feed_contract.wasm" if artifact == "locker_feed" else wasm.name
            shutil.copyfile(wasm, imports / name)
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, output)
        stamp.write_text(artifact_stamp(stamp_value + case + "\n", [output]))


if __name__ == "__main__":
    for suite in SUITES:
        build(suite)
