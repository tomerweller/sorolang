"""Build pinned SDK contracts for the paired AMM invocation tests."""
from pathlib import Path
import os
import shutil
import subprocess
import hashlib

SOURCES = {
    "soroswap": ("soroswap/core", "2adfed2e30cdc37a9d783509be3f89c84b7a1186"),
    "aquarius": ("PositiveSecurity/aquarius-cantina-fv", "bd6edf6a5015f392d5d43d65b78b32af5f7583d8"),
}


def run(*args, cwd):
    subprocess.run(args, cwd=cwd, check=True)


def build(suite):
    repo, rev = SOURCES[suite]
    source = Path("target/reference") / f"{suite}-{rev}"
    rows = [line.split() for line in Path("conformance/amm-tests.txt").read_text().splitlines()
            if line.startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    stamp_value = hashlib.sha256(Path(__file__).read_bytes() + repr(rows).encode() + rev.encode()).hexdigest()

    def cached(case):
        wasm = Path("target/reference/matched") / case / "reference.wasm"
        stamp = wasm.with_suffix(".revision")
        return wasm.exists() and stamp.exists() and stamp.read_text() == stamp_value

    if all(cached(case) for case, _, _ in rows):
        return
    if not (source / ".git").exists():
        source.mkdir(parents=True, exist_ok=True)
        run("git", "init", "-q", cwd=source)
    if not (source / "LICENSE").exists():
        run("git", "fetch", "--depth=1", f"https://github.com/{repo}.git", rev, cwd=source)
        run("git", "checkout", "--detach", rev, cwd=source)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() != rev:
        raise SystemExit(f"{source}: expected {rev}")
    if suite == "aquarius":
        # The audit fork exports two unrelated DataKey types in the same
        # spec. Keep the upgrade storage enum private for contractimport!.
        storage = source / "upgrade/src/storage.rs"
        text = storage.read_text()
        if "pub enum DataKey" in text:
            storage.write_text(text.replace("pub enum DataKey", "enum DataKey"))
    for case, path, artifact in rows:
        output = Path("target/reference/matched") / case / "reference.wasm"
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
        stamp.write_text(stamp_value)


if __name__ == "__main__":
    for suite in SOURCES:
        build(suite)
