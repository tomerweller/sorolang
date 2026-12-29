"""Build pinned SDK contracts for the paired AMM invocation tests."""
from pathlib import Path
import shutil
import subprocess
import hashlib
import sys
import tomllib

import soroswap
from adapters import sdk30
from scratch import scratch
from upstream import PINS, REFERENCE, ROOT, ensure_source, extract_archive, tool_stamp

SUITES = ("soroswap", "aquarius")
AQUARIUS_LOCK = "54da0a393b5fecbd7f968ea1ed187b8a707b80a711e01637edd789c7b4f01f44"
SDK30_LOCK = sdk30.LOCKS / "aquarius.lock"
SDK30_PATCH = Path(__file__).parent / "adapters/aquarius.patch"


def aquarius_pins():
    """Require the same pinned checkout and SDK even on a cache hit."""
    lock = (ensure_source("aquarius") / "Cargo.lock").read_bytes()
    if hashlib.sha256(lock).hexdigest() != AQUARIUS_LOCK:
        raise SystemExit("Unexpected Aquarius Cargo.lock")
    sdk = [p for p in tomllib.loads(lock.decode())["package"] if p["name"] == "soroban-sdk"]
    if len(sdk) != 1 or sdk[0]["version"] != "22.0.6":
        raise SystemExit("Expected Aquarius soroban-sdk 22.0.6")
    revision = PINS["aquarius"][1]
    print(f"Aquarius {revision}, Cargo.lock {AQUARIUS_LOCK}, SDK checksum {sdk[0]['checksum']}")
    return [("upstream.wasm", "markers", (revision, sdk[0]["version"])),
            ("reference.wasm", "sdk30", ())]


def build(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown AMM suite: {suite}")
    rows = [line.split() for line in (ROOT / "conformance/amm-tests.txt").read_text().splitlines()
            if line.startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    if suite == "soroswap":
        return soroswap.build(rows)
    if len(rows) != 10:
        raise SystemExit("Expected ten Aquarius cases")
    sdk30.require_test_host(SDK30_LOCK)
    stamp_value = tool_stamp(__file__, PINS[suite][1], rows, inputs=[Path(sdk30.__file__), SDK30_LOCK, SDK30_PATCH])
    for filename, role, metadata in aquarius_pins():
        path = ROOT / f"conformance/aquarius-{role}.txt"
        outputs = [(case, REFERENCE / "matched" / case / filename) for case, _, _ in rows]
        with sdk30.pinned_outputs(path, outputs, sdk30.pins(path, *metadata), stamp_value) as rebuild:
            if not rebuild:
                continue
            with scratch(f"build-{suite}", REFERENCE) as source:
                extract_archive(suite, source)
                build_contracts(source, rows, filename)


def migrate_aquarius(source):
    # Use Cargo's checksummed 1.3.0 sources with the workspace's new Env type.
    lock = source / "Cargo.lock"
    packages = tomllib.loads(lock.read_text())["package"]
    math, = (p for p in packages if p["name"] == "soroban-fixed-point-math")
    patch = sdk30.test_dependency(source, math)
    # Preserve the Address ABI and SDK 22 token event topics. The disabled
    # Certora specifications alone use cvlr-soroban, which requires SDK 22.
    subprocess.run(["patch", "--batch", "--fuzz=0", "-p1", "-i", SDK30_PATCH], cwd=source, check=True)
    with (source / "Cargo.toml").open("a") as cargo:
        cargo.write(patch)
    shutil.copyfile(SDK30_LOCK, lock)


def build_contracts(source, rows, filename):
    # The audit fork exports two unrelated DataKey types in the same
    # spec. Keep the upgrade storage enum private for contractimport!.
    storage = source / "upgrade/src/storage.rs"
    text = storage.read_text()
    if text.count("pub enum DataKey") != 1:
        raise SystemExit("Expected one public Aquarius upgrade DataKey")
    storage.write_text(text.replace("pub enum DataKey", "enum DataKey"))
    target = source / "target"
    remap = []
    command = ["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none"]
    if filename == "reference.wasm":
        migrate_aquarius(source)
        remap = [(sdk30.cargo_home(), "/cargo"), (source, "/aquarius")]
        # SDK 30 requires CLI spec shaking. Match upstream's unoptimized
        # post-link output while retaining its release profile and features.
        command = ["stellar", "contract", "build", "--locked", "--optimize=false"]
    env = sdk30.release_env(target, remap=remap, flags=["--cap-lints=warn"])
    for case, path, artifact in rows:
        output = REFERENCE / "matched" / case / filename
        crate = source / Path(path).stem
        if case == "aquarius_plane":
            crate = source / "liquidity_pool_plane"
        subprocess.run(command, cwd=crate, check=True, env=env)
        wasm = target / "wasm32v1-none/release" / f"{artifact}.wasm"
        subprocess.run(["wasm-tools", "validate", wasm], check=True)
        imports = target / "wasm32-unknown-unknown/release"
        imports.mkdir(parents=True, exist_ok=True)
        name = "soroban_locker_feed_contract.wasm" if artifact == "locker_feed" else wasm.name
        shutil.copyfile(wasm, imports / name)
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, output)


if __name__ == "__main__":
    for suite in sys.argv[1:] or SUITES:
        build(suite)
