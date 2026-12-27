"""Build pinned SDK contracts for the paired AMM invocation tests."""
from pathlib import Path
import os
import shutil
import subprocess
import hashlib
import tempfile
import tomllib

import soroswap
from adapters.sdk30 import LOCKS, require_test_host, test_dependency
from upstream import PINS, REFERENCE, ROOT, artifact_stamp, cache_matches, ensure_source, extract_archive, tool_stamp

SUITES = ("soroswap", "aquarius")
AQUARIUS_LOCK = "54da0a393b5fecbd7f968ea1ed187b8a707b80a711e01637edd789c7b4f01f44"
SDK30_LOCK = LOCKS / "aquarius.lock"
SDK30_PATCH = Path(__file__).parent / "adapters/aquarius.patch"


def verify_aquarius(rows):
    """Require the same pinned checkout, SDK and outputs even on a cache hit."""
    lock = (ensure_source("aquarius") / "Cargo.lock").read_bytes()
    if hashlib.sha256(lock).hexdigest() != AQUARIUS_LOCK:
        raise SystemExit("Unexpected Aquarius Cargo.lock")
    sdk = [p for p in tomllib.loads(lock.decode())["package"] if p["name"] == "soroban-sdk"]
    if len(sdk) != 1 or sdk[0]["version"] != "22.0.6":
        raise SystemExit("Expected Aquarius soroban-sdk 22.0.6")
    revision = PINS["aquarius"][1]
    print(f"Aquarius {revision}, Cargo.lock {AQUARIUS_LOCK}, SDK checksum {sdk[0]['checksum']}")
    manifest = ROOT / "conformance/aquarius-markers.txt"
    pins = [line.split("\t") for line in manifest.read_text().splitlines()
            if line and not line.startswith("#")]
    actual = []
    for case, _, _ in rows:
        wasm = REFERENCE / "matched" / case / "upstream.wasm"
        digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
        print(f"{case}: SDK {sdk[0]['version']}, SHA-256 {digest}", flush=True)
        actual.append([case, revision, sdk[0]["version"], digest])
    if len(actual) != 10 or len({row[0] for row in actual}) != 10 or sorted(actual) != sorted(pins):
        raise SystemExit("Aquarius reference artifacts disagree with aquarius-markers.txt")
    pins = (ROOT / "conformance/aquarius-sdk30.txt").read_text().splitlines()
    actual = []
    for case, _, _ in rows:
        wasm = REFERENCE / "matched" / case / "reference.wasm"
        digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
        print(f"{case}: SDK 30.0.0, SHA-256 {digest}", flush=True)
        actual.append(f"{case}\t{digest}")
    if sorted(actual) != sorted(pins):
        raise SystemExit("Aquarius performance artifacts disagree with aquarius-sdk30.txt")


def build(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown AMM suite: {suite}")
    rows = [line.split() for line in (ROOT / "conformance/amm-tests.txt").read_text().splitlines()
            if line.startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    if suite == "soroswap":
        return soroswap.build(rows)
    require_test_host(SDK30_LOCK)
    inputs = (Path(__file__), SDK30_LOCK, SDK30_PATCH)
    stamp_value = tool_stamp(PINS[suite][1], rows, *(hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs))

    def cached(case, filename):
        wasm = REFERENCE / "matched" / case / filename
        stamp = wasm.with_suffix(".revision")
        return (cache_matches(stamp, stamp_value + case + "\n", [wasm])
                and subprocess.run(["wasm-tools", "validate", wasm]).returncode == 0)

    REFERENCE.mkdir(parents=True, exist_ok=True)
    for filename in ("upstream.wasm", "reference.wasm"):
        if all(cached(case, filename) for case, _, _ in rows):
            continue
        with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
            source = Path(tmp)
            extract_archive(suite, source)
            build_contracts(source, rows, stamp_value, filename)
    verify_aquarius(rows)


def migrate_aquarius(source):
    # Use Cargo's checksummed 1.3.0 sources with the workspace's new Env type.
    lock = source / "Cargo.lock"
    packages = tomllib.loads(lock.read_text())["package"]
    math, = (p for p in packages if p["name"] == "soroban-fixed-point-math")
    patch = test_dependency(source, math)
    manifest = source / "sdk-deps/soroban-fixed-point-math-1.3.0/Cargo.toml"
    manifest.write_text(manifest.read_text().replace('"22.0.1"', '"=30.0.0"'))
    # Preserve the Address ABI and SDK 22 token event topics. The disabled
    # Certora specifications alone use cvlr-soroban, which requires SDK 22.
    subprocess.run(["patch", "--batch", "--fuzz=0", "-p1", "-i", SDK30_PATCH], cwd=source, check=True)
    with (source / "Cargo.toml").open("a") as cargo:
        cargo.write(patch)
    shutil.copyfile(SDK30_LOCK, lock)


def build_contracts(source, rows, stamp_value, filename):
    # The audit fork exports two unrelated DataKey types in the same
    # spec. Keep the upgrade storage enum private for contractimport!.
    storage = source / "upgrade/src/storage.rs"
    text = storage.read_text()
    if text.count("pub enum DataKey") != 1:
        raise SystemExit("Expected one public Aquarius upgrade DataKey")
    storage.write_text(text.replace("pub enum DataKey", "enum DataKey"))
    target = source / "target"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), CARGO_BUILD_BUILD_DIR=str(target),
               CARGO_ENCODED_RUSTFLAGS="--cap-lints=warn")
    command = ["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none"]
    if filename == "reference.wasm":
        migrate_aquarius(source)
        home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
        env["CARGO_ENCODED_RUSTFLAGS"] += (
            f"\x1f--remap-path-prefix={home}=/cargo\x1f--remap-path-prefix={source}=/aquarius")
        # SDK 30 requires CLI spec shaking. Match upstream's unoptimized
        # post-link output while retaining its release profile and features.
        command = ["stellar", "contract", "build", "--locked", "--optimize=false"]
    for case, path, artifact in rows:
        output = REFERENCE / "matched" / case / filename
        stamp = output.with_suffix(".revision")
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
        stamp.write_text(artifact_stamp(stamp_value + case + "\n", [output]))


if __name__ == "__main__":
    for suite in SUITES:
        build(suite)
