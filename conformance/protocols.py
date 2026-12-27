"""Build protocol references, including all three upstream Votes profiles."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

from adapters import sdk30
from paired_artifacts import REFLECTOR
from upstream import (PINS, REFERENCE as REF, ROOT, artifact_stamp, cache_matches,
                      ensure_source, extract_archive, tool_stamp)

SUITES = ("reflector", "governor")
ROWS = [line.split() for line in (ROOT / "conformance/protocol-tests.txt").read_text().splitlines()]


def inventory(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown protocol suite: {suite}")
    rows = [row for row in ROWS if row and row[0].startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    return rows


def verify_governor(rows):
    """Bind each linker-marker case to the exact SDK and release profile."""
    lock = ensure_source("governor") / "Cargo.lock"
    sdk = [p["version"] for p in tomllib.loads(lock.read_text())["package"]
           if p["name"] == "soroban-sdk"]
    if sdk != ["20.5.0"]:
        raise SystemExit(f"Unexpected Governor SDK versions: {sdk}")
    manifest = ROOT / "conformance/sdk20-markers.txt"
    pins = [line.split("\t") for line in manifest.read_text().splitlines()
            if line and not line.startswith("#")]
    actual = []
    for case, _, wasm in rows:
        digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
        print(f"{case}: SDK {sdk[0]}, SHA-256 {digest}", flush=True)
        actual.append([case, PINS["governor"][1], sdk[0], digest])
    if sorted(actual) != sorted(pins):
        raise SystemExit("Governor reference artifacts disagree with sdk20-markers.txt")


def compile_contracts(suite, rows, tree, target, performance):
    release = target / "wasm32v1-none/release"
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    if suite == "governor" or performance:
        # Rust panic locations embed dependency paths. Reproduce the original
        # CI binaries even when Cargo's registry is under a different home.
        home = Path(env.get("CARGO_HOME") or Path.home() / ".cargo").resolve()
        flags = env.get("CARGO_ENCODED_RUSTFLAGS", "\x1f".join(env.get("RUSTFLAGS", "").split()))
        remap = f"--remap-path-prefix={home}=/home/runner/.cargo"
        if performance:
            remap += f"\x1f--remap-path-prefix={tree}=/workspace/{suite}"
        env["CARGO_ENCODED_RUSTFLAGS"] = f"{flags}\x1f{remap}" if flags else remap
    stellar = ["stellar", "contract", "build", "--locked"]
    if suite == "reflector":
        subprocess.run(stellar, cwd=tree, env=env, check=True)
    else:
        # Governor imports the bonding client at compile time.
        rows.sort(key=lambda row: row[0] == "governor_core")
    for case, artifact, out in rows:
        wasm = release / f"{artifact}.wasm"
        if suite == "governor":
            package = {"governor_core": "soroban-governor", "governor_subcall": "mock-subcall"}.get(case, "soroban-votes")
            features = {"governor_admin": "clawback", "governor_token": "sep-0041"}.get(case)
            args = ["--no-default-features", "--features", features] if features else []
            # SDK 30 requires CLI spec shaking. Governor's original Cargo
            # release does not use the CLI's additional optimization pass.
            command = (stellar + ["--optimize=false", "--package", package] if performance else
                       ["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none", "-p", package])
            subprocess.run([*command, *args], cwd=tree, env=env, check=True)
            wasm = release / (package.replace("-", "_") + ".wasm")
            if case == "governor_bonding":
                imports = tree / "target/wasm32-unknown-unknown/release"
                imports.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(wasm, imports / wasm.name)
        subprocess.run(["wasm-tools", "validate", wasm], check=True)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, out)


def verify(suite, rows, performance):
    if performance:
        manifest = ROOT / f"conformance/{suite}-sdk30.txt"
        pins = [line.split("\t") for line in manifest.read_text().splitlines()]
    elif suite == "governor":
        return verify_governor(rows)
    else:
        pins = [[case, digest] for case, digest in REFLECTOR.items()]
    actual = [[case, hashlib.sha256(out.read_bytes()).hexdigest()] for case, _, out in rows]
    if sorted(actual) != sorted(pins):
        raise SystemExit(f"{suite}: unexpected {rows[0][2].name} hashes: {actual}")


def build(suite):
    cases = inventory(suite)
    inputs = [Path(__file__), Path(sdk30.__file__), sdk30.LOCKS / f"{suite}.lock"]
    revision = tool_stamp(PINS[suite][1], cases, *(hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs))
    for name in ("upstream", "reference"):
        performance = name == "reference"
        rows = [(case, artifact, REF / "matched" / case / f"{name}.wasm")
                for case, _, artifact in cases]
        stamp = revision + name + "\n"
        cached = all(cache_matches(out.with_suffix(".revision"), stamp + case + "\n", [out])
                     for case, _, out in rows)
        if not cached:
            if performance:
                with tempfile.TemporaryDirectory(dir=REF) as tmp:
                    tree = Path(tmp)
                    extract_archive(suite, tree)
                    with sdk30.test_host(tree, suite):
                        compile_contracts(suite, rows, tree, REF / f"{suite}-sdk30/target", True)
            else:
                tree = ensure_source(suite)
                compile_contracts(suite, rows, tree, tree / "target", False)
        verify(suite, rows, performance)
        if not cached:
            for case, _, out in rows:
                out.with_suffix(".revision").write_text(artifact_stamp(stamp + case + "\n", [out]))


if __name__ == "__main__":
    for name in sys.argv[1:] or SUITES:
        build(name)
