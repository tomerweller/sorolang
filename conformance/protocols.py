"""Build protocol references, including all three upstream Votes profiles."""
from contextlib import nullcontext
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from adapters import sdk30
from paired_artifacts import REFLECTOR
from scratch import scratch
from upstream import PINS, REFERENCE as REF, ROOT, ensure_source, extract_archive, tool_stamp

SUITES = ("reflector", "governor")
ROWS = [line.split() for line in (ROOT / "conformance/protocol-tests.txt").read_text().splitlines()]


def inventory(suite):
    if suite not in SUITES:
        raise SystemExit(f"Unknown protocol suite: {suite}")
    rows = [row for row in ROWS if row and row[0].startswith(suite + "_")]
    if not rows:
        raise SystemExit(f"{suite}: missing contract inventory")
    return rows


def governor_pins():
    """Bind each linker-marker case to the exact SDK and release profile."""
    lock = ensure_source("governor") / "Cargo.lock"
    sdk = [p["version"] for p in tomllib.loads(lock.read_text())["package"]
           if p["name"] == "soroban-sdk"]
    if sdk != ["20.5.0"]:
        raise SystemExit(f"Unexpected Governor SDK versions: {sdk}")
    return sdk30.pins(ROOT / "conformance/sdk20-markers.txt", PINS["governor"][1], sdk[0])


def compile_contracts(suite, rows, tree, performance):
    target = tree / "target"
    release = target / "wasm32v1-none/release"
    remap = []
    if suite == "governor" or performance:
        remap.append((sdk30.cargo_home(), "/home/runner/.cargo"))
    if performance:
        remap.append((tree, f"/workspace/{suite}"))
    env = sdk30.release_env(target, remap=remap)
    stellar = ["stellar", "contract", "build", "--locked"]
    if suite == "reflector":
        subprocess.run(stellar, cwd=tree, env=env, check=True)
    # Governor imports the bonding client at compile time.
    for case, artifact, out in sorted(rows, key=lambda row: row[0] == "governor_core"):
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


def pins(suite, performance):
    if performance:
        return sdk30.pins(ROOT / f"conformance/{suite}-sdk30.txt")
    return governor_pins() if suite == "governor" else REFLECTOR


def build(suite):
    cases = inventory(suite)
    revision = tool_stamp(__file__, PINS[suite][1], cases, inputs=[Path(sdk30.__file__), sdk30.LOCKS / f"{suite}.lock"])
    for name in ("upstream", "reference"):
        performance = name == "reference"
        rows = [(case, artifact, REF / "matched" / case / f"{name}.wasm")
                for case, _, artifact in cases]
        outputs = [(case, out) for case, _, out in rows]
        with sdk30.pinned_outputs(suite, outputs, pins(suite, performance), revision) as rebuild:
            if not rebuild:
                continue
            with scratch(f"build-{suite}", REF) as tree:
                extract_archive(suite, tree)
                with sdk30.test_host(tree, suite) if performance else nullcontext():
                    compile_contracts(suite, rows, tree, performance)


if __name__ == "__main__":
    for name in sys.argv[1:] or SUITES:
        build(name)
