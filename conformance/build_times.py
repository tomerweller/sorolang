"""Measure wall-clock time from CLI launch to WASM output on disposable sources."""
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REV = "53536cff84f45f2a436f00afd3a9e7eb208cc783"
CASES = [
    ("increment", "counter", "increment"),
    ("atomic_swap", "swap", "swap"),
    ("account", "account", "add_limit"),
    ("token", "reference_token", "mint"),
    ("liquidity_pool", "liquidity_pool", "deposit"),
]


def elapsed_ms(command):
    start = perf_counter_ns()
    result = subprocess.run(command, capture_output=True)
    elapsed = (perf_counter_ns() - start) / 1_000_000
    if result.returncode:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        result.check_returncode()
    return elapsed


def measure(command, source, wasm, method, edits):
    original = source.read_text()
    signature = f"pub fn {method}("
    if original.count(signature) != 1:
        raise ValueError(f"Expected one {signature} in {source}")
    previous = wasm.read_bytes()
    samples = []
    for i in range(edits):
        source.write_text(original.replace(signature, f"pub fn {method}{i}("))
        samples.append(elapsed_ms(command))
        current = wasm.read_bytes()
        if current == previous:
            raise RuntimeError(f"Edit {i} did not change {wasm}")
        previous = current
    return median(samples), median(elapsed_ms(command) for _ in range(5))


def benchmark(upstream, work):
    os.environ.update(CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(work / "target"))
    for case, example, method in CASES:
        crate = work / case
        shutil.copytree(upstream / case, crate, ignore=shutil.ignore_patterns("target", ".git"))
        source = crate / "main.soro"
        shutil.copyfile(ROOT / "examples" / f"{example}.soro", source)
        manifest = crate / "Cargo.toml"
        package = tomllib.loads(manifest.read_text())["package"]["name"].replace("-", "_")
        rust_wasm = work / "target/wasm32v1-none/release" / f"{package}.wasm"
        rust_source = crate / "src" / ("contract.rs" if case == "token" else "lib.rs")
        soro = [ROOT / "target/release/soro", "build", source]
        rust = ["stellar", "contract", "build", "--locked", "--manifest-path", manifest, "-q"]
        first_soro, first_rust = elapsed_ms(soro), elapsed_ms(rust)
        if case == "increment":
            print(f"Clean counter: Soro {first_soro:.3f} ms, Rust {first_rust:.3f} ms")
            print("Contract | Soro ms | Rust ms | Rust/Soro | Unchanged Soro ms | Unchanged Rust ms")
        s, unchanged_s = measure(soro, source, source.with_suffix(".wasm"), method, 31)
        r, unchanged_r = measure(rust, rust_source, rust_wasm, method, 7)
        print(f"{case} | {s:.3f} | {r:.3f} | {r/s:.0f}× | {unchanged_s:.3f} | {unchanged_r:.3f}",
              flush=True)


if __name__ == "__main__":
    upstream = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "target/reference/upstream"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=upstream, text=True)
    if revision.strip() != REV:
        raise SystemExit(f"Expected stellar/soroban-examples at {REV}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=upstream, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        benchmark(upstream, Path(tmp))
