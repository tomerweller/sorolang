"""Time paired release CLI rebuilds, then verify the deployable artifacts."""
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns
import tomllib

from upstream import ROOT, REFERENCE, PINS, source_tree

CASES = dict(increment="increment", atomic_swap="swap", account="add_limit",
             token="mint", liquidity_pool="deposit", timelock="claim")
EDITS = 12
SNAPSHOT = ROOT / "conformance/build_times.json"


def exports(path):
    subprocess.run(["wasm-tools", "validate", path], check=True)
    wat = subprocess.check_output(["wasm-tools", "print", path], text=True)
    return set(re.findall(r'\(export "([^"]+)" \(func\b', wat))


def build(command, cwd):
    start = perf_counter_ns()
    result = subprocess.run(command, cwd=cwd, capture_output=True)
    elapsed = perf_counter_ns() - start
    if result.returncode:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        result.check_returncode()
    return elapsed


def measure(upstream, work, case, method, example):
    crate = work / case
    shutil.copytree(upstream / case, crate, ignore=shutil.ignore_patterns("target", ".git"))
    manifest = tomllib.loads((crate / "Cargo.toml").read_text())
    package = manifest["package"]["name"].replace("-", "_")
    source = crate / "main.soro"
    shutil.copyfile(ROOT / "examples" / example, source)
    sources = [source, crate / "src" / ("contract.rs" if case == "token" else "lib.rs")]
    outputs = [source.with_suffix(".wasm"), work / f"target/wasm32v1-none/release/{package}.wasm"]
    commands = [[ROOT / "target/release/soro", "build", "main.soro"],
                ["stellar", "contract", "build", "--locked", "-q"]]
    originals = [p.read_text() for p in sources]
    signature = f"pub fn {method}("
    if any(text.count(signature) != 1 for text in originals):
        raise ValueError(f"{case}: expected exactly one {signature} on each side")

    # Warm both pipelines and require the exact artifacts used by report.py.
    for command, path, directory in zip(commands, outputs, [ROOT / "target/benchmarks", REFERENCE]):
        build(command, crate)
        if path.read_bytes() != (directory / f"{case}.wasm").read_bytes():
            raise ValueError(f"{case}: {path} differs from differential artifact")
    baseline = exports(outputs[0])
    if method not in baseline or exports(outputs[1]) != baseline:
        raise ValueError(f"{case}: mismatched baseline exports")
    hashes = [sha256(path.read_bytes()).hexdigest() for path in outputs]
    samples = []
    for i in range(EDITS):
        name = f"{method}{i:02}"
        for path, text in zip(sources, originals):
            path.write_text(text.replace(signature, f"pub fn {name}("))
        pair = [0, 0]
        for side in (i % 2, 1 - i % 2):
            pair[side] = build(commands[side], crate)
        for path in outputs:
            if exports(path) != (baseline - {method}) | {name}:
                raise ValueError(f"{case}: incorrect exports after edit {i} in {path}")
        samples.append(pair)
    return dict(method=method, sha256=hashes, ns=samples)


def summarize(data):
    if data["stellarRevision"] != PINS["stellar"][1] or data["cases"].keys() != CASES.keys():
        raise ValueError("Unexpected timing inventory or Stellar revision")
    times = {}
    for case, row in data["cases"].items():
        samples = row["ns"]
        if (row["method"] != CASES[case] or len(samples) != EDITS
                or any(len(pair) != 2 or min(pair) <= 0 for pair in samples)):
            raise ValueError(f"{case}: incomplete build timings")
        times[case] = [median(values) / 1_000_000 for values in zip(*samples)]
    speedup = median(r / s for s, r in times.values())
    return dict(ms=times, speedup=f"{speedup:.0f}×")


def benchmark(upstream, work):
    os.environ.update(CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(work / "target"))
    paths = dict(line.split("\t")[:2] for line in (ROOT / "conformance/stellar-tests.txt")
                 .read_text().splitlines() if "\t" in line)
    data = dict(stellarRevision=PINS["stellar"][1],
                soroRevision=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                system=platform.system(), cpu=next((line.split(":")[1].strip() for line in
                    Path("/proc/cpuinfo").read_text().splitlines() if line.startswith("model name")), "")
                    if platform.system() == "Linux" else platform.processor(),
                rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
                stellar=subprocess.check_output(["stellar", "--version"], text=True).splitlines()[0],
                cases={})
    for case, method in CASES.items():
        data["cases"][case] = measure(upstream, work, case, method, paths[case])
        print(f"Verified {case}", flush=True)
    data.update(summarize(data))
    print(data["ms"], data["speedup"])
    SNAPSHOT.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    repo = source_tree("stellar", Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None)
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        benchmark(repo, Path(tmp))
