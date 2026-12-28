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
from time import perf_counter_ns
import tomllib

from scratch import build_dirs, scratch
from upstream import ROOT, REFERENCE, PINS, cargo_executable, exports, matched_sources, source_tree

# The five source pairs on the comparison page.
CASES = dict(increment="increment", atomic_swap="swap", token="mint",
             liquidity_pool="deposit", timelock="claim")
EDITS = 12
SNAPSHOT = ROOT / "conformance/build_times.json"


def checked_exports(path):
    subprocess.run(["wasm-tools", "validate", path], check=True)
    return exports(path)


def signatures(path):
    spec = subprocess.check_output(
        ["stellar", "contract", "info", "interface", "--wasm", path, "--output", "json", "-q"])
    return {f["name"]: ([(p["name"], p["type"]) for p in f["inputs"]], f["outputs"])
            for item in json.loads(spec) if (f := item.get("function_v0"))}


def check_pair(case, soro, rust):
    baseline = checked_exports(soro)
    functions = signatures(soro)
    if (baseline != checked_exports(rust) or baseline != functions.keys()
            or CASES[case] not in baseline or functions != signatures(rust)):
        raise ValueError(f"{case}: mismatched exports or function signatures")
    return baseline


def build(command, cwd):
    start = perf_counter_ns()
    result = subprocess.run(command, cwd=cwd, capture_output=True)
    elapsed = perf_counter_ns() - start
    if result.returncode:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        result.check_returncode()
    return elapsed


def rename_export(text, method, name):
    """Apply the same edit to the Rust and Soro copies."""
    edited, count = re.subn(rf"^([ \t]*pub fn ){re.escape(method)}\(", rf"\g<1>{name}(", text, flags=re.M)
    if count != 1:
        raise ValueError(f"expected one export of {method}, found {count}")
    return edited


def measure(upstream, work, case, method, example):
    crate = work / case
    shutil.copytree(upstream / case, crate, ignore=shutil.ignore_patterns("target", ".git"))
    manifest = tomllib.loads((crate / "Cargo.toml").read_text())
    package = manifest["package"]["name"].replace("-", "_")
    source = crate / "main.soro"
    shutil.copyfile(ROOT / "examples" / example, source)
    sources = [source, crate / "src" / ("contract.rs" if case == "token" else "lib.rs")]
    outputs = [source.with_suffix(".wasm"), work / f"target/wasm32v1-none/release/{package}.wasm"]
    commands = [[work / "soro", "build", "main.soro"],
                ["stellar", "contract", "build", "--locked", "-q"]]
    originals = [p.read_text() for p in sources]

    # Warm both pipelines and require the exact artifacts used by report.py.
    for command, path, directory in zip(commands, outputs, [ROOT / "target/benchmarks", REFERENCE]):
        build(command, crate)
        if path.read_bytes() != (directory / f"{case}.wasm").read_bytes():
            raise ValueError(f"{case}: {path} differs from differential artifact")
    baseline = check_pair(case, *outputs)
    hashes = [sha256(path.read_bytes()).hexdigest() for path in outputs]
    samples = []
    for i in range(EDITS):
        name = f"{method}{i:02}"
        for path, text in zip(sources, originals, strict=True):
            path.write_text(rename_export(text, method, name))
        pair = [0, 0]
        for side in (i % 2, 1 - i % 2):
            pair[side] = build(commands[side], crate)
        for path in outputs:
            if checked_exports(path) != (baseline - {method}) | {name}:
                raise ValueError(f"{case}: incorrect exports after edit {i} in {path}")
        samples.append(pair)
    return dict(method=method, sha256=hashes, ns=samples)


def summarize(data):
    if data["cases"].keys() != CASES.keys():
        raise ValueError("Unexpected timing inventory")
    times = {}
    for case, row in data["cases"].items():
        samples = row["ns"]
        if (row["method"] != CASES[case] or len(samples) != EDITS
                or any(len(pair) != 2 or any(type(ns) is not int or ns <= 0 for ns in pair)
                       for pair in samples)):
            raise ValueError(f"{case}: incomplete build timings")
        times[case] = [median(values) / 1_000_000 for values in zip(*samples)]
    speedup = median(r / s for s, r in times.values())
    return dict(ms=times, speedup=f"{speedup:.0f}×")


def checked_timings(artifacts):
    data = json.loads(SNAPSHOT.read_text())
    stale = []
    for case in CASES:
        soro, rust = data["cases"][case]["sha256"]
        if artifacts.get(case, {}).get("sha256") != [[soro], rust]:
            stale.append(case)
    if stale or data["stellarRevision"] != PINS["stellar"][1]:
        raise ValueError(f"Stale Stellar build-time snapshot (changed binaries: {stale}). "
                         "Run conformance/build_times.py, then rerun this report.")
    if not re.fullmatch("[0-9a-f]{40}", data["soroRevision"]):
        raise ValueError("Invalid timed Soro revision")
    if any(data.get(key) != value for key, value in summarize(data).items()):
        raise ValueError("Build-time summary does not match paired samples")
    return data


def source_revision():
    # report.py can already have updated the tables and recorded measurements.
    inputs = [".cargo", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.rs", "crates", "src",
              "stdlib", "packages", "examples", "conformance/build_times.py", "conformance/stellar-tests.txt",
              "conformance/upstream.py", "conformance/scratch.py", "conformance/pins.json"]
    changed = subprocess.check_output(["git", "status", "--porcelain", "--", *inputs], cwd=ROOT, text=True)
    if changed:
        raise SystemExit(f"Commit the compiler and benchmark inputs before timing:\n{changed}")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def benchmark(upstream, work):
    revision = source_revision()
    shutil.copy2(cargo_executable("build", "--release", "--bin", "soro"), work / "soro")
    os.environ.update(CARGO_NET_OFFLINE="true", **build_dirs(work / "target"))
    paths = dict(matched_sources("stellar"))
    cpu = platform.processor()
    if platform.system() == "Linux":
        info = Path("/proc/cpuinfo").read_text().splitlines()
        cpu = next((line.split(":")[1].strip() for line in info if line.startswith("model name")), cpu)
    data = dict(
        stellarRevision=PINS["stellar"][1],
        soroRevision=revision,
        system=platform.system(), cpu=cpu,
        rustc=subprocess.check_output(["rustc", "-V"], text=True).strip(),
        stellar=subprocess.check_output(["stellar", "--version"], text=True).splitlines()[0],
        cases={},
    )
    for case, method in CASES.items():
        data["cases"][case] = measure(upstream, work, case, method, paths[case])
        print(f"Verified {case}", flush=True)
    data.update(summarize(data))
    print(data["ms"], data["speedup"])
    if source_revision() != revision:
        raise SystemExit("Checkout changed while timing builds")
    SNAPSHOT.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    repo = source_tree("stellar", Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None)
    with scratch("build-times", ROOT / "target") as work:
        benchmark(repo, work)
