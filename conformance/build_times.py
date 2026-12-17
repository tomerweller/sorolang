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

from upstream import ROOT, REFERENCE, PINS, exports, source_tree

# The five source pairs on the comparison page. Account is not included:
# its __check_auth uses different SDK and Soro argument and result types.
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


def rename_soro(text, method, name):
    """Edit only the timed copy. The Swap proof names the export twice."""
    def rename(source, prefix):
        pattern = rf"^({prefix}){re.escape(method)}\("
        edited, count = re.subn(pattern, rf"\g<1>{name}(", source, flags=re.M)
        if count != 1:
            raise ValueError(f"expected one {prefix}{method}(, found {count}")
        return edited

    text = rename(text, "    entry ")
    body, marker, spec = text.partition("\n    spec {\n")
    if method == "swap" and marker:
        spec = rename(spec, "        ")
        spec = rename(spec, "            call ")
    return body + marker + spec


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
    if originals[0].count(f"entry {method}(") != 1 or originals[1].count(signature) != 1:
        raise ValueError(f"{case}: expected exactly one export of {method} on each side")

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
        source.write_text(rename_soro(originals[0], method, name))
        sources[1].write_text(originals[1].replace(signature, f"pub fn {name}("))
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
                or any(len(pair) != 2 or min(pair) <= 0 for pair in samples)):
            raise ValueError(f"{case}: incomplete build timings")
        times[case] = [median(values) / 1_000_000 for values in zip(*samples)]
    speedup = median(r / s for s, r in times.values())
    return dict(ms=times, speedup=f"{speedup:.0f}×")


def benchmark(upstream, work):
    os.environ.update(CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(work / "target"))
    paths = dict(line.split("\t")[:2] for line in (ROOT / "conformance/stellar-tests.txt")
                 .read_text().splitlines() if "\t" in line)
    cpu = platform.processor()
    if platform.system() == "Linux":
        info = Path("/proc/cpuinfo").read_text().splitlines()
        cpu = next((line.split(":")[1].strip() for line in info if line.startswith("model name")), cpu)
    data = dict(
        stellarRevision=PINS["stellar"][1],
        soroRevision=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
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
    SNAPSHOT.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    repo = source_tree("stellar", Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None)
    with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
        benchmark(repo, Path(tmp))
