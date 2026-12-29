"""Check each matched contract and invocation; publish the current measurements."""
import json
import os
from pathlib import Path
from statistics import median
import sys

from benchmark import BLEND, benchmark, blend_measurements, stellar_cpu
from build_times import checked_timings
from measurements import soro_sources
from paired import NATIVE, read_runs, unique
from sizes import TABLE, check_limits, matched, replay_sizes, table_row
from suites import attempt, missing_builds, native_journal
from upstream import REPOS, ROOT, STELLAR_MODULES, ensure_source, matched_sources, source_size, rust_sources


class Contracts:
    def __init__(self):
        self.artifacts = {}
        self.lines = {}

    def add(self, case, source, crate, reference, evidence):
        if case in self.artifacts:
            raise ValueError(f"Duplicate contract: {case}")
        self.artifacts[case] = matched(case, [source], reference, evidence)
        self.lines[case] = [source_size(soro_sources([source]))[0], source_size(rust_sources(crate))[0]]

    def replay(self, run, key):
        sizes = replay_sizes(ROOT, run, key)
        repo = ensure_source(key)
        failures = []
        for case, source in matched_sources(key):
            with attempt(failures, case):
                if case not in sizes:
                    raise ValueError(f"Missing replay size: {case}")
                self.add(case, Path("examples", source), repo / case,
                         Path("target/reference/matched", case, "reference.wasm"), sizes.pop(case))
        if sizes:
            failures.append(ValueError(f"Unexpected sizes: {list(sizes)}"))
        if failures:
            raise ExceptionGroup(f"failed {key} artifacts", failures)


def blend(contracts):
    path = benchmark("blend", BLEND, "correctness", "blend::", "--", "--ignored")
    measured, records = blend_measurements(path)
    root = ensure_source("blend")
    for name, artifact in measured.items():
        contracts.add("blend/" + name, Path(f"examples/blend/{name}.soro"),
                      root / ("pool-factory" if name == "factory" else name),
                      Path(f"target/reference/blend_{name}.wasm"), artifact)
    cpu, memory = {}, {}
    counts = dict.fromkeys(measured, 0)
    for row in records:
        if row["ordinal"]:
            name = row["contract"]
            label = f"blend/{name} #{counts[name]} {row['method']}"
            if row["outcome"].startswith("error:"):
                label += " (rejected)"
            cpu[label] = [row["soro"][0], row["sdk"][0]]
            memory[label] = [row["soro"][1], row["sdk"][1]]
            counts[name] += 1
    if len(cpu) != 203:
        raise ValueError("Incomplete host measurements")
    return cpu, memory, records


def reduction(rows):
    return f"{median(100 * (1 - a/b) for a, b in rows.values()):.1f}%"


def native_calls(artifacts):
    """Check every call, retaining the least favorable ratio per entry point."""
    run, = read_runs(native_journal(), NATIVE, "", native_artifacts=artifacts)
    calls, worst = {}, {}
    for call in run.calls:
        if call.deployment:
            continue
        pair = [call.costs.soro[0], call.costs.sdk[0]]
        key = f"{call.case} · {call.method}"
        label = f'{key} "{call.scenario}" #{call.ordinal}'
        if label in calls:
            raise SystemExit(f"Duplicate paired invocation: {label}")
        calls[label] = pair
        if key not in worst or pair[0] * worst[key][1] > worst[key][0] * pair[1]:
            worst[key] = pair
    print("Native calls", len(calls), "entry points", len(worst))
    return calls, worst


def section(path, name, body):
    start, end = f"<!-- {name} -->", f"<!-- /{name} -->"
    before, rest = path.read_text().split(start)
    _, after = rest.split(end)
    return before + start + "\n" + body + "\n" + end + after


def snapshots(run):
    contracts = Contracts()
    artifacts = contracts.artifacts
    failures = []
    for key in REPOS:
        with attempt(failures, f"{key} replay"):
            contracts.replay(run, key)
    with attempt(failures, "Stellar benchmarks"):
        stellar = json.loads(Path("conformance/benchmarks.json").read_text(), object_pairs_hook=unique)
        operations = stellar_cpu(stellar)
        for case in STELLAR_MODULES:
            if stellar["artifacts"][Path(case).name] != artifacts.get(case):
                raise ValueError(f"{case}: benchmark and replay artifacts differ")
    with attempt(failures, "build times"):
        timings = checked_timings(artifacts)
    with attempt(failures, "native calls"):
        native, worst = native_calls(artifacts)
    with attempt(failures, "Blend"):
        if missing_builds(["blend"]):
            raise ValueError("missing Blend reference build")
        cpu, memory, records = blend(contracts)
    with attempt(failures, "deployable and core WASM limits"):
        check_limits(artifacts)
    if failures:
        raise ExceptionGroup("failed benchmark checks", failures)

    modules = {case: row["full"] for case, row in artifacts.items()}
    core = {case: row["core"] for case, row in artifacts.items()}
    metrics = {"modules": modules, "lines": contracts.lines, "cpu": cpu | operations | native}
    for metric, rows in metrics.items():
        for prefix in ("examples/", "blend/", ""):
            group = {k: v for k, v in rows.items() if k.startswith(prefix)}
            if group:
                print(metric, prefix or "all", len(group), reduction(group), *map(sum, zip(*group.values())))
    for metric in ("lines", "cpu"):
        for case, (soro, rust) in metrics[metric].items():
            if soro > rust:
                raise ValueError(f"{case} {metric}: Soro {soro} exceeds Rust {rust}")
    summary = {key: reduction(rows) for key, rows in metrics.items()}
    summary["core"] = reduction(core)
    print("core all", len(core), summary["core"], *map(sum, zip(*core.values())))
    data = dict(modules=modules, core=core, artifacts=artifacts, lines=contracts.lines, blendCpu=cpu,
                blendMemory=memory, nativeCpu=worst, nativeCount=len(native), summary=summary)
    report = [
        "# WASM sizes across Stellar, OpenZeppelin and Blend", "",
        f"Across the same {len(modules)} cases, the median reduction relative to Rust is "
        f"**{summary['modules']} deployable** and **{summary['core']} core**. "
        "[Methodology](README.md#current-measurements) · [Artifact hashes](status.json)", "",
        *TABLE,
        *(table_row(case, row) for case, row in artifacts.items()),
    ]
    benchmarks = f"""
| Faster rebuilds | Smaller deployable WASM | Smaller core WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: | ---: | ---: |
| **{timings['speedup']}** | **{summary['modules']}** | **{summary['core']}** | **{summary['cpu']}** | **{summary['lines']}** |

Medians vs. the Soroban Rust SDK: [warm CLI rebuilds after an export rename](conformance/README.md#contract-build-times) on {len(timings['ms'])} Stellar examples, WASM and source sizes for {len(modules)} cases with matching export names, and modeled CPU for {len(metrics['cpu']):,} paired calls.
Core counts the header and all standard sections, excluding custom sections. Only the complete WASM is for deployment. Soro has a larger core in [{sum(s > r for s, r in core.values())} of {len(core)} cases](conformance/SIZES.md).
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
""".strip()
    rows = [
        f"Median Rust/Soro rebuild time: **{timings['speedup']}** across {len(timings['ms'])} Stellar examples.",
        f"Measured [Soro `{timings['soroRevision'][:7]}`](https://github.com/tomerweller/sorolang/tree/{timings['soroRevision']}) "
        f"on {timings['system']} ({timings['cpu']}), Rust {timings['rustc'].split()[1]}, "
        f"Stellar CLI {timings['stellar'].split()[1]} and Soroban SDK 30.0.0.",
        "",
        "| Contract | Renamed export | Soro (ms) | Rust SDK (ms) | Rust / Soro |",
        "| --- | --- | ---: | ---: | ---: |",
    ]
    for case, (s, r) in timings["ms"].items():
        rows.append(f"| {case} | `{timings['cases'][case]['method']}` | {s:.3f} | {r:.3f} | {r/s:.0f}× |")
    readme, guide = Path("README.md"), Path("conformance/README.md")
    return {
        Path("conformance/blend-costs.jsonl"): "".join(json.dumps(row, sort_keys=True) + "\n" for row in records),
        Path("conformance/status.json"): json.dumps(data, indent=2) + "\n",
        Path("conformance/SIZES.md"): "\n".join(report) + "\n",
        readme: section(readme, "benchmarks", benchmarks),
        guide: section(guide, "build-times", "\n".join(rows)),
    }


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "--run":
        raise SystemExit("Usage: python3 conformance/status.py --run REPLAY_ID")
    os.chdir(ROOT)
    for path, text in snapshots(sys.argv[2]).items():
        path.write_text(text)
