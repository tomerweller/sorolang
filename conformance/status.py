"""Check each matched contract and invocation; publish the current measurements."""
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys

from benchmark import BLEND, benchmark, blend_measurements
from build_times import SNAPSHOT, summarize
from measurements import soro_sources
from paired import NATIVE, read_runs
from sizes import TABLE, build_tools, matched, replay_sizes, table_row
from upstream import REPOS, ROOT, STELLAR_MODULES, ensure_source, matched_sources, source_size, rust_sources


def contract(case, files, crate, reference, evidence):
    if case in artifacts:
        raise SystemExit(f"Duplicate contract: {case}")
    row = matched(case, files, reference, evidence)
    artifacts[case] = row
    modules[case] = row["full"]
    core[case] = row["core"]
    counts[case] = [source_size(soro_sources(files))[0], source_size(rust_sources(crate))[0]]


def blend():
    root = ensure_source("blend")
    path = benchmark("blend", BLEND, "correctness", "blend::", "--", "--ignored")
    measured, records = blend_measurements(path)
    for name, artifact in measured.items():
        contract("blend/" + name, [Path(f"examples/blend/{name}.soro")],
                 root / ("pool-factory" if name == "factory" else name),
                 Path(f"target/reference/blend_{name}.wasm"), artifact)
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
    Path("conformance/blend-costs.jsonl").write_text("".join(
        json.dumps(record, sort_keys=True) + "\n" for record in records))


def reduction(rows):
    return f"{median(100 * (1 - a/b) for a, b in rows.values()):.1f}%"


def native_calls():
    """Check every call, retaining the least favorable ratio per entry point."""
    path = ROOT / "target/native-costs.jsonl"
    path.unlink(missing_ok=True)
    env = dict(os.environ, SORO_METER_EVIDENCE=str(path))
    env.pop("SORO_METER_CASE", None)
    subprocess.run(
        ["cargo", "test", "--locked", "--lib", "paired_invocations", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env=env, check=True)
    run, = read_runs(path, NATIVE, "", strict=False, native_artifacts=artifacts)
    calls, worst = {}, {}
    for call in run.calls:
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


if len(sys.argv) != 1:
    raise SystemExit("Usage: python3 conformance/status.py (reads target/replay-{stellar,oz}.jsonl)")

modules, counts, cpu, memory = {}, {}, {}, {}
artifacts, core = {}, {}
os.chdir(ROOT)
build_tools()
for key in REPOS:
    sizes = replay_sizes(ROOT / f"target/replay-{key}.jsonl")
    repo = ensure_source(key)
    for case, source in matched_sources(key):
        files = [Path("examples", source)]
        if case not in sizes:
            raise SystemExit(f"Missing replay size: {case}")
        contract(case, files, repo / case, Path("target/reference/matched", case, "reference.wasm"),
                 sizes.pop(case))
    if sizes:
        raise SystemExit(f"Unexpected sizes: {list(sizes)}")
blend()
stellar = json.loads(Path("conformance/benchmarks.json").read_text())
for case in STELLAR_MODULES:
    if stellar["artifacts"][Path(case).name] != artifacts[case]:
        raise SystemExit(f"{case}: benchmark and replay artifacts differ")
operations = {f"{case}.{op}": stats["cpu"] for case, calls in stellar["operations"].items()
              for op, stats in calls.items()}
if len(cpu) != 203 or len(operations) < 19:
    raise SystemExit("Incomplete host measurements")
native, worst = native_calls()
metrics = {"modules": modules, "lines": counts, "cpu": cpu | operations | native}
for metric, rows in metrics.items():
    for prefix in ("examples/", "blend/", ""):
        group = {k: v for k, v in rows.items() if k.startswith(prefix)}
        if group:
            print(metric, prefix or "all", len(group), reduction(group), *map(sum, zip(*group.values())))
    for case, (soro, rust) in rows.items():
        if soro > rust:
            raise SystemExit(f"{case} {metric}: Soro {soro} exceeds Rust {rust}")
summary = {key: reduction(rows) for key, rows in metrics.items()}
summary["core"] = reduction(core)
print("core all", len(core), summary["core"], *map(sum, zip(*core.values())))
for case, (s, r) in core.items():
    if s > r:
        print(f"{case} core: {s} vs {r} ({100*(s/r-1):+.1f}%)")
timings = json.loads(SNAPSHOT.read_text())
builds = summarize(timings)
if any(timings.get(key) != value for key, value in builds.items()):
    raise SystemExit("Build-time summary does not match paired samples")
data = dict(modules=modules, core=core, artifacts=artifacts, lines=counts, blendCpu=cpu, blendMemory=memory,
            nativeCpu=worst, nativeCount=len(native), summary=summary)
Path("conformance/status.json").write_text(json.dumps(data, indent=2) + "\n")
report = [
    "# WASM sizes across Stellar, OpenZeppelin and Blend", "",
    f"Across the same {len(modules)} cases, the median reduction relative to Rust is "
    f"**{summary['modules']} deployable** and **{summary['core']} core**. "
    "[Methodology](README.md#current-measurements) · [Artifact hashes](status.json)", "",
    *TABLE,
    *(table_row(case, artifacts[case]) for case in modules),
]
if artifacts.keys() - modules.keys():
    report += ["", "## Additional exports (outside both medians)", "", *TABLE,
               *(table_row(case, artifacts[case]) for case in sorted(artifacts.keys() - modules.keys()))]
Path("conformance/SIZES.md").write_text("\n".join(report) + "\n")
readme = Path("README.md")
start, end = "<!-- benchmarks -->", "<!-- /benchmarks -->"
before, rest = readme.read_text().split(start)
_, after = rest.split(end)
readme.write_text(before + start + f"""
| Faster rebuilds | Smaller deployable WASM | Smaller core WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: | ---: | ---: |
| **{builds['speedup']}** | **{summary['modules']}** | **{summary['core']}** | **{summary['cpu']}** | **{summary['lines']}** |

Medians vs. the Soroban Rust SDK: [warm CLI rebuilds after an export rename](conformance/README.md#contract-build-times) on {len(builds['ms'])} Stellar examples, WASM and source sizes for {len(modules)} cases with matching export names, and modeled CPU for {len(metrics['cpu']):,} paired calls.
Core counts the header and all standard sections, excluding custom sections. Only the complete WASM is for deployment. Soro has a larger core in [{sum(s > r for s, r in core.values())} of {len(core)} cases](conformance/SIZES.md).
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
""" + end + after)

guide = Path("conformance/README.md")
before, rest = guide.read_text().split("<!-- build-times -->")
_, after = rest.split("<!-- /build-times -->")
rows = [
    f"Median Rust/Soro rebuild time: **{builds['speedup']}** across {len(builds['ms'])} Stellar examples.",
    f"Measured [Soro `{timings['soroRevision'][:7]}`](https://github.com/tomerweller/sorolang/tree/{timings['soroRevision']}) "
    f"on {timings['system']} ({timings['cpu']}), Rust {timings['rustc'].split()[1]}, "
    f"Stellar CLI {timings['stellar'].split()[1]} and Soroban SDK 30.0.0.",
    "",
    "| Contract | Renamed export | Soro (ms) | Rust SDK (ms) | Rust / Soro |",
    "| --- | --- | ---: | ---: | ---: |",
]
for case, (s, r) in builds["ms"].items():
    rows.append(f"| {case} | `{timings['cases'][case]['method']}` | {s:.3f} | {r:.3f} | {r/s:.0f}× |")
guide.write_text(before + "<!-- build-times -->\n" + "\n".join(rows) + "\n<!-- /build-times -->" + after)
