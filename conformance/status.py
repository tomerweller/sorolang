"""Check each matched contract and invocation; publish the current measurements."""
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

from build_times import SNAPSHOT, summarize
from measurements import check_costs, soro_sources
from sizes import TABLE, build_tools, matched, replay_sizes, table_row
from upstream import REPOS, ROOT, STELLAR_MODULES, ensure_source, source_size, rust_sources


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
    log = subprocess.check_output(
        ["cargo", "test", "--locked", "--test", "correctness", "blend::", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env=dict(os.environ, SORO_TRACE_METER="1"), text=True)
    labels = {"factory_parity": "factory", "pool_setup": "pool", "backstop_lifecycle": "backstop"}
    traces = {}
    observations = {}
    name = None
    for line in log.splitlines():
        test = re.search(r"\bblend::(\w+)", line)
        if test:
            name = labels.get(test[1])
        if "BLEND_SIZE" in line:
            match = re.search(r"BLEND_SIZE,(\d+),(\d+),([a-f0-9]{64}),([a-f0-9]{64})$", line)
            if not match or name is None or name in traces:
                raise SystemExit(f"Unexpected Blend size: {line}")
            traces[name] = {}
            observations[name] = []
            contract("blend/" + name, [Path(f"examples/blend/{name}.soro")],
                     root / ("pool-factory" if name == "factory" else name),
                     Path(f"target/reference/blend_{name}.wasm"),
                     ([int(match[1]), int(match[2])], [match[3], match[4]]))
        if line.startswith("TRACE_METER,"):
            if name not in traces:
                raise SystemExit(f"Unexpected Blend trace: {line}")
            _, digest, op, ok, instructions, mem = line.split(",")
            traces[name].setdefault(digest, []).append((op, ok, int(instructions), int(mem)))
        if line.startswith("BLEND_COST "):
            observations[name].append(json.loads(line.removeprefix("BLEND_COST ")))
    if set(traces) != set(labels.values()):
        raise SystemExit("Incomplete Blend measurements")
    records = []
    for name, scenarios in {"factory": [("factory", 13)], "pool": [("pool", 107)],
                            "backstop": [("backstop", 20), ("rewards", 22)]}.items():
        implementations = traces[name]
        (s,), r = artifacts["blend/" + name]["sha256"]
        if set(implementations) != {s, r}:
            raise SystemExit(f"Unexpected Blend implementations: {name}")
        rust, soro = implementations[r], implementations[s]
        expected = [(case, i) for case, count in scenarios for i in range(count)]
        nondeploy = []
        for (case, i), row in zip(expected, observations[name], strict=True):
            label = f"blend/{case} #{i}"
            if ((row["scenario"], row["ordinal"]) != (case, i)
                    or (row["method"] == "__constructor") != (i == 0)):
                raise SystemExit(f"Unexpected Blend observation: {label}")
            vectors = row["soro"], row["sdk"]
            if any(len(v) != 16 or any(type(n) is not int or n < 0 for n in v) for v in vectors):
                raise SystemExit(f"Malformed Blend costs: {label}")
            check_costs(label, dict(enumerate(zip(*vectors))))
            records.append(dict(contract=name, sha256=[s, r], **row))
            if i:
                nondeploy.append(row)
        for i, (a, b, row) in enumerate(zip(soro, rust, nondeploy, strict=True)):
            ok = "true" if row["outcome"].startswith("ok:") else "false"
            if (a[:2] != b[:2] or a[:2] != (row["method"], ok)
                    or list(a[2:]) != row["soro"][:2] or list(b[2:]) != row["sdk"][:2]):
                raise SystemExit(f"Unpaired invocation {name} #{i}")
            label = f"blend/{name} #{i} {a[0]}" + (" (rejected)" if a[1] == "false" else "")
            cpu[label] = [a[2], b[2]]
            memory[label] = [a[3], b[3]]
            check_costs(label, {"cpu": cpu[label], "memory": memory[label]})
    Path("conformance/blend-costs.jsonl").write_text("".join(
        json.dumps(record, sort_keys=True) + "\n" for record in records))


def reduction(rows):
    return f"{median(100 * (1 - a/b) for a, b in rows.values()):.1f}%"


def native_calls():
    """Check every call, retaining the least favorable ratio per entry point."""
    run = subprocess.run(
        ["cargo", "test", "--locked", "--lib", "paired_invocations", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env={k: v for k, v in os.environ.items() if k != "SORO_METER_CASE"},
        text=True, stdout=subprocess.PIPE)
    if run.returncode:
        print(run.stdout[-4000:])
        run.check_returncode()
    calls, worst = {}, {}
    for line in run.stdout.splitlines():
        if "PAIRED " not in line:
            continue
        case, rest = line.split("PAIRED ", 1)[1].split(" ", 1)
        test, method, a, b = rest.rsplit(" ", 3)
        pair = [int(a), int(b)]
        key = f"{case} · {method}"
        label = f"{key} {test}"
        if label in calls:
            raise SystemExit(f"Duplicate paired invocation: {label}")
        calls[label] = pair
        if key not in worst or pair[0] * worst[key][1] > worst[key][0] * pair[1]:
            worst[key] = pair
    if len(calls) < 3596 or f"Measured {len(calls)} calls, 0 regressions" not in run.stdout:
        raise SystemExit("Incomplete paired native test measurements")
    print("Native calls", len(calls), "entry points", len(worst))
    return calls, worst


modules, counts, cpu, memory = {}, {}, {}, {}
artifacts, core = {}, {}
sizes = replay_sizes(Path(sys.argv[1]).read_text())
os.chdir(ROOT)
build_tools()
for key in REPOS:
    repo = ensure_source(key)
    for line in Path(f"conformance/{key}-tests.txt").read_text().splitlines():
        if line.startswith(" ") or line.endswith("\tPENDING"):
            continue
        case, source, _ = line.split("\t")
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
if len(cpu) != 158 or len(operations) < 19:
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
