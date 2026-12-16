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
from upstream import REPOS, ROOT, EXTRA_EXPORTS, ensure_source, source_size, rust_sources


def contract(case, sources, crate, size):
    modules[case] = size
    counts[case] = [source_size(sources)[0], source_size(rust_sources(crate))[0]]


def blend():
    root = ensure_source("blend")
    log = subprocess.check_output(
        ["cargo", "test", "--locked", "--test", "correctness", "blend::", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env=dict(os.environ, SORO_TRACE_METER="1"), text=True)
    labels = {"factory_parity": "factory", "pool_setup": "pool", "backstop_lifecycle": "backstop"}
    traces = {}
    name = None
    for line in log.splitlines():
        test = re.search(r"\bblend::(\w+)", line)
        if test:
            name = labels.get(test[1])
        match = re.search(r"BLEND_SIZE,(\d+),(\d+)", line)
        if match:
            if name is None or name in traces:
                raise SystemExit(f"Unexpected Blend size: {line}")
            traces[name] = {}
            contract("blend/" + name, [Path(f"examples/blend/{name}.soro")],
                     root / ("pool-factory" if name == "factory" else name),
                     [int(match[1]), int(match[2])])
        if line.startswith("TRACE_METER,"):
            if name not in traces:
                raise SystemExit(f"Unexpected Blend trace: {line}")
            _, digest, op, ok, instructions, mem = line.split(",")
            traces[name].setdefault(digest, []).append((op, ok, int(instructions), int(mem)))
    if set(traces) != set(labels.values()):
        raise SystemExit("Incomplete Blend measurements")
    for name, implementations in traces.items():
        rust, soro = implementations.values()
        for i, (a, b) in enumerate(zip(soro, rust, strict=True)):
            if a[:2] != b[:2]:
                raise SystemExit(f"Unpaired invocation {name} #{i}")
            label = f"blend/{name} #{i} {a[0]}" + (" (rejected)" if a[1] == "false" else "")
            cpu[label] = [a[2], b[2]]
            memory[label] = [a[3], b[3]]
            check_costs(label, {"cpu": cpu[label], "memory": memory[label]})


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
sizes = {case: [int(a), int(b)] for case, a, b in re.findall(
    r"^SIZE (\S+) (\d+) (\d+)$", Path(sys.argv[1]).read_text(), re.M)}
os.chdir(ROOT)
for key in REPOS:
    repo = ensure_source(key)
    for line in Path(f"conformance/{key}-tests.txt").read_text().splitlines():
        if line.startswith(" ") or line.endswith("\tPENDING"):
            continue
        case, source, _ = line.split("\t")
        files = [Path("examples", source)]
        if case == "deep_contract_auth":
            files = list(Path("examples/deep_contract_auth").glob("?.soro"))
        pair = sizes.pop(case)
        if case not in EXTRA_EXPORTS:
            contract(case, soro_sources(files), repo / case, pair)
if sizes:
    raise SystemExit(f"Unexpected sizes: {list(sizes)}")
blend()
stellar = json.loads(Path("conformance/benchmarks.json").read_text())
operations = {f"{case}.{op}": stats["cpu"] for case, calls in stellar["operations"].items()
              for op, stats in calls.items()}
if len(cpu) < 134 or len(operations) < 19:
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
timings = json.loads(SNAPSHOT.read_text())
builds = summarize(timings)
if any(timings.get(key) != value for key, value in builds.items()):
    raise SystemExit("Build-time summary does not match paired samples")
data = dict(modules=modules, lines=counts, blendCpu=cpu, blendMemory=memory,
            nativeCpu=worst, nativeCount=len(native), summary=summary)
Path("conformance/status.json").write_text(json.dumps(data, indent=2) + "\n")
readme = Path("README.md")
start, end = "<!-- benchmarks -->", "<!-- /benchmarks -->"
before, rest = readme.read_text().split(start)
_, after = rest.split(end)
readme.write_text(before + start + f"""
| Faster rebuilds | Smaller WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: | ---: |
| **{builds['speedup']}** | **{summary['modules']}** | **{summary['cpu']}** | **{summary['lines']}** |

Medians vs. the Soroban Rust SDK: [warm CLI rebuilds after an export rename](conformance/README.md#contract-build-times) on {len(builds['ms'])} Stellar examples, WASM and source sizes for {len(modules)} cases with matching export names, and modeled CPU for {len(metrics['cpu']):,} paired calls.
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
