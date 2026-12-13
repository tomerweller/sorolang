"""Check each matched contract and invocation; publish the current measurements."""
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

from upstream import REFERENCE, REPOS, ROOT


def source_tree(key, default, revision):
    path = Path(os.getenv(key.upper() + "_SOURCE", REFERENCE / default))
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
    if head.strip() != revision:
        raise SystemExit(f"Expected {path} at {revision}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=path, check=True)
    return path


def lines(paths):
    count = 0
    for path in paths:
        text = path.read_text()
        if path.suffix == ".rs":
            text = re.split(r"#\[cfg\(test\)\]\s*(?:pub )?mod tests? \{", text)[0]
        # Preserve quoted URLs and comment markers inside strings.
        text = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*.*?\*/',
                      lambda m: m[0] if m[0].startswith('"') else " ", text, flags=re.S)
        count += sum(line.strip() not in {"", "#[cfg(test)]", "mod test;", "mod tests;",
                                          "mod proptest;", "mod testutils;"}
                     for line in text.splitlines())
    if not count:
        raise SystemExit("Missing contract source")
    return count


def contract(case, sources, crate, size):
    rust = [p for p in (crate / "src").rglob("*.rs")
            if not p.name.startswith(("test", "proptest")) and "test" not in p.parts]
    modules[case] = size
    counts[case] = [lines(sources), lines(rust)]


def blend():
    root = source_tree("blend", "blend-v2", "c19abee5b9be4f49e0cda9057e87d343e5dcc095")
    log = subprocess.check_output(
        ["cargo", "test", "--locked", "--test", "correctness", "blend::", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env=dict(os.environ, SORO_TRACE_METER="1"), text=True)
    traces = {}
    for line in log.splitlines():
        match = re.search(r"blend::(\w+?)_\w+ .*BLEND_SIZE,(\d+),(\d+)", line)
        if match:
            name = match[1]
            traces[name] = {}
            contract("blend/" + name, [Path(f"examples/blend/{name}.soro")],
                     root / ("pool-factory" if name == "factory" else name),
                     [int(match[2]), int(match[3])])
        if line.startswith("TRACE_METER,"):
            _, digest, op, ok, instructions, mem = line.split(",")
            traces[name].setdefault(digest, []).append((op, ok, int(instructions), int(mem)))
    if set(traces) != {"factory", "pool", "backstop"}:
        raise SystemExit("Incomplete Blend measurements")
    for name, implementations in traces.items():
        rust, soro = implementations.values()
        for i, (a, b) in enumerate(zip(soro, rust, strict=True)):
            if a[:2] != b[:2]:
                raise SystemExit(f"Unpaired invocation {name} #{i}")
            label = f"blend/{name} #{i} {a[0]}" + (" (rejected)" if a[1] == "false" else "")
            cpu[label] = [a[2], b[2]]
            memory[label] = [a[3], b[3]]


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
        calls[f"{key} {test}"] = pair
        if key not in worst or pair[0] * worst[key][1] > worst[key][0] * pair[1]:
            worst[key] = pair
    if len(calls) < 3395 or f"Measured {len(calls)} calls, 0 regressions" not in run.stdout:
        raise SystemExit("Incomplete paired native test measurements")
    print("Native calls", len(calls), "entry points", len(worst))
    return calls, worst


os.chdir(ROOT)
modules, counts, cpu, memory = {}, {}, {}, {}
sizes = {case: [int(a), int(b)] for case, a, b in re.findall(
    r"^SIZE (\S+) (\d+) (\d+)$", Path(sys.argv[1]).read_text(), re.M)}
for key, (_, revision) in REPOS.items():
    repo = source_tree(key, "upstream" if key == "stellar" else key, revision)
    for line in Path(f"conformance/{key}-tests.txt").read_text().splitlines():
        if line.startswith(" ") or line.endswith("\tPENDING"):
            continue
        case, source, _ = line.split("\t")
        files = [Path("examples", source)]
        if case == "deep_contract_auth":
            files = list(Path("examples/deep_contract_auth").glob("?.soro"))
        contract(case, files, repo / case, sizes.pop(case))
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
data = dict(modules=modules, lines=counts, blendCpu=cpu, blendMemory=memory,
            nativeCpu=worst, nativeCount=len(native), summary=summary)
Path("conformance/status.json").write_text(json.dumps(data, indent=2) + "\n")
readme = Path("README.md")
start, end = "<!-- benchmarks -->", "<!-- /benchmarks -->"
before, rest = readme.read_text().split(start)
_, after = rest.split(end)
readme.write_text(before + start + f"""
| Smaller WASM | Fewer CPU instructions | Fewer source lines |
| ---: | ---: | ---: |
| **{summary['modules']}** | **{summary['cpu']}** | **{summary['lines']}** |

Median reductions against Soroban Rust across {len(modules)} matched contracts and {len(metrics['cpu'])} metered calls.
[Explore Soro vs. Rust](https://tomerweller.com/sorolang/compare/) · [Reproduce the measurements](conformance/README.md)
""" + end + after)
