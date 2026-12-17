"""Bind the published byte counts to the actual paired WASMs."""
import json
import re
import subprocess

from upstream import ROOT, STELLAR_PREFIX


def build_tools():
    subprocess.run(["cargo", "build", "--locked", "--bin", "soro",
                    "--example", "wasm_sizes"], cwd=ROOT, check=True)


def compile_module(source, output, protocol="30"):
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([ROOT / "target/debug/soro", "build", source, "--protocol", protocol,
                    "--out", output], check=True, stdout=subprocess.DEVNULL)
    return output


def replay_sizes(log):
    rows = {}
    for line in log.splitlines():
        if not line.startswith("SIZE"):
            continue
        match = re.fullmatch(r"SIZE (\S+) (\d+) (\d+)((?: [0-9a-f]{64}){2,})", line)
        if not match or match[1] in rows:
            raise SystemExit(f"Malformed or duplicate size: {line}")
        rows[match[1]] = ([int(match[2]), int(match[3])], match[4].split())
    return rows


def measure(case, sources, reference, hashes, full=None):
    paths = [*sources, reference]
    if not sources or len(set(paths)) != len(paths):
        raise SystemExit(f"{case}: missing or duplicate WASM")
    records = json.loads(subprocess.check_output(
        [ROOT / "target/debug/examples/wasm_sizes", *paths]))
    if len(records) != len(paths) or [r["sha256"] for r in records] != hashes:
        raise SystemExit(f"{case}: WASM digest mismatch")
    result = {key: [sum(r[key] for r in records[:-1]), records[-1][key]]
              for key in ("full", "core", "custom", "contractspecv0")}
    if full is not None and result["full"] != full:
        raise SystemExit(f"{case}: WASM length mismatch")
    overruns = [f"{key}: Soro {s} > Rust {r} (+{s-r})"
                for key in ("full", "core") for s, r in [result[key]] if s > r]
    if overruns:
        raise SystemExit(f"{case}: " + "; ".join(overruns))
    result["sha256"] = [hashes[:-1], hashes[-1]]
    return result


def protocol_for(name):
    return "28" if name.startswith(("openzeppelin/", STELLAR_PREFIX + "groth16/",
                                    STELLAR_PREFIX + "privacy_pools/")) else "30"


def matched(case, files, reference, evidence):
    # Rebuild from clean production sources, never from replay's test helpers.
    outputs = []
    for source in files:
        protocol = protocol_for(source.relative_to("examples").as_posix())
        dest = ROOT / "target/benchmarks/matched" / case / source.with_suffix(".wasm").name
        outputs.append(compile_module(source, dest, protocol))
    full, hashes = evidence
    return measure(case, outputs, reference, hashes, full)


TABLE = [
    "Byte pairs are **Soro / Rust**. Core counts the eight-byte header and original encoded standard sections. "
    "It excludes every custom section including framing and is not a deployment artifact. "
    "Deployable = core + custom. Spec is the `contractspecv0` subset of custom. "
    "Changes are relative to Rust; positive means larger in Soro.",
    "",
    "| Artifact | Deployable | Change | Core | Change | Custom | Spec |",
    "|---|---:|---:|---:|---:|---:|---:|",
]


def table_row(case, row):
    cells = [f"`{case}`"]
    for key in ("full", "core", "custom", "contractspecv0"):
        s, r = row[key]
        cells.append(f"{s:,} / {r:,}")
        if key in ("full", "core"):
            cells.append(f"{100*(s/r-1):+.1f}%")
    return "| " + " | ".join(cells) + " |"
