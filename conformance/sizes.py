"""Bind the published byte counts to the actual paired WASMs."""
from dataclasses import dataclass
from hashlib import sha256
import json
import re
import subprocess

from paired import decode, digest, records, require, unique
from upstream import PINS, ROOT, cargo_executable, compile_module


@dataclass
class Artifact:
    case: str
    full: list[int]
    sha256: list[str]

    def check(self, case):
        require(self.case == case and len(self.full) == len(self.sha256) == 2
                and 0 < self.full[0] <= self.full[1], f"invalid artifact: {case}")
        for value in self.sha256:
            digest(value)
        require(self.sha256[0] != self.sha256[1], f"identical implementations: {case}")


def replay_path(root, run, key):
    require(re.fullmatch(r"[A-Za-z0-9_-]+", run), "invalid replay run ID")
    return root / "target/replay" / run / key / "sizes.jsonl"


def replay_header(run, key, inventory):
    return dict(run=run, suite=key, revision=PINS[key][1],
                inventory=sha256(inventory.encode()).hexdigest())


def replay_sizes(root, run, key):
    path = replay_path(root, run, key)
    journal = records(path)
    inventory = (root / f"conformance/{key}-tests.txt").read_text()
    require(next(journal, None) == replay_header(run, key, inventory),
            f"{path}: wrong replay run, suite, revision or test inventory")
    rows = {}
    for i, record in enumerate(journal):
        require(decode(int, record.pop("sequence", None)) == i, f"{path}: wrong sequence at {i}")
        row = decode(Artifact, record)
        row.check(row.case)
        require(row.case and row.case not in rows, f"duplicate or missing case: {row.case}")
        rows[row.case] = row
    require(rows, f"{path}: no replay sizes")
    return rows


@dataclass
class Sizes:
    full: int
    core: int
    custom: int
    contractspecv0: int
    sha256: str


@dataclass
class SizeReport:
    version: int
    modules: list[Sizes]


def measure(case, sources, reference, hashes, full=None):
    paths = [*sources, reference]
    if not sources or len(set(paths)) != len(paths):
        raise SystemExit(f"{case}: missing or duplicate WASM")
    output = subprocess.check_output([cargo_executable("build", "--example", "wasm_sizes"), *paths])
    report = decode(SizeReport, json.loads(output, object_pairs_hook=unique))
    require(report.version == 1, f"{case}: invalid size report version")
    modules = report.modules
    if len(modules) != len(paths) or [digest(r.sha256) for r in modules] != hashes:
        raise SystemExit(f"{case}: WASM digest mismatch")
    require(hashes[-1] not in hashes[:-1], f"identical implementations: {case}")
    for module, path in zip(modules, paths, strict=True):
        require(module.full == path.stat().st_size == module.core + module.custom
                and module.core >= 8 and 0 <= module.contractspecv0 <= module.custom,
                f"{case}: invalid WASM sizes for {path}")
    result = {key: [sum(getattr(r, key) for r in modules[:-1]), getattr(modules[-1], key)]
              for key in ("full", "core", "custom", "contractspecv0")}
    if full is not None and result["full"] != full:
        raise SystemExit(f"{case}: WASM length mismatch")
    result["sha256"] = [hashes[:-1], hashes[-1]]
    return result


def check_limits(artifacts):
    """Report every overrun after verifying the identity of each measured pair."""
    overruns = []
    for case, row in artifacts.items():
        for key in ("full", "core"):
            s, r = row[key]
            if s > r:
                overruns.append(f"{case} {key}: Soro {s} > Rust {r} (+{s-r})")
    if overruns:
        raise ValueError("; ".join(overruns))


def matched(case, files, reference, evidence):
    # Rebuild from clean production sources, never from replay's test helpers.
    outputs = []
    for source in files:
        dest = ROOT / "target/benchmarks/matched" / case / source.with_suffix(".wasm").name
        outputs.append(compile_module(source, dest))
    return measure(case, outputs, reference, evidence.sha256, evidence.full)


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
