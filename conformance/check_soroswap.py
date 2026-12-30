"""Verify all three independent Soroswap comparisons and their frozen ceilings."""
import argparse
from dataclasses import asdict, dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from paired import Child, decode, digest, read_runs, records, require, unique
from paired_artifacts import PROFILES, sdk_hashes
from upstream import PINS, ROOT


PAIR = "soroswap_pair"
# The router round trip and paired factory use the same Soro pair.
TRADE_PAIR = "764c3087146d01187b7730695bf05cc7fb241880d58b45bfaa666245f78a84db"
CREATE = 'PAIRED soroswap_factory "create pair in reverse order" #2 create_pair'
# SDK 30 releases and original linker probes at 2adfed2e30cdc37a9d783509be3f89c84b7a1186.
# See soroswap-sdk30.md. Never derive this pin at run time.
LIMITS_SHA256 = "95abb73521a87a5306f461286e0662591397cbfc4eab7c812d6e874da0a894bb"


@dataclass
class Trade:
    profile: str
    rust: bool
    pair: str
    count: int


def frozen_limits(data):
    digest = sha256(data).hexdigest()
    require(digest == LIMITS_SHA256, f"unexpected Soroswap limits SHA-256: {digest}")
    return json.loads(data, object_pairs_hook=unique)


def vector(values):
    require(isinstance(values, list) and len(values) == 16
            and all(type(n) is int and n >= 0 for n in values), f"invalid costs: {values}")
    return values


def operation_costs(run):
    # Build the frozen file's identifiers directly from typed records.
    costs = unique((f"LINKER_COST {m.case} {m.linker.method} {m.linker.outcome}",
                    (m.linker.costs.soro, m.linker.costs.sdk)) for m in run.inventory.modules)
    children = []
    for call in run.calls:
        kind = "CONSTRUCTOR" if call.deployment else "PAIRED"
        key = f'{kind} {call.case} "{call.scenario}" #{call.ordinal} {call.method}'
        require(key not in costs, f"duplicate operation: {key}")
        costs[key] = call.costs.soro, call.costs.sdk
        if call.child:
            children.append((key, call.child))
    return costs, children


def inventory(run, pins, index, limits):
    modules = run.inventory.modules
    refs = unique((m.case, m.sdk) for m in modules)
    require(refs == {case: hashes[index] for case, hashes in pins.items()}, "wrong SDK inventory")
    roots = unique((m.case, m.soro) for m in modules
                   if m.protocol == m.sdk_protocol == 30)
    require(roots.keys() == pins.keys(), "missing Soro build or wrong protocol")
    costs, children = operation_costs(run)
    require(costs.keys() == limits.keys(), f"operation mismatch: {costs.keys() ^ limits.keys()}")
    for prefix in ("LINKER_COST ", "CONSTRUCTOR ", "PAIRED "):
        require([k for k in costs if k.startswith(prefix)] == [k for k in limits if k.startswith(prefix)],
                f"misordered {prefix}operations")
    require(children == [(CREATE, Child(roots[PAIR], 4095, 518400, 518400))], "pair fixture or TTL drift")
    require(run.summary.calls == 176 and run.summary.constructors == 18, "incomplete meter run")
    return roots, costs, asdict(children[0][1])


def compare(key, rows, ceiling):
    soro = rows[0][0]
    require(all(a == soro for a, _ in rows), f"Soro costs differ by inventory: {key}")
    sdk = [b for _, b in rows]
    minimum = list(map(min, zip(*sdk, strict=True)))
    for i, (actual, live, frozen) in enumerate(zip(soro, minimum, vector(ceiling), strict=True)):
        require(actual <= min(live, frozen),
                f"{key} metric {i}: {actual} exceeds live {live} or frozen {frozen}")
    return {"soro": soro, "sdk": dict(zip(PROFILES, sdk, strict=True)), "minimum": minimum}


def measurements(evidence, pins, limits):
    require(len(pins) == 5 and len(limits) == 181 and CREATE in limits, "wrong fixture count")
    runs = [inventory(run, pins, i, limits) for i, run in enumerate(evidence)]
    roots = runs[0][0]
    require(all(r == roots for r, _, _ in runs), "Soro build changed between inventories")
    require(roots[PAIR] == TRADE_PAIR, "factory and router pair builds differ")
    # read_runs has already required exact agreement within each pair.
    # Check the same ordered operations across all three SDK builds, too.
    reference = evidence[0]
    for run in evidence[1:]:
        for a, b in zip(reference.inventory.modules, run.inventory.modules, strict=True):
            require(a.linker.soro == b.linker.soro, f"linker observations differ by inventory: {a.case}")
        for a, b in zip(reference.calls, run.calls, strict=True):
            require(a.soro == b.soro, f"observations differ by inventory: {a.identity}")
    operations = {key: compare(key, [rows[key] for _, rows, _ in runs], limit)
                  for key, limit in limits.items()}
    return runs, operations


def check(journal, trades):
    revision = PINS["soroswap"][1]
    pins = sdk_hashes(ROOT / "conformance", "soroswap")
    limits = frozen_limits((ROOT / "conformance/soroswap-limits.json").read_bytes())
    evidence = read_runs(journal, ("amm",), "soroswap_", profiles=PROFILES)
    runs, operations = measurements(evidence, pins, limits)
    roots = runs[0][0]
    children = [decode(Trade, row) for row in records(trades)]
    require(len(children) == 6, "missing router children")
    pair = digest(children[0].pair)
    expected = [Trade(profile, side, h, 2) for profile, sdk in zip(PROFILES, pins[PAIR], strict=True)
                for side, h in [(False, TRADE_PAIR), (True, sdk)]]
    require(children == expected and pair not in pins[PAIR], "wrong router child inventory")
    return {"upstream": revision, "roots": roots, "references": pins,
            "limits_sha256": LIMITS_SHA256,
            "factory_children": {p: child for p, (_, _, child) in zip(PROFILES, runs, strict=True)},
            "trade_children": [asdict(c) for c in children], "operations": operations}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=ROOT / "target",
                        help="journal and report directory (default: target)")
    target = parser.parse_args().directory
    report = check(target / "soroswap.jsonl", target / "soroswap-trades.jsonl")
    report["revision"] = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT,
                                                 text=True).strip()
    report["head"] = os.environ.get("SORO_HEAD") or report["revision"]
    (target / "soroswap-costs.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{report['revision']} vs {report['upstream']}: 181 operations, 2896 live and frozen minima")
