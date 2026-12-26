"""Measure the complete pinned registry inventory serially, in a new directory."""
from collections import Counter
from dataclasses import dataclass
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import oz_graph
import oz_graph_controls
import oz_stock
import oz_stock_controls
import oz_upgrade as oz
from paired import decode, unique

INVENTORY = {
    "registry_stock_depths": (40, 8),
    "registry_vectors": (36, 9),
    "registry_control_vectors": (36, 9),
    "registry_controls": (369, 1),
    "registry_lifecycle": (17, 1),
    "registry_infinity_short_inputs": (9, 1),
    "oz_circuits_direct": (31, 1),
    "oz_two_key_integration": (17, 14),
    "oz_token_auditor_integration": (43, 39),
    "registry_coverage": (116, 14),
    "registry_capacity": (266, 1),
    "registry_ttl": (33, 7),
    "registry_renounce": (8, 2),
}


@dataclass
class Seal:
    version: int
    suite: str
    roots: int
    children: int
    sha256: str
    modules: list[list[str]]
    abi_matches: list[str]


def read_seal(path, suite):
    oz.require_regular(path)
    seal = decode(Seal, json.loads(path.read_bytes(), object_pairs_hook=unique))
    oz.check((seal.version, seal.suite, seal.roots, seal.children) == (1, suite, *INVENTORY[suite]),
             f"{suite}: incorrect inventory")
    oz.check(seal.modules == [list(item) for item in oz_stock.PINS.items()]
             and seal.abi_matches == ["0.1.0", "0.1.1"], f"{suite}: module pins or ABI")
    return seal.sha256


def inspect(folder, suite, report):
    roots, children = INVENTORY[suite]
    seal = read_seal(folder / suite / "seal.json", suite)
    path = folder / suite / "calls.jsonl"
    oz.require_regular(path)
    with path.open("rb") as f:
        oz.check(file_digest(f, "sha256").hexdigest() == seal, f"{suite}: journal seal")
    if suite == "registry_stock_depths":
        oz_stock_controls.controls(path, seal)
    if suite.startswith("oz_") and suite.endswith("_integration"):
        rows = [json.loads(line) for line in path.read_bytes().splitlines()]
        if suite == "oz_two_key_integration":
            oz_graph.check(rows, expanded=False)
        else:
            oz_graph_controls.controls(rows)
    counts = Counter()
    blobs = set()
    history = []
    with path.open("rb") as f:
        for n, line in enumerate(f):
            row = json.loads(line)
            label = f"{suite} #{n}"
            dual = suite == "registry_stock_depths" and n in oz_stock.APPROVED
            transfer = suite == "oz_token_auditor_integration" and n == 37
            oz.check(row["suite"] == suite and row["ordinal"] == n and row["revision"] == oz.OZ
                     and row["host"] == "30.0.1" and row["reference"] == oz.CANONICAL
                     and row["protocol"] == 28 and row["limits"] == [100_000_000, 40 << 20]
                     and row["findings"]["canonical"] == [] and ("approved_child" in row) == transfer
                     and row["disposition"] == ("APPROVED_DIFFERENCE" if dual else "EXACT"),
                     f"{label}: identity, finding or disposition")
            history.extend(row["findings"]["historical"])
            if not dual:
                oz.check(row["expected_by_role"] == [row["expected"]] * 3, label)
            for i, (role, (name, pin)) in enumerate(zip(row["roles"], oz_stock.PINS.items(), strict=True)):
                oz.check(role["role"] == name and role["registry"] == pin
                         and role["ledger"]["protocol"] == 30 and role["diagnostics"], label)
                budget = dual and i < 2
                oz.check(role["exceeded"] == [budget, False, False, False]
                         and budget == (role["costs"][0] > 100_000_000), f"{label}: budget")
                if i != 0 or dual:
                    oz.check(role["outcome"] == row["expected_by_role"][i]
                             and role["success"] is (not role["outcome"].startswith("00000002")), label)
                for phase in ("before", "after"):
                    for entry in role[phase]:
                        key = entry["entry"]
                        if key is not None and key not in blobs:
                            oz.check(re.fullmatch("[0-9a-f]{64}", key), label)
                            blob = path.parent / key
                            oz.require_regular(blob)
                            oz.check(sha256(blob.read_bytes()).hexdigest() == key, f"{label}: blob")
                            blobs.add(key)
            groups = zip(*[[r, *r["frames"]] for r in row["roles"]], strict=True)
            for j, (historical, ref, candidate) in enumerate(groups):
                vectors = [x["costs"] for x in (historical, ref, candidate)]
                oz.check(all(len(v) == 16 and v[0] > 0 and all(type(x) is int for x in v)
                             for v in vectors), f"{label}: malformed costs")
                child = transfer and j == 3
                if child:
                    oz.check(vectors == [oz_graph.OZ_TRANSFER, oz_graph.OZ_TRANSFER,
                                         oz_graph.SORO_TRANSFER], f"{label}: transfer")
                else:
                    oz.check(all(x <= y for x, y in zip(candidate["costs"], ref["costs"])),
                             f"{label} frame {j}: cost regression")
                disposition = "APPROVED_DIFFERENCE" if child or (dual and j == 0) else "EXACT"
                counts[disposition] += 1
                counts["children" if j else "roots"] += 1
                print(json.dumps(dict(suite=suite, ordinal=n, label=row["label"],
                                      child=j-1 if j else None, method=ref["method"],
                                      disposition=disposition, canonical=vectors[1], soro=vectors[2])),
                      file=report)
    oz.check((counts["roots"], counts["children"]) == (roots, children), f"{suite}: incomplete")
    print(suite, roots, children, counts["EXACT"], "EXACT,", counts["APPROVED_DIFFERENCE"],
          "APPROVED_DIFFERENCE", seal, flush=True)
    return counts, history


def main():
    oz.check(sys.argv[1:] in ([], ["--historical"]), "usage: oz_gate.py [--historical]")
    oz.check_retained()
    base = Path("target/oz-runs")
    base.mkdir(parents=True, exist_ok=True)
    # The Rust writer accepts alphanumeric and hyphenated run IDs only.
    folder = base / os.urandom(12).hex()
    folder.mkdir()
    print("Registry run:", folder, flush=True)
    counts = Counter()
    history = {}
    with (folder / "costs.jsonl").open("x") as report:
        for suite in INVENTORY:
            module = "boundaries::" if suite in ("registry_capacity", "registry_ttl", "registry_renounce") else ""
            name = f"children::oz_upgrade::{module}{suite}"
            log = folder / f"{suite}.log"
            with log.open("xb") as output:
                result = subprocess.run(
                    ["cargo", "test", "--locked", "-j2", "-p", "soro-conformance", "--lib", name,
                     "--", "--exact", "--ignored", "--nocapture", "--test-threads=1"],
                    env=dict(os.environ, OZ_RUN=folder.name, RUST_TEST_THREADS="1"),
                    stdout=output, stderr=subprocess.STDOUT)
            data = log.read_text()
            oz.check(not result.returncode and "test result: ok. 1 passed; 0 failed;" in data,
                     f"{suite} failed: see {log}")
            summary, history[suite] = inspect(folder, suite, report)
            counts.update(summary)
    oz.check(counts == {"roots": 1021, "children": 107, "EXACT": 1123, "APPROVED_DIFFERENCE": 5},
             f"unexpected registry totals: {counts}")
    print("Canonical:", dict(counts))
    (folder / "historical.json").write_text(json.dumps(history, indent=2) + "\n")
    print("Historical findings:", sum(map(len, history.values())))
    if "--historical" in sys.argv:
        oz.check(not any(history.values()), "historical comparison failed")


if __name__ == "__main__":
    main()
