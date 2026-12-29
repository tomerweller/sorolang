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
from paired import check_costs, decode, unique
from suites import attempt, passed_tests

# Independently reviewed complete stock journals, including all physical
# ledger references, diagnostics, child frames and all recovery getters.
STOCK_ORIGINAL = "ce006b7352035f78e2c56cae523266957642a1d8a465e24a1171cfee3eace490"
STOCK_SDK30 = "760d3458dcdc65aa767c878ae6262eb13d881357b41e3da57d92783bd3e7af19"
AUDITOR = "oz_token_auditor_integration"
AUDITOR_ORIGINAL = "be5f4a9762c1b631df7e879f9bb589eee424b11d6eb177a48ce8db82a02af707"
AUDITOR_SDK30 = "f811dfddaf429e011d0620234c97b4c854bfd5b28e5bc84b4ed5574e46f70738"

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


def timing_rows(folder, suite):
    path = folder / suite / "sdk30.jsonl"
    seal = path.with_suffix(".sha256")
    oz.require_regular(path)
    oz.require_regular(seal)
    with path.open("rb") as f:
        digest = file_digest(f, "sha256").hexdigest()
        oz.check(digest == seal.read_text(), f"{suite}: SDK30 seal")
        if suite == "registry_stock_depths":
            oz.check(digest == STOCK_SDK30, "unreviewed SDK30 stock journal")
        if suite == AUDITOR:
            oz.check(digest == AUDITOR_SDK30, "unreviewed SDK30 auditor journal")
        f.seek(0)
        for line in f:
            yield json.loads(line, object_pairs_hook=unique)


def check_timing(row, observation, label, gaps):
    """Require the rebuilt Rust contract to reproduce the original Rust behavior."""
    start = len(gaps)
    ref, candidate = row["roles"][1:]
    timing = observation["role"]
    pin = oz.SHA256["oz_verifier_sdk30"]
    expected = dict(suite=row["suite"], label=row["label"], ordinal=row["ordinal"],
                    sdk="30.0.0", protocol=30, role=timing)
    oz.check(type(observation["ordinal"]) is int and type(observation["protocol"]) is int
             and observation == expected
             and timing["role"] == "sdk30" and timing["registry"] == pin
             and timing.keys() == ref.keys() and timing["diagnostics"], f"{label}: wrong SDK30 identity")
    expected_impl = pin if ref["implementation"] == ref["registry"] else ref["implementation"]
    oz.check(timing["implementation"] == expected_impl, f"{label}: wrong SDK30 implementation")
    if ref["deployment"] and expected_impl == pin:
        # The executable hash is a field of CreateContractV2's authorization.
        # Reconstruct the entire invocation with each build's authenticated hash.
        for role in (ref, timing):
            invoke = (oz_stock.u(2) + oz_stock.PREIMAGE + oz_stock.u(0)
                      + bytes.fromhex(role["registry"]) + bytes.fromhex(ref["args"])[8:] + oz_stock.u(0))
            oz.check(role["auth"] == [[oz_stock.SOURCE.hex(), invoke.hex()]],
                     f"{label}: incorrect registry deployment authorization")
    elif timing["auth"] != ref["auth"]:
        gaps.append(f"{label}: original vs SDK30 auth")
    # The Rust journal compares the full physical ledgers, including TTLs,
    # after projecting only the verified registry executable and its code.
    for field in ("ledger", "target", "method", "args", "verify", "deployment", "upgrade",
                  "success", "outcome", "result", "events", "exceeded"):
        if timing[field] != ref[field]:
            gaps.append(f"{label}: original vs SDK30 {field}")
    # inspect() authenticates both full stock journals and runs the original
    # fixture oracle before comparing any of these observations.
    if row["suite"] == "registry_stock_depths" and row["ordinal"] in oz_stock.APPROVED:
        oz.check(timing["method"] == "verify_proof" and timing["verify"]["circuit"] == 0
                 and timing["diagnostics"] == ref["diagnostics"]
                 and timing["before"] == timing["after"] and not timing["frames"]
                 and timing["auth"] == timing["events"] == []
                 and timing["success"] is ref["success"] is False
                 and timing["outcome"] == ref["outcome"] == oz_stock.BUDGET.hex()
                 and timing["exceeded"] == [True, False, False, False]
                 and timing["costs"][0] > 100_000_000 and 0 < timing["costs"][1] <= 40 << 20
                 and candidate["success"] is True and candidate["outcome"] == oz_stock.FALSE.hex(),
                 f"{label}: unreviewed SDK30 rejection")
    elif candidate["outcome"] != timing["outcome"] or candidate["success"] != timing["success"]:
        gaps.append(f"{label}: Soro vs SDK30 outcome {candidate['result']} vs {timing['result']}")
    # Frame zero is the root in inspect(); child ordinals start at zero in the journal.
    mismatches = {0} if len(gaps) != start else set()
    for j, (a, b) in enumerate(zip(ref["frames"], timing["frames"], strict=True)):
        if {**a, "costs": b["costs"]} != b:
            gaps.append(f"{label}: original vs SDK30 child {j}")
            mismatches.add(j + 1)
    return timing, mismatches


def timing_controls(row, observation):
    """A substituted module or changed observation must fail the reviewed decision."""
    original = row["roles"][1]
    timing = observation["role"]
    for edit in (dict(protocol=28), dict(ordinal=True), dict(sdk="28.0.0"),
                 dict(role=original), dict(role=timing | {"registry": original["registry"]}),
                 dict(role=timing | {"implementation": original["implementation"]}),
                 dict(role=timing | {"args": "00"}), dict(role=timing | {"events": ["00"]}),
                 dict(role=timing | {"diagnostics": timing["diagnostics"][:-1]}),
                 dict(role=timing | {"after": []}), dict(role=timing | {"success": True}),
                 dict(role=timing | {"exceeded": [True, True, False, False]}),
                 dict(role=timing | {"costs": [100_000_000, *timing["costs"][1:]]}),
                 dict(role=timing | {"outcome": row["roles"][2]["outcome"]})):
        gaps = []
        try:
            check_timing(row, observation | edit, "SDK30 control", gaps)
        except SystemExit:
            continue
        # Substituting the candidate result still disagrees with original Rust.
        oz.check(any("original vs SDK30" in gap for gap in gaps), f"accepted SDK30 edit: {edit.keys()}")


def inspect(folder, suite, report):
    roots, children = INVENTORY[suite]
    seal = read_seal(folder / suite / "seal.json", suite)
    path = folder / suite / "calls.jsonl"
    oz.require_regular(path)
    with path.open("rb") as f:
        oz.check(file_digest(f, "sha256").hexdigest() == seal, f"{suite}: journal seal")
    if suite == "registry_stock_depths":
        oz.check(seal == STOCK_ORIGINAL, "unreviewed original stock journal")
        oz_stock_controls.controls(path, seal)
    if suite.startswith("oz_") and suite.endswith("_integration"):
        rows = [json.loads(line) for line in path.read_bytes().splitlines()]
        if suite == "oz_two_key_integration":
            oz_graph.check(rows, expanded=False)
        else:
            oz.check(suite == AUDITOR and seal == AUDITOR_ORIGINAL, "unreviewed auditor journal")
            oz_graph_controls.controls(rows)
    counts = Counter()
    blobs = set()
    history = []
    gaps = []
    with path.open("rb") as f:
        for n, (line, observation) in enumerate(zip(f, timing_rows(folder, suite), strict=True)):
            row = json.loads(line, object_pairs_hook=unique)
            label = f"{suite} #{n}"
            timing, mismatches = check_timing(row, observation, label, gaps)
            dual = suite == "registry_stock_depths" and n in oz_stock.APPROVED
            if dual:
                timing_controls(row, observation)
            transfer = suite == AUDITOR and n == 37
            oz.check(row["suite"] == suite and row["ordinal"] == n and row["revision"] == oz.OZ
                     and row["host"] == "30.0.1" and row["reference"] == oz.CANONICAL
                     and row["protocol"] == 28 and row["limits"] == [100_000_000, 40 << 20]
                     and row["findings"]["canonical"] == [] and ("approved_child" in row) == transfer
                     and row["disposition"] == ("APPROVED_DIFFERENCE" if dual else "EXACT"),
                     f"{label}: identity, finding or disposition")
            history.extend(row["findings"]["historical"])
            if not dual:
                oz.check(row["expected_by_role"] == [row["expected"]] * 3, label)
            roles = [*row["roles"], timing]
            pins = {**oz_stock.PINS, "sdk30": oz.SHA256["oz_verifier_sdk30"]}
            for i, (role, (name, pin)) in enumerate(zip(roles, pins.items(), strict=True)):
                oz.check(role["role"] == name and role["registry"] == pin
                         and role["ledger"]["protocol"] == 30 and role["diagnostics"], label)
                for j, frame in enumerate([role, *role["frames"]]):
                    check_costs(decode(list[int], frame["costs"]), f"{label} {name} frame {j}", child=j > 0)
                budget = dual and i != 2
                oz.check(role["exceeded"] == [budget, False, False, False]
                         and budget == (role["costs"][0] > 100_000_000), f"{label}: budget")
                if i != 0 or dual:
                    oz.check(role["outcome"] == row["expected_by_role"][1 if i == 3 else i]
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
            groups = zip(*[[r, *r["frames"]] for r in roles], strict=True)
            for j, (historical, ref, candidate, sdk30) in enumerate(groups):
                vectors = [x["costs"] for x in (historical, ref, candidate)]
                costs = sdk30["costs"]
                higher = [k for k, (x, y) in enumerate(zip(candidate["costs"], costs, strict=True)) if x > y]
                child = transfer and j == 3
                if child:
                    oz.check(not mismatches and row["label"] == "claw-valid"
                             and sdk30["method"] == "transfer" and higher == [1]
                             and timing["costs"][1] == 5_450_322 and roles[2]["costs"][1] == 3_410_434
                             and costs == oz_graph.OZ_TRANSFER
                             and vectors == [oz_graph.OZ_TRANSFER, oz_graph.OZ_TRANSFER,
                                             oz_graph.SORO_TRANSFER], f"{label}: transfer")
                elif higher:
                    excess = {k: (candidate["costs"][k], costs[k]) for k in higher}
                    frame = f"child {j-1}" if j else "root"
                    gaps.append(f"{label} {frame} {ref['method']}: Soro exceeds SDK30 "
                                f"dimensions {excess} (Soro, SDK30)")
                if not child:
                    oz.check(all(x <= y for x, y in zip(candidate["costs"], ref["costs"])),
                             f"{label} frame {j}: cost regression")
                disposition = "APPROVED_DIFFERENCE" if child or (dual and j == 0) else "EXACT"
                timing_disposition = disposition
                if (higher and not child) or j in mismatches:
                    timing_disposition = "MISMATCH"
                counts["sdk30_" + timing_disposition] += 1
                counts[disposition] += 1
                counts["children" if j else "roots"] += 1
                print(json.dumps(dict(suite=suite, ordinal=n, label=row["label"],
                                      child=j-1 if j else None, method=ref["method"],
                                      disposition=disposition, canonical=vectors[1], soro=vectors[2],
                                      sdk30=costs, sdk30_disposition=timing_disposition,
                                      soro_higher_dimensions=higher)),
                      file=report)
    oz.check((counts["roots"], counts["children"]) == (roots, children), f"{suite}: incomplete")
    print(suite, roots, children, counts["EXACT"], "EXACT,", counts["APPROVED_DIFFERENCE"],
          "APPROVED_DIFFERENCE", seal, flush=True)
    return counts, history, gaps


def run_suite(folder, suite):
    module = "boundaries::" if suite in ("registry_capacity", "registry_ttl", "registry_renounce") else ""
    name = f"children::oz_upgrade::{module}{suite}"
    log = folder / f"{suite}.log"
    with log.open("xb") as output:
        result = subprocess.run(
            ["cargo", "test", "--locked", "-j2", "-p", "soro-conformance", "--lib", name,
             "--", "--exact", "--ignored", "--show-output", "--test-threads=1"],
            env=dict(os.environ, OZ_RUN=folder.name, RUST_TEST_THREADS="1"),
            stdout=subprocess.PIPE, stderr=output)
        output.write(result.stdout)
    result.check_returncode()
    oz.check(passed_tests(result.stdout.decode(), filtered=True) == [name],
             f"expected exactly {name} in {log}")


def validate(folder, report, *, execute=False):
    counts = Counter()
    history = {}
    gaps = []
    failures = []
    for suite in INVENTORY:
        with attempt(failures, f"{suite}: see {folder / (suite + '.log')}"):
            if execute:
                run_suite(folder, suite)
            summary, history[suite], findings = inspect(folder, suite, report)
            counts.update(summary)
            gaps.extend(findings)
    if failures:
        if gaps:
            failures.append(ValueError("SDK30 mismatches:\n" + "\n".join(gaps)))
        raise ExceptionGroup("incomplete registry run", failures)
    original = {k: v for k, v in counts.items() if not k.startswith("sdk30_")}
    oz.check(original == {"roots": 1021, "children": 107, "EXACT": 1123, "APPROVED_DIFFERENCE": 5},
             f"unexpected registry totals: {counts}")
    print("Canonical:", original)
    print("SDK30:", {k[6:]: v for k, v in counts.items() if k.startswith("sdk30_")})
    if not gaps:
        oz.check(counts["sdk30_EXACT"] == 1123 and counts["sdk30_APPROVED_DIFFERENCE"] == 5,
                 "unexpected SDK30 totals")
    return history, gaps


def main():
    oz.check(sys.argv[1:] in ([], ["--historical"]), "usage: oz_gate.py [--historical]")
    oz.check_retained()
    base = Path("target/oz-runs")
    base.mkdir(parents=True, exist_ok=True)
    # The Rust writer accepts alphanumeric and hyphenated run IDs only.
    folder = base / os.urandom(12).hex()
    folder.mkdir()
    print("Registry run:", folder, flush=True)
    with (folder / "costs.jsonl").open("x") as report:
        history, gaps = validate(folder, report, execute=True)
    (folder / "historical.json").write_text(json.dumps(history, indent=2) + "\n")
    print("Historical findings:", sum(map(len, history.values())))
    (folder / "sdk30-findings.json").write_text(json.dumps(gaps, indent=2) + "\n")
    oz.check(not gaps, "SDK30 mismatches:\n" + "\n".join(gaps))
    if "--historical" in sys.argv:
        oz.check(not any(history.values()), "historical comparison failed")


if __name__ == "__main__":
    main()
