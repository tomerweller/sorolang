"""Validate the stock run independently, without invoking either verifier again."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

from paired import decode, records, require
from suites import attempt
from ultrahonk import REV, WASM
from upstream import SHA256

SORO = SHA256["ultrahonk_soro"]
SDK30 = SHA256["ultrahonk_sdk30"]
# All four inventories must match the same independently measured modules
# [SORO, WASM]. Their custom sections follow the data section (wasm-tools objdump).
FULL = [14_677, 22_320]
CORE = [13_463, 20_871]
# SHA-256 of each ordered suite's JSON identity rows (see check below).
# Pin inputs and expected results, not measured costs or elapsed times.
SUITES = {
    "nethermind_key_controls": (15, "45cfa9e31cad0e6c55994779890b4844f385fe40c45415abfc911e23cb94646e"),
    "nethermind_proof_controls": (31, "d6db028e30a45d53929018596d8723e0de75e64baea0f5335947ce65ddaff9c9"),
    "nethermind_round_limits": (28, "762ed6bc574261213d2d77eecd7de47decdf205c717c90e66107434a54735c61"),
    "nethermind_vectors": (27, "17da66aabee606ff2f38ce8b3efb80928e53c9eb5c250f70c21698672334f564"),
}
STOCK = [
    "log=27/public=0/offset=1", "log=28/public=0/offset=1",
    "log=28/public=0/offset=268435456", "log=28/public=128/offset=1",
]
# One-based round-limit ordinal -> reviewed SDK 30 CPU, memory and fee.
# The remaining fields are the same two reads and zero writes/rent.
SDK30_STOCK = {
    15: (100_694_382, 4_405_964, 70_487),
    19: (102_481_725, 4_474_033, 71_738),
    23: (102_503_697, 4_474_642, 71_753),
    27: (100_489_297, 5_010_997, 70_343),
}


def check_original(name, journal):
    require(len(journal) == SUITES[name][0] + 2, f"wrong record count: {name}")
    inventory, *calls, summary = journal
    full, core = (decode(list[int], inventory.get(k)) for k in ("full", "core"))
    require(inventory == dict(kind="inventory", suite=name, full=FULL, core=CORE, sha256=[SORO, WASM],
                              host_version="30.0.1", cpu_limit=100_000_000, memory_limit=40 * 1024**2)
            and type(inventory["cpu_limit"]) is type(inventory["memory_limit"]) is int
            and len(full) == len(core) == 2 and 0 < full[0] <= full[1] and 0 < core[0] <= core[1]
            and all(c <= f for c, f in zip(core, full)), f"wrong module inventory: {name}")
    identities = []
    differences = []
    for ordinal, row in enumerate(calls, 1):
        require(row.keys() == {"kind", "suite", "case", "operation", "ordinal", "input", "disposition",
                               "revision", "role", "protocol", "host", "effects_match", "rollback_checked",
                               "soro", "reference"} and row["kind"] == "call" and row["suite"] == name,
                f"invalid call: {name} #{ordinal}")
        case, op = row["case"], row["operation"]
        where = f"{name}/{case}/{op} #{row['ordinal']}"
        require(decode(int, row["ordinal"]) == ordinal,
                f"unexpected or out-of-order observation: {where}")
        a, b = row["soro"], row["reference"]
        for side in (a, b):
            require(type(side) is dict and side.keys() == {"sha256", "expected", "actual", "success", "costs"}
                    and type(side["expected"]) is str, f"incomplete result: {where}")
        identities.append([ordinal, case, op, row["input"], a["expected"], b["expected"]])
        require(row["role"] == "canonical" and row["revision"] == REV
                and (a["sha256"], b["sha256"]) == (SORO, WASM)
                and (decode(int, row["protocol"]), decode(int, row["host"])) == (28, 30),
                f"wrong identity: {where}")
        success = not a["expected"].startswith("Error(")
        require(row["effects_match"] is True and row["rollback_checked"] is (not success),
                f"missing effects or rollback: {where}")
        for side in (a, b):
            require(side["success"] is success and side["actual"] == side["expected"],
                    f"unexpected result: {where}")
            costs = decode(list[int], side["costs"])
            require(len(costs) == 16 and costs[0] > 0 and 0 < costs[1] <= inventory["memory_limit"]
                    and (costs[0] > inventory["cpu_limit"]) == (side["actual"] == "Error(Budget(ExceededLimit))"),
                    f"invalid costs: {where}")
        require(all(x <= y for x, y in zip(a["costs"], b["costs"])), f"cost regression: {where}")
        if name == "nethermind_round_limits" and op == "verify_proof" and case in STOCK:
            require(row["disposition"] == "APPROVED_DIFFERENCE" and not success
                    and a["actual"] == "Error(Contract(4))"
                    and b["actual"] == "Error(Budget(ExceededLimit))"
                    and a["costs"][0] <= 100_000_000 < b["costs"][0], f"wrong stock result: {where}")
            differences.append([case, row["input"]])
        else:
            require(row["disposition"] == "EXACT" and a["actual"] == b["actual"],
                    f"unexpected difference: {where}")
    digest = hashlib.sha256(json.dumps(identities).encode()).hexdigest()
    require((len(calls), digest) == SUITES[name], f"changed coverage: {name} ({len(calls)}, {digest})")
    if name == "nethermind_vectors":
        require(any(r["case"] == "recursive" and r["operation"] == "verify_proof"
                    and r["soro"]["actual"] == "Error(Contract(4))" for r in calls), "missing recursive rejection")
    expected = STOCK if name == "nethermind_round_limits" else []
    require([label for label, _ in differences] == expected
            and summary == dict(kind="summary", suite=name, calls=len(calls), approved=differences)
            and type(summary["calls"]) is int, f"missing or extra stock evidence: {name}")


def check(name, journal):
    # Check the original inventory, identity digests and exact decisions first.
    original = [{k: v for k, v in row.items() if k != "sdk30"} for row in journal[:-1]]
    check_original(name, [*original, *journal[-1:]])
    metadata = journal[0].get("sdk30")
    require(type(metadata) is dict and all(type(metadata.get(k)) is int for k in ("core", "full", "protocol"))
            and metadata == dict(core=20_828, full=22_276, protocol=30, sdk="30.0.0", sha256=SDK30,
                                 abi_error=metadata.get("abi_error")), f"{name}: SDK30 inventory")
    gaps = []
    if metadata["abi_error"] is not None:
        gaps.append(f"{name}: SDK30 ABI: {metadata['abi_error']}")
    for row in journal[1:-1]:
        where = f"{name} #{row['ordinal']}/{row['case']}"
        timing = row.get("sdk30")
        require(type(timing) is dict and timing.keys() == {
            "sha256", "actual", "success", "costs", "matches_original", "disposition", "exceeded"}
            and timing["sha256"] == SDK30, f"{where}: SDK30 identity")
        ref, soro = row["reference"], row["soro"]
        require(timing["matches_original"] is True and timing["success"] is ref["success"]
                and timing["actual"] == ref["actual"], f"{where}: original vs SDK30")
        costs = decode(list[int], timing["costs"])
        require(len(costs) == 16 and costs[0] > 0 and 0 < costs[1] <= 40 * 1024**2
                and (costs[0] > 100_000_000) == (timing["actual"] == "Error(Budget(ExceededLimit))"),
                f"{where}: SDK30 costs")
        approved = name == "nethermind_round_limits" and row["ordinal"] in SDK30_STOCK
        require(decode(list[bool], timing["exceeded"]) == [approved, False, False, False],
                f"{where}: SDK30 limit flags")
        if approved:
            cpu, memory, fee = SDK30_STOCK[row["ordinal"]]
            require(row["disposition"] == "APPROVED_DIFFERENCE"
                    and row["operation"] == "verify_proof" and row["case"] in STOCK
                    and timing["actual"] == "Error(Budget(ExceededLimit))"
                    and soro["actual"] == "Error(Contract(4))"
                    and costs == [cpu, memory, 0, 2, *([0] * 8), fee, 0, 0, 0],
                    f"{where}: unreviewed SDK30 rejection")
        elif soro["actual"] != timing["actual"]:
            gaps.append(f"{where}: Soro {soro['actual']} vs SDK30 {timing['actual']}")
        higher = [i for i, (a, b) in enumerate(zip(soro["costs"], costs)) if a > b]
        if higher:
            gaps.append(f"{where}: Soro exceeds SDK30 dimensions {higher}")
        expected = "APPROVED_DIFFERENCE" if approved else "EXACT"
        if higher or (not approved and soro["actual"] != timing["actual"]):
            expected = "MISMATCH"
        require(timing["disposition"] == expected,
                f"{where}: wrong SDK30 disposition")
    return gaps


def negative_controls(name, journal):
    # Tamper with copies of real observations. No additional contract execution.
    def reject(rows):
        try:
            check(name, rows)
        except ValueError:
            return
        raise SystemExit("accepted corrupted UltraKeccak evidence")

    reject(journal[1:])
    reject(journal[:-1])
    reject([journal[0], journal[2], journal[1], *journal[3:]])
    reject([dict(journal[0], full=[2, 1]), *journal[1:]])
    reject([dict(journal[0], core=[2, 1]), *journal[1:]])
    reject([dict(journal[0], full=[1, 1], core=[1, 1]), *journal[1:]])
    for metric in ("full", "core"):
        for side in (0, 1):
            sizes = journal[0][metric].copy()
            sizes[side] += 1  # Still ordered, but inconsistent with this module's digest.
            reject([{**journal[0], metric: sizes}, *journal[1:]])
    if name != "nethermind_round_limits":
        return
    index = next(i for i, row in enumerate(journal) if row.get("disposition") == "APPROVED_DIFFERENCE")
    reject(journal[:index] + journal[index + 1:])
    reject(journal + [journal[index]])
    approved = journal[-1]["approved"]
    for wrong in (approved[:-1], approved + approved[:1], approved[::-1]):
        reject([*journal[:-1], dict(journal[-1], approved=wrong)])
    for path, value in [
        (("kind",), "summary"), (("suite",), "nethermind_vectors"), (("ordinal",), True),
        (("case",), "log=26/public=0/offset=1"), (("operation",), "vk_bytes"),
        (("input",), "0" * 64), (("reference", "sha256"), SORO), (("soro", "sha256"), WASM),
        (("soro", "success"), True), (("reference", "success"), True),
        (("soro", "actual"), "Error(Contract(3))"), (("reference", "actual"), "Error(Contract(4))"),
        (("reference", "costs", 0), 100_000_000), (("soro", "costs", 0), 100_000_001),
        (("sdk30", "sha256"), WASM), (("sdk30", "matches_original"), False),
        (("sdk30", "disposition"), "EXACT"), (("sdk30", "success"), True),
        (("sdk30", "exceeded", 0), False), (("sdk30", "exceeded", 1), True),
        (("sdk30", "exceeded", 2), 0),
        (("sdk30", "actual"), "Error(Contract(4))"), (("sdk30", "costs", 0), 100_000_000),
        (("soro", "costs", 12), 1_000_000), (("soro", "costs", 3), False), (("effects_match",), False),
        (("rollback_checked",), False), (("disposition",), "EXACT"),
        *[(("soro", "costs", i), limit + 1) for i, limit in enumerate(journal[index]["reference"]["costs"])],
    ]:
        rows = journal.copy()
        rows[index] = obj = deepcopy(journal[index])
        for field in path[:-1]:
            obj = obj[field]
        obj[path[-1]] = value
        reject(rows)
    for i in SDK30_STOCK:
        for k, value in enumerate(journal[i]["sdk30"]["costs"]):
            rows = journal.copy()
            rows[i] = deepcopy(rows[i])
            rows[i]["sdk30"]["costs"][k] = value + 1
            reject(rows)


def validate(directory):
    gaps = []
    failures = []
    for name in SUITES:
        with attempt(failures, name):
            journal = list(records(directory / f"{name}.jsonl"))
            gaps.extend(check(name, journal))
            negative_controls(name, journal)
    with attempt(failures, "journal inventory"):
        extra = sorted({p.stem for p in directory.glob("*.jsonl")} - SUITES.keys())
        require(not extra, f"unexpected UltraKeccak journals: {extra}")
    if gaps:
        failures.append(ValueError("SDK30 mismatches:\n" + "\n".join(gaps)))
    if failures:
        raise ExceptionGroup("UltraKeccak evidence failed", failures)
    print("Original UltraKeccak: 97 EXACT, 4 APPROVED_DIFFERENCE; negative controls passed")
    print("SDK30 UltraKeccak: 97 EXACT, 4 APPROVED_DIFFERENCE; negative controls passed")


if __name__ == "__main__":
    validate(Path(sys.argv[1]))
