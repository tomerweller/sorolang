"""Validate the stock run independently, without invoking either verifier again."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

from ultrahonk import REV, WASM, require

SORO = "476a4c901938b2811aee84fa912b27ea17493f1f73e66dca1ba085ee53d402f0"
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


def check(records, markers):
    identities = {name: [] for name in SUITES}
    differences = []
    for row in records:
        name, case, op = row["suite"], row["case"], row["operation"]
        where = f"{name}/{case}/{op} #{row['ordinal']}"
        require(name in identities and row["ordinal"] == len(identities[name]) + 1,
                f"unexpected or out-of-order observation: {where}")
        a, b = row["soro"], row["reference"]
        identities[name].append([row["ordinal"], case, op, row["input"], a["expected"], b["expected"]])
        require(row["role"] == "canonical" and row["revision"] == REV
                and (a["sha256"], b["sha256"]) == (SORO, WASM)
                and (row["protocol"], row["host"]) == (28, 30), f"wrong identity: {where}")
        success = not a["expected"].startswith("Error(")
        require(row["effects_match"] is True and row["rollback_checked"] is (not success),
                f"missing effects or rollback: {where}")
        for side in (a, b):
            require(side["success"] is success and side["actual"] == side["expected"],
                    f"unexpected result: {where}")
            costs = side["costs"]
            require(len(costs) == 16 and all(type(n) is int and n >= 0 for n in costs)
                    and min(costs[:2]) > 0, f"incomplete costs: {where}")
        require(all(x <= y for x, y in zip(a["costs"], b["costs"])), f"cost regression: {where}")
        if name == "nethermind_round_limits" and op == "verify_proof" and case in STOCK:
            require(row["disposition"] == "APPROVED_DIFFERENCE" and not success
                    and a["actual"] == "Error(Contract(4))"
                    and b["actual"] == "Error(Budget(ExceededLimit))"
                    and a["costs"][0] <= 100_000_000 < b["costs"][0], f"wrong stock result: {where}")
            differences.append(f"STOCK_DIFFERENCE ultrahonk {case} {op} {row['input']}")
        else:
            require(row["disposition"] == "EXACT" and a["actual"] == b["actual"],
                    f"unexpected difference: {where}")
    for name, rows in identities.items():
        digest = hashlib.sha256(json.dumps(rows).encode()).hexdigest()
        require((len(rows), digest) == SUITES[name], f"changed coverage: {name} ({len(rows)}, {digest})")
    require(len(differences) == 4 and differences == markers, "missing or extra stock evidence")


def negative_controls(records, markers):
    # Tamper with copies of real observations. No additional contract execution.
    index = next(i for i, row in enumerate(records) if row["disposition"] == "APPROVED_DIFFERENCE")

    def reject(rows, evidence=markers):
        try:
            check(rows, evidence)
        except SystemExit:
            return
        raise SystemExit("accepted corrupted UltraKeccak evidence")

    reject(records[:index] + records[index + 1:])
    reject(records + [records[index]])
    reject(records, markers[:-1])
    reject(records, markers + markers[:1])
    for path, value in [
        (("case",), "log=26/public=0/offset=1"), (("operation",), "vk_bytes"),
        (("input",), "0" * 64), (("reference", "sha256"), SORO), (("soro", "sha256"), WASM),
        (("soro", "success"), True), (("reference", "success"), True),
        (("soro", "actual"), "Error(Contract(3))"), (("reference", "actual"), "Error(Contract(4))"),
        (("reference", "costs", 0), 100_000_000), (("soro", "costs", 0), 100_000_001),
        (("soro", "costs", 12), 1_000_000), (("effects_match",), False),
        (("rollback_checked",), False), (("disposition",), "EXACT"),
    ]:
        rows = records.copy()
        rows[index] = obj = deepcopy(records[index])
        for field in path[:-1]:
            obj = obj[field]
        obj[path[-1]] = value
        reject(rows)


if __name__ == "__main__":
    lines = Path(sys.argv[1]).read_text().splitlines()
    records = [json.loads(line.removeprefix("ULTRAHONK ")) for line in lines if line.startswith("ULTRAHONK ")]
    markers = [line for line in lines if line.startswith("STOCK_DIFFERENCE ")]
    check(records, markers)
    negative_controls(records, markers)
    print("UltraKeccak: 97 EXACT, 4 APPROVED_DIFFERENCE, 0 MISMATCH; negative controls passed")
