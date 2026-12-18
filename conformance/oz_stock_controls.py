"""Challenge the stock oracle with mutated copies of a sealed journal."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
import sys

from oz_stock import APPROVED, BUDGET, FALSE, check, digest, oz, u


def controls(path, seal):
    oz.require_regular(path)
    raw = path.read_bytes()
    oz.check(digest(raw) == seal, "wrong baseline seal")
    baseline = [json.loads(line) for line in raw.splitlines()]

    def valid(rows):
        with redirect_stdout(StringIO()):
            return not check(rows, path.parent)

    oz.check(valid(baseline), "baseline must pass before negative controls")
    count = 0

    def reject(label, rows):
        nonlocal count
        try:
            passed = valid(rows)
        except (SystemExit, ValueError, KeyError):
            passed = False
        oz.check(not passed, f"stock oracle accepted {label}")
        count += 1

    reject("missing recovery", baseline[:-1])
    reject("duplicate", baseline + baseline[-1:])
    reject("misordered", baseline[::-1])
    for n in APPROVED:
        def change(role, key, value):
            rows = list(baseline)
            rows[n] = deepcopy(rows[n])
            rows[n]["roles"][role][key] = value
            reject(f"{n}/{role}/{key}", rows)

        for i, r in enumerate(baseline[n]["roles"]):
            change(i, "registry", "0" * 64)
            change(i, "outcome", FALSE.hex() if i < 2 else BUDGET.hex())
            change(i, "success", not r["success"])
            change(i, "exceeded", [i < 2, False, True, False])
            change(i, "auth", [["00", "00"]])
            change(i, "events", ["00"])
            change(i, "diagnostics", r["diagnostics"][1:])
            change(i, "diagnostics", r["diagnostics"][:-1])
            after = deepcopy(r["after"])
            after[-1]["live_until"] += 1
            change(i, "after", after)
            change(i, "after", baseline[n-2]["roles"][i]["before"])
            for key in ("input", "pi", "proof"):
                change(i, "verify", dict(r["verify"], **{key: "0" * 64}))
            for offset in (19, -1):
                data = bytearray.fromhex(r["args"])
                data[offset] ^= 1
                change(i, "args", data.hex())
        change(2, "outcome", u(0, 1).hex())
        change(2, "outcome", u(2, 0, 4).hex())
        for k in range(16):
            costs = baseline[n]["roles"][2]["costs"].copy()
            costs[k] = baseline[n]["roles"][1]["costs"][k] + 1
            change(2, "costs", costs)
        rows = list(baseline)
        rows[n+1] = deepcopy(rows[n+1])
        rows[n+1]["roles"][2]["outcome"] = "00"
        reject(f"{n}/getter", rows)
    rows = deepcopy(baseline)
    for r in rows[18]["roles"][:2]:
        r.update(outcome=BUDGET.hex(), success=False, exceeded=[True, False, False, False])
        r["costs"][0] = 100_000_001
    reject("same signature of budget exhaustion at depth 26", rows)
    print(f"{count} negative controls rejected")


if __name__ == "__main__":
    controls(Path(sys.argv[1]), sys.argv[2])
