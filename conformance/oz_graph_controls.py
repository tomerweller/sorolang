"""Mutate fresh graph observations. Never modify the journal on disk."""
from copy import deepcopy

from oz_graph import check


def controls(rows):
    check(rows)
    count = 0

    def reject(index, path, value):
        nonlocal count
        changed = rows.copy()
        changed[index] = deepcopy(rows[index])
        obj = changed[index]
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = value
        try:
            check(changed)
        except (ValueError, KeyError, SystemExit):
            count += 1
            return
        raise SystemExit(f"accepted changed graph row {index}: {path}")

    for field, value in (("suite", "oz_two_key_integration"), ("ordinal", 36),
                         ("label", "claw-replay"), ("host", "30.0.2"),
                         ("revision", "0" * 40), ("approved_child", None),
                         ("disposition", "APPROVED_DIFFERENCE")):
        reject(37, [field], value)
    for field in ("counter", "index"):
        reject(37, ["approved_child", field], 0)
    for i, role in enumerate(rows[37]["roles"]):
        base = ["roles", i]
        child = [*base, "frames", 2]
        for k, v in enumerate(role["frames"][2]["costs"]):
            reject(37, [*child, "costs", k], v + 1)
        reject(37, [*child, "costs", 1], 0 if i == 2 else 29934)
        reject(37, [*child, "costs", 0], 141807)
        for key, value in (("target", "00" * 32), ("method", "balance"), ("failed", True),
                           ("input", "00"), ("caller", None), ("depth", 2)):
            reject(37, [*child, key], value)
        for key, value in (("registry", "00" * 32), ("implementation", "00" * 32),
                           ("success", False), ("args", "00"), ("events", []),
                           ("diagnostics", []), ("auth", []), ("outcome", "00")):
            reject(37, [*base, key], value)
        reject(37, [*base, "costs", 1], role["costs"][1] - 1)
        reject(37, [*base, "after", -1, "live_until"], 1)
        reject(37, [*base, "frames", 1, "verify", "proof"], "00" * 32)
    # Same target, same method, same child index in a different operation.
    withdrawal, = [j for j, row in enumerate(rows) if row["label"] == "token-withdraw-valid"]
    reject(withdrawal, ["roles", 2, "frames", 2, "costs", 1], 29934)
    reject(withdrawal, ["approved_child"], rows[37]["approved_child"])
    reject(37, ["roles", 2, "frames", 1, "costs", 1], 2827575)
    print(f"{count} graph negative controls rejected")
