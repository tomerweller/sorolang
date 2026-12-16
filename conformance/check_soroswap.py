"""Verify all three independent Soroswap comparisons and their frozen ceilings."""
from hashlib import sha256
import json
import os
import re
import subprocess

from upstream import PINS, ROOT


PROFILES = ("reference", "first", "second")
PAIR = "soroswap_pair"
HASH = r"[0-9a-f]{64}"
CREATE = 'PAIRED soroswap_factory "create pair in reverse order" #2 create_pair'
# SDK 2adfed2e30cdc37a9d783509be3f89c84b7a1186, host 30.0.1, source-account
# deployments. Per-field minima from reference/first/second, with the original
# protocol-20 pair fixture documented in README.md. Never derive this pin at run time.
LIMITS_SHA256 = "56b8767d379db6d0eeb0187d14e0600a33178368058559db465ffb95c53f6f28"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(rows):
    result = {}
    for key, value in rows:
        require(key not in result, f"duplicate {key}")
        result[key] = value
    return result


def frozen_limits(data):
    digest = sha256(data).hexdigest()
    require(digest == LIMITS_SHA256, f"unexpected Soroswap limits SHA-256: {digest}")
    return json.loads(data, object_pairs_hook=unique)


def vector(values):
    require(isinstance(values, list) and len(values) == 16
            and all(type(n) is int and n >= 0 for n in values), f"invalid costs: {values}")
    return values


def inventory(log, pins, index, limits):
    refs = unique(re.findall(rf"^REFERENCE (\w+) sha256=({HASH})$", log, re.M))
    require(refs == {case: hashes[index] for case, hashes in pins.items()}, "wrong SDK inventory")
    roots = unique((case, digest) for case, protocol, digest in
                   re.findall(rf"^SORO_HASH (\w+) (\d+) ({HASH})$", log, re.M)
                   if protocol == ("22" if case == "soroswap_library" else "20"))
    require(roots.keys() == pins.keys(), "missing Soro build or wrong protocol")
    actual = unique((key, (a, b)) for key, a, b in
                    re.findall(rf"^IMPLEMENTATION (.+ #\d+) ({HASH}) ({HASH})$", log, re.M))
    expected = {}
    costs = {}
    for line in log.splitlines():
        if not line.startswith(("CONSTRUCTOR ", "PAIRED ", "LINKER_COST ")):
            continue
        key, a, b = re.fullmatch(r"(.+) (\[.*?\]) (\[.*?\])", line).groups()
        a, b = vector(json.loads(a)), vector(json.loads(b))
        if not key.startswith("LINKER_COST "):
            key, cpu, sdk_cpu = key.rsplit(" ", 2)
            require((int(cpu), int(sdk_cpu)) == (a[0], b[0]), f"CPU mismatch: {key}")
            target = key.split(" ", 1)[1].rsplit(" ", 1)[0]
            case = target.split()[0]
            require(target not in expected and roots[case] != refs[case], f"bad target: {key}")
            expected[target] = roots[case], refs[case]
        require(key not in costs, f"duplicate operation: {key}")
        costs[key] = a, b
    require(costs.keys() == limits.keys(), f"operation mismatch: {costs.keys() ^ limits.keys()}")
    require(actual == expected and len(actual) == 176, "deployed target mismatch")
    children = re.findall(r"^FACTORY_CHILD .+ pair=(\w+) prior=(\d+) instance=(\d+) code=(\d+)$",
                          log, re.M)
    require(children == [(roots[PAIR], "4095", "518400", "518400")], "pair fixture or TTL drift")
    require("Measured 176 calls, 0 regressions" in log, "incomplete meter run")
    return roots, costs


def compare(key, rows, ceiling):
    soro = rows[0][0]
    require(all(a == soro for a, _ in rows), f"Soro costs differ by inventory: {key}")
    sdk = [b for _, b in rows]
    minimum = list(map(min, zip(*sdk, strict=True)))
    for i, (actual, live, frozen) in enumerate(zip(soro, minimum, vector(ceiling), strict=True)):
        require(actual <= min(live, frozen),
                f"{key} metric {i}: {actual} exceeds live {live} or frozen {frozen}")
    return {"soro": soro, "sdk": dict(zip(PROFILES, sdk, strict=True)), "minimum": minimum}


def check(log, trades):
    revision = PINS["soroswap"][1]
    pins = {}
    for line in (ROOT / "conformance/soroswap-markers.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        case, rev, _, _, *hashes = line.split("\t")
        require(rev == revision and case not in pins and len(hashes) == 3, f"bad pin: {case}")
        pins[case] = hashes
    limits = frozen_limits((ROOT / "conformance/soroswap-limits.json").read_bytes())
    require(len(pins) == 5 and len(limits) == 181 and CREATE in limits, "wrong fixture count")
    parts = re.split(r"SOROSWAP_INVENTORY (\w+)\n", log)
    require(tuple(parts[1::2]) == PROFILES, "wrong inventory order")
    runs = [inventory(text, pins, i, limits) for i, text in enumerate(parts[2::2])]
    roots = runs[0][0]
    require(all(r == roots for r, _ in runs), "Soro build changed between inventories")
    operations = {key: compare(key, [rows[key] for _, rows in runs], limit)
                  for key, limit in limits.items()}
    children = re.findall(rf"TRADE_CHILD (\w+) rust=(true|false) pair=({HASH}) count=2$", trades, re.M)
    require(len(children) == 6, "missing router children")
    pair = children[0][2]
    expected = [(profile, side, h) for profile, sdk in zip(PROFILES, pins[PAIR], strict=True)
                for side, h in [("false", pair), ("true", sdk)]]
    require(children == expected and pair not in pins[PAIR], "wrong router child inventory")
    return {"upstream": revision, "roots": roots, "references": pins,
            "limits_sha256": LIMITS_SHA256,
            "factory_children": re.findall(r"^FACTORY_CHILD .+$", log, re.M),
            "trade_children": children, "operations": operations}


if __name__ == "__main__":
    target = ROOT / "target"
    report = check((target / "soroswap.log").read_text(),
                   (target / "soroswap-trades.log").read_text())
    report["revision"] = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT,
                                                 text=True).strip()
    report["head"] = os.environ.get("SORO_HEAD") or report["revision"]
    (target / "soroswap-costs.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{report['revision']} vs {report['upstream']}: 181 operations, 2896 live and frozen minima")
