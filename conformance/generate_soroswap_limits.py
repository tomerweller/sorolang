"""Print candidate Soroswap ceilings from a complete strict three-profile journal."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from check_soroswap import measurements, operation_costs, vector
from paired import read_runs, require
from paired_artifacts import PROFILES, marker_hashes, sdk_hashes
from upstream import ROOT


# Five original probes, in inventory order, from the pre-SDK-30 ceilings.
LINKERS_SHA256 = "bd7062901dbcd5ab8f5127c8c5ea88271f99f9f59f45f7f5970a072e1289cc37"


def verify_builds(matched):
    directory = ROOT / "conformance"
    sdk = sdk_hashes(directory, "soroswap")
    originals = marker_hashes(directory, "soroswap")
    require(len(sdk) == 5 and sdk.keys() == originals.keys(), "wrong Soroswap builds")
    for case in sdk:
        for profile, release, marker in zip(PROFILES, sdk[case], originals[case], strict=True):
            original = "upstream" if profile == "reference" else f"upstream-{profile}"
            for name, expected, probe in [(profile, release, False), (original, marker, True)]:
                path = matched / case / f"{name}.wasm"
                data = path.read_bytes()
                require(sha256(data).hexdigest() == expected, f"wrong artifact: {path}")
                subprocess.run(["wasm-tools", "validate", "-"], input=data, check=True)
                wat = subprocess.check_output(["wasm-tools", "print", "-"], input=data)
                require((b'(export "_" (func ' in wat) == probe, f"wrong linker export: {path}")
    return sdk


def minima(profiles):
    require(tuple(profiles) == PROFILES, "wrong Soroswap profiles")
    keys = list(profiles["reference"])
    require(all(list(rows) == keys for rows in profiles.values()), "operation mismatch")
    result = {}
    for prefix in ("CONSTRUCTOR ", "PAIRED ", "LINKER_COST "):
        for key in keys:
            if key.startswith(prefix):
                sdk = [vector(rows[key][1]) for rows in profiles.values()]
                result[key] = list(map(min, zip(*sdk, strict=True)))
    return result


def render(limits):
    probes = {k: v for k, v in limits.items() if k.startswith("LINKER_COST ")}
    require(sha256(json.dumps(probes).encode()).hexdigest() == LINKERS_SHA256,
            "original linker ceilings changed")
    return "{\n" + ",\n".join(f"  {json.dumps(k)}: {json.dumps(v)}" for k, v in limits.items()) + "\n}\n"


def generate(journal, matched):
    pins = verify_builds(matched)
    runs = read_runs(journal, ("amm",), "soroswap_", profiles=PROFILES)
    limits = minima({run.inventory.profile: operation_costs(run)[0] for run in runs})
    measurements(runs, pins, limits)
    return render(limits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("journal", type=Path)
    parser.add_argument("--matched", type=Path, default=ROOT / "target/reference/matched")
    args = parser.parse_args()
    print(generate(args.journal, args.matched), end="")
