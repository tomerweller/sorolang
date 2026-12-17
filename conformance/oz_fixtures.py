"""List OpenZeppelin package scenarios by pinned setup and ABI surface."""
import csv
from functools import cache
import json
import re
import subprocess
import sys

from replay import CASES
from upstream import PINS, REFERENCE, ROOT, cache_matches, source_path, tool_stamp


@cache
def sdk_source(tree, path):
    return subprocess.check_output(["git", "show", f"{PINS['oz'][1]}:{path}"], cwd=tree, text=True)


def origin(case, name):
    """Package paths and setups used by the upstream replay adapters."""
    if case.endswith("/account"):
        if "::smart_account::test::" in name:
            module = name.split("::")[-2]
            return f"accounts/src/smart_account/test/{module}.rs", "storage functions"
        return "accounts/src/smart_account/test/auth_entries.rs", "empty account"
    if case.endswith("/compliant-token"):
        if "::compliance::" in name:
            return "confidential/src/compliance/test.rs", "TokenHost"
        return "confidential/src/test.rs", "TokenContract"
    if case.endswith("/rwa/token"):
        return "tokens/src/rwa/test.rs", "RWA package"
    if case.endswith("/weighted-threshold-policy"):
        return "accounts/src/policies/test/weighted_threshold.rs", "weighted policy"
    if case.endswith("/webauthn-verifier"):
        return "accounts/src/verifiers/test/webauthn.rs", "WebAuthn"
    raise ValueError(f"unclassified fixture: {name}")


@cache
def test_helpers():
    signatures = subprocess.check_output([ROOT / "target/debug/soro", "--help", "testing"], text=True)
    return {row.split("(")[0] for row in signatures.splitlines()}


def cases(tree, case, source, wasm):
    specs = json.loads(subprocess.check_output([
        "stellar", "contract", "info", "interface", "--wasm", wasm, "--output", "json", "-q"
    ]))
    published = {r["function_v0"]["name"] for r in specs if "function_v0" in r}
    tests = source.read_text()
    helpers = set(re.findall(r"^    (?:expose |entry |view |pub (?:view )?fn )(\w+)", tests, re.M)) - published
    for name, profile, body in re.findall(
        r'^test "([^"]+)"(?: with (\w+))? \{\n(.*?)^\}', tests, re.M | re.S
    ):
        # Include public calls moved out of validator and weight fixtures.
        if not profile and "::package_webauthn::" not in name and not (
            case.endswith("/weighted-threshold-policy") and "::calculate_weight_" in name
        ):
            continue
        path, setup = origin(case, name)
        path = "packages/" + path
        sdk = sdk_source(tree, path)
        function = name.split("::")[-1]
        match = re.search(rf"^fn {re.escape(function)}\(\).*?^}}", sdk, re.M | re.S)
        if not match:
            raise ValueError(f"missing SDK case {path}: {function}")
        if setup == "RWA package":
            setup = "MockRWAContract"
            if "CappedRWAContract" in match[0]:
                setup = "CappedRWAContract"
            elif "CappedRWA" in match[0]:
                setup = "MockRWAContract + CappedRWA"
        elif setup == "TokenContract" and profile == "bare":
            if "BareContract" in match[0]:
                setup = "BareContract"
            elif function == "delegation_type_export_compiles":
                setup = "type construction"
            elif function == "address_to_field_matches_testdata_vectors":
                setup = "address vectors"
            else:
                raise ValueError(f"unknown bare setup: {name}")
        direct = set(re.findall(r"(?<![:\w])(\w+)\(", body))
        direct -= test_helpers() - published - helpers
        indirect = set(re.findall(r"\binvoke_at\([^,\n]+,\s*'(\w+)'", body))
        calls = direct | (indirect & (published | helpers))
        extra = calls - published
        if extra - helpers or (extra and not profile):
            raise ValueError(f"unknown helper in {name}: {extra}")
        if not profile:
            disposition = "production"
        elif extra:
            disposition = "helper"
        elif "auth_entries(" in body:
            disposition = "signed callback"
        elif "__check_auth" in calls:
            disposition = "direct auth hook"
        else:
            disposition = "different setup"
        mocks = re.findall(r"\bmock\([^,\n]+,\s*'(\w+)'", body)
        callback = "__check_auth" if disposition == "signed callback" else ""
        yield (name, path, setup, profile or "-", disposition,
               ",".join(sorted(calls & published)), ",".join(sorted(extra)),
               len(re.findall(r"\bstore\(",body)), ",".join(sorted(indirect)), callback,
               ",".join(mocks))


def main():
    tree = source_path("oz", None)
    refs = REFERENCE / "matched"
    outputs = [refs / case / "reference.wasm" for case, _, _ in CASES["oz"]]
    if not cache_matches(refs / ".stamp-oz", tool_stamp(PINS["oz"][1], CASES["oz"]), outputs):
        raise SystemExit("Expected the pinned OpenZeppelin replay artifacts and toolchain")
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["test", "SDK source", "SDK setup", "profile", "disposition",
                  "published", "helpers", "storage seeds", "invoke_at", "auth callback",
                  "ordered mocks"])
    for (case, file, _), wasm in zip(CASES["oz"], outputs):
        source = ROOT / "examples" / (file + ".test.soro")
        if source.exists() and re.search(r'^test "[^"]+" with ', source.read_text(), re.M):
            out.writerows(cases(tree, case, source, wasm))


if __name__ == "__main__":
    main()
