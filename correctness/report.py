"""Publish only complete, passing host and mutation runs to the CI summary."""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from correctness import mutate
from benchmark import BLEND, OPERATIONS
import integration
from suites import attempt, evidence_path, missing_builds, run_tests
from upstream import ROOT


LOCAL = [
    "critical", "translation::checked_u32_arithmetic",
    "amm::stopped_trade_preserves_the_normalized_prefix",
    "amm::trade_comparison_preserves_dependency_expiry_and_unrelated_bytes",
    "amm::trade_module_inventory_matches_the_executed_calls",
    "blend::callable_types_require_transitive_definitions",
    "integration::stopped_host_preserves_observations_and_runs_other_builds",
]
BY_BUILD = {
    "stellar": [*OPERATIONS, "trace_examples", "signed_swaps", "token_model", "stateful"],
    "blend": list(BLEND),
    "soroswap": ["amm::soroswap_interfaces", "amm::soroswap_round_trip"],
    "aquarius": ["amm::aquarius_interfaces", "amm::aquarius_permissions", "amm::aquarius_round_trip"],
    "reflector": ["reflector_interfaces"],
    "governor": ["governor_interfaces"],
    "generated": ["generated_programs", "primitives"],
}


def check():
    missing = missing_builds(BY_BUILD)
    failures = []
    if missing:
        failures.append(ValueError(f"missing reference builds: {sorted(missing)}"))
    unavailable = {test for name in missing for test in BY_BUILD[name]}
    expected = LOCAL + [test for name, tests in BY_BUILD.items() if name not in missing for test in tests]
    # A full run must also catch unexpected new tests. Only filter a failed
    # build, and never consult cached WASMs from its previous successful run.
    filters = ["--exact", *expected] if missing else []
    stellar = [] if "stellar" in missing else ["--test", "conformance"]
    with evidence_path("integration") as directory:
        path = directory / "integration.jsonl"
        env = dict(os.environ, SORO_DIFFERENTIAL="1", SORO_INTEGRATION_EVIDENCE=str(path))
        with attempt(failures, "release tests"):
            passed = run_tests(expected, "--release", "--no-fail-fast", *stellar, "--test", "correctness",
                               "--", "--include-ignored", *filters, env=env)
        if suites := integration.SUITES - missing:
            with attempt(failures, "SDK integration evidence"):
                integration.check(path, suites)
    with attempt(failures, "compiler mutations"):
        sites = [site for site in mutate.mutants if site[3] not in unavailable]
        detected = mutate.check(sites)
        if detected != [mutate.detection(old) for _, old, *_ in sites]:
            raise ValueError("mutation results do not match the curated sites")
    if failures:
        raise ExceptionGroup("incomplete correctness run", failures)
    return sorted(passed), detected


def main():
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    path = ROOT / "target/correctness.md"
    path.unlink(missing_ok=True)
    passed, detected = check()
    report = f"""## Protocol 30 correctness run

Revision `{revision}` · SDK 30.0.0 · host 30.0.1

{len(passed)} passing tests: {', '.join(passed)}

{len(detected)} behavioral mutants detected:

""" + "".join(f"- `{line}`\n" for line in detected)
    path.write_text(report)
    if summary := os.getenv("GITHUB_STEP_SUMMARY"):
        with open(summary, "a") as out:
            out.write(report)
    if output := os.getenv("GITHUB_OUTPUT"):
        with open(output, "a") as out:
            print("evidence=" + json.dumps({"revision": revision, "tests": passed,
                                           "mutants": len(detected)}), file=out)


if __name__ == "__main__":
    main()
