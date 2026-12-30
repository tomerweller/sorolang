"""Combine successful Certora matrix jobs for the required check and docs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from urllib.request import Request, urlopen

from verify_ci import EXPECTED_COVERAGE, MUTANT_REPORT, VerificationFailures, expected_mutant_rules, unique

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "conformance"))
from suites import attempt, run_tests


CONTROLS = {
    "host": [
        "test_changed_lock",
        "test_failed_proof_does_not_check_lock",
        "test_hung_prover_cannot_reach_lock_check",
        "test_missing_certora",
        "test_wrong_prover_build",
    ],
    "certora": [
        "arithmetic::overflow_is_not_a_path_filter",
        "arithmetic::prove_integer_controls",
        "audit_domain_counterexamples",
        "certora_prover_discharges_generated_rules",
        "certora_proves_soroban_tag_primitives",
        "deployment_rules_and_raw_sunbeam_harnesses",
        "exchange_negative_controls",
        "guards_and_upgrade_authority_are_checked_independently",
        "impossible_constructors_cannot_use_preexisting_storage_witnesses",
        "invariant_bounds_apply_even_while_a_field_is_hidden",
        "literal_indices_detect_mutations_at_the_declared_tag",
        "named_boolean_binding_is_not_a_literal",
        "named_policy_errors_are_proved_and_locked",
        "named_rules_check_each_goal_and_its_reachability",
        "native_verification_rejects_mutations_and_stale_locks",
        "pre_call_storage_is_typed_after_bindings_and_in_branches",
        "prove_authored_siblings_and_refute_false_versions",
        "prove_conditional_snapshots_and_refute_reversed_selection",
        "prove_nested_if_results_and_refute_swapped_arms",
        "prove_rule_paths_and_reject_unreachable_or_incorrect_branches",
        "settlement::compiled_token_leg",
        "settlement::linked_swap",
        "stored_muxed_addresses_accept_both_wire_tags",
        "stored_permission_cannot_be_supplied_by_the_new_seller",
        "stored_permission_requires_a_present_address",
        "stored_record_permissions_survive_local_record_allocation",
        "structured_report_deduplicates_proof_counts_and_gates_rollback_credit",
        "swap_transfer_journal",
        "symbolic_objects_use_sunbeam_allocations",
        "symlink_uses_the_compilers_adjacent_baseline",
        "typed_points_check_branches_frames_and_argument_definedness",
        "word_comparison_limits_preserve_independent_proofs_and_authored_goals",
    ],
}


def controls():
    failures, passed = [], []

    class Results(unittest.TextTestResult):
        def addSuccess(self, test):
            super().addSuccess(test)
            passed.append(test.id().split(".")[-1])

    with attempt(failures, "host verification failures"):
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(VerificationFailures)
        result = unittest.TextTestRunner(resultclass=Results, verbosity=2).run(suite)
        if not result.wasSuccessful() or result.testsRun != len(passed) or sorted(passed) != CONTROLS["host"]:
            raise ValueError(f"incomplete verification controls: passed {passed}")
    with attempt(failures, "Certora controls"):
        rust = run_tests(CONTROLS["certora"], "--test", "certora", "--", "--ignored")
    if failures:
        raise ExceptionGroup("failed proof controls", failures)
    return {"host": sorted(passed), "certora": sorted(rust)}


def previous_run(api, repo, head, tree):
    """Only trust a completed owner PR run on the merged head and exact tested tree."""
    owner = repo.split("/")[0]
    runs = api(f"actions/workflows/ci.yml/runs?event=pull_request&status=success&head_sha={head}")
    for run in runs["workflow_runs"][:3]:
        if (run["head_sha"] != head or run["event"] != "pull_request"
                or run["conclusion"] != "success" or run["path"] != ".github/workflows/ci.yml"
                or run["head_repository"]["full_name"] != repo
                or run["actor"]["login"] != owner or run["triggering_actor"]["login"] != owner):
            continue
        run_id = int(run["id"])
        jobs = api(f"actions/runs/{run_id}/attempts/{int(run['run_attempt'])}/jobs?per_page=100")
        successful = {job["name"]: job for job in jobs["jobs"] if job["conclusion"] == "success"}
        if not all(f"certora ({suite})" in successful
                   for suite in ("pausable", "mutations", "other", "controls")):
            continue
        for step in successful.get("proofs", {}).get("steps", []):
            if step["name"] == f"Verified tree {tree}" and step["conclusion"] == "success":
                return run_id


def previous():
    repo = os.environ["GITHUB_REPOSITORY"]

    def api(path):
        request = Request(f"https://api.github.com/repos/{repo}/{path}",
                          headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"]})
        with urlopen(request, timeout=10) as response:
            return json.load(response)

    tree, *parents = subprocess.check_output(
        ["git", "show", "-s", "--format=%T %P", "HEAD"], text=True).split()
    if len(parents) == 2:
        try:
            return previous_run(api, repo, parents[1], tree)
        except (OSError, ValueError, KeyError, TypeError) as exc:
            print(f"Proof lookup failed ({exc}); running fresh proofs")


def reports():
    counts = {}
    for path in Path("target/verification").glob("*/report.json"):
        report = json.loads(path.read_text(), object_pairs_hook=unique)
        if report["contract"] != path.parent.name:
            raise ValueError(f"wrong contract in {path}")
        counts[report["contract"]] = len(report["certora"]["rules"])
    return counts


def aggregate(outputs, result="success", reuse=None):
    if reuse:
        if result != "skipped" or os.environ["GITHUB_EVENT_NAME"] != "push":
            raise ValueError("unexpected proof reuse")
        print(f"Verified in https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{reuse}")
        return models(int(reuse))
    if result != "success":
        raise ValueError(f"Certora jobs: {result}")
    # Each whole bundle has already passed prove_bundle's exact rule, witness
    # and process checks. Require the exact partition, not just a total count.
    expected = {"pausable": {}, "other": {}, "controls": CONTROLS,
                "mutations": expected_mutant_rules()}
    for contract, _, rules, _ in EXPECTED_COVERAGE.values():
        suite = "pausable" if contract == "PausableToken" else "other"
        expected[suite][contract] = rules
    actual = {suite: json.loads(value, object_pairs_hook=unique) for suite, value in outputs.items()}
    if actual != expected:
        raise ValueError(f"incomplete verification: expected {expected}, got {actual}")
    return models(int(os.environ["GITHUB_RUN_ID"]))


def models(run):
    locks = sorted(str(Path(source).with_suffix(".spec.lock")) for source in EXPECTED_COVERAGE)
    rules = sum(entry[2] for entry in EXPECTED_COVERAGE.values())
    return {"count": len(locks), "rules": rules, "specs": locks, "run": run}


if __name__ == "__main__":
    key = sys.argv[1]
    if key == "previous":
        run = previous()
        if run:
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print(f"run={run}", file=out)
        sys.exit()
    elif key == "aggregate":
        key = "models"
        value = aggregate(json.loads(os.environ["SUITES"], object_pairs_hook=unique),
                          os.environ["RESULT"], os.environ.get("REUSE"))
    elif key == "controls":
        value = controls()
    elif key == "mutations":
        value = json.loads(MUTANT_REPORT.read_text(), object_pairs_hook=unique)
    elif key in ("pausable", "other"):
        value = reports()
    else:
        raise ValueError(key)
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"{key}={json.dumps(value)}", file=out)
