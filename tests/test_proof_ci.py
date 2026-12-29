from contextlib import redirect_stderr
import io
import json
import os
import unittest
from unittest.mock import patch

from changes_ci import needs_proofs
from proof_ci import CONTROLS, EXPECTED_COVERAGE, aggregate, controls, previous_run
from verify_ci import expected_mutant_rules


class ProofSelection(unittest.TestCase):
    def test_inputs(self):
        for path in [*EXPECTED_COVERAGE, "examples/tallies/tallies.test.soro",
                     "examples/soroban-examples/upgrade/new_contract.soro",
                     "packages", "packages/openzeppelin/fungible_errors.soro", "packages/exchange/settle.soro",
                     "examples/new/extra.spec.lock", "packages/new/extra.spec.lock",
                     "examples/aquarius/soro.build.json", "src/test_runner.rs",
                     "crates/soro-compiler/src/backend.rs", "crates/soro-conformance/src/lib.rs",
                     "stdlib/stellar/token.soro",
                     "tests/certora/arithmetic.rs", "tests/support/scratch.rs", "tests/verify_ci.py", "rust-toolchain.toml",
                     ".github/workflows/ci.yml", ".github/actions/install-stellar-tools/action.yml",
                     "tests/changes_ci.py", "tests/test_changes_ci.py"]:
            self.assertTrue(needs_proofs(path), path)
        for path in ["examples/aquarius/pool.soro", "packages/aquarius/math.soro",
                     "examples/openzeppelin/vault/vault.test.soro", "README.md",
                     ".github/workflows/docs.yml", ".github/runner/README.md"]:
            self.assertFalse(needs_proofs(path), path)

    def setUp(self):
        self.run = dict(id=42, run_attempt=1, head_sha="head", event="pull_request",
                        conclusion="success", path=".github/workflows/ci.yml",
                        head_repository=dict(full_name="owner/project"),
                        actor=dict(login="owner"), triggering_actor=dict(login="owner"))
        self.jobs = [dict(name=f"certora ({suite})", conclusion="success")
                     for suite in ("pausable", "mutations", "other", "controls")]
        self.jobs.append(dict(name="proofs", conclusion="success",
                              steps=[dict(name="Verified tree abc", conclusion="success")]))

    def lookup(self, tree="abc", **changes):
        def api(path):
            if path.startswith("actions/workflows/"):
                return {"workflow_runs": [self.run | changes]}
            self.assertEqual(path, "actions/runs/42/attempts/1/jobs?per_page=100")
            return {"jobs": self.jobs}
        return previous_run(api, "owner/project", "head", tree)

    def test_provenance(self):
        self.assertEqual(self.lookup(), 42)
        self.assertIsNone(self.lookup(tree="other"))
        self.assertIsNone(self.lookup(head_sha="other"))
        self.assertIsNone(self.lookup(head_repository=dict(full_name="fork/project")))
        self.assertIsNone(self.lookup(actor=dict(login="other")))
        self.assertIsNone(self.lookup(triggering_actor=dict(login="other")))
        self.assertIsNone(self.lookup(conclusion="failure"))
        self.jobs[-1]["steps"][0]["conclusion"] = "skipped"
        self.assertIsNone(self.lookup())

    def test_all_jobs_required(self):
        for job in self.jobs:
            job["conclusion"] = "skipped"
            self.assertIsNone(self.lookup())
            job["conclusion"] = "success"

    def test_controls_only_credit_executed_tests(self):
        class Fixture(unittest.TestCase):
            def test_first(self):
                pass

            @unittest.skip("missing dependency")
            def test_second(self):
                pass

        with patch("proof_ci.VerificationFailures", Fixture), \
                patch.dict(CONTROLS, host=["test_first", "test_second"]), \
                patch("proof_ci.run_tests", return_value=CONTROLS["certora"]) as rust, \
                redirect_stderr(io.StringIO()):
            with self.assertRaises(ExceptionGroup) as error:
                controls()
            self.assertIn("passed ['test_first']", str(error.exception.exceptions[0]))
            rust.assert_called_once()
            Fixture.test_second = Fixture.test_first
            self.assertEqual(controls(), CONTROLS)

    @patch.dict(os.environ, GITHUB_EVENT_NAME="push", GITHUB_REPOSITORY="owner/project",
                GITHUB_RUN_ID="43")
    def test_aggregate(self):
        suites = dict(pausable={}, other={}, mutations=expected_mutant_rules(), controls=CONTROLS)
        for name, _, count, _ in EXPECTED_COVERAGE.values():
            suites["pausable" if name == "PausableToken" else "other"][name] = count
        outputs = {key: json.dumps(value) for key, value in suites.items()}
        fresh = aggregate(outputs)
        self.assertEqual(aggregate({}, "skipped", "42"), fresh | {"run": 42})
        with self.assertRaises(ValueError):
            aggregate({}, "skipped")
        with self.assertRaises(ValueError):
            aggregate({}, "failure", "42")
        with self.assertRaises(ValueError):
            aggregate(outputs | {"mutations": "{}"})
        for group in CONTROLS:
            missing = CONTROLS | {group: CONTROLS[group][1:]}
            with self.assertRaisesRegex(ValueError, "incomplete verification"):
                aggregate(outputs | {"controls": json.dumps(missing)})
