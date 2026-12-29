"""Negative controls for the SDK integration journal, independent of compiled WASMs."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import integration
from paired_artifacts import soro_hashes
from paired_fixtures import costs
from paired_observations import addr, deployment_auth, encoded, instance, u32, vec
from upstream import PINS


class IntegrationEvidence(unittest.TestCase):
    def setUp(self):
        directory = Path(self.enterContext(TemporaryDirectory()))
        self.path = directory / "observations.jsonl"
        module = "soroswap_token"
        local = soro_hashes(integration.DIRECTORY)
        sdk, original = integration.pins("soroswap", "reference")
        test = "amm::soroswap_round_trip"
        self.enterContext(patch.object(integration, "DIRECTORY", directory))
        self.enterContext(patch.object(integration, "inventory", return_value=[
            (test, "soroswap", [("soroswap", "reference", 2)])]))
        self.enterContext(patch.object(integration, "soro_hashes", return_value=local))
        self.enterContext(patch.object(integration, "pins", return_value=(sdk, original)))

        calls, hashes, self.rows = [], [], []
        target = addr(1)
        ledger = [instance(500, target=f"{1:064x}")]
        for i, (method, ok, result) in enumerate([("__constructor", True, target), ("mint", False, u32(0) + u32(1))]):
            calls.append([module, method, ok, encoded(result)])
            vectors = costs(deployment=ok)
            state = [ledger if i else [], ledger, [deployment_auth(vec()) if ok else []], [], not ok]
            invocation = [0, 0, encoded(target[4:]), method, encoded(vec()), ok, encoded(result)]
            pin = [invocation] * 3 + [state, vectors["sdk"], vectors["sdk"]]
            hashes.append(sha256(json.dumps(pin, separators=(",", ":")).encode()).hexdigest())
            obs = dict(ledger=0, timestamp=0, target=encoded(target[4:]), args=encoded(vec()), method=method,
                       before=state[0], after=ledger, auth=state[2], events=[], rollback=not ok,
                       ok=ok, outcome=encoded(result), protocol=30, costs=vectors["sdk"])
            self.rows.append(dict(
                version=1, kind="integration", test=test, sequence=i, ordinal=i, scenario="soroswap",
                suite="soroswap", profile="reference", revision=PINS["soroswap"][1], module=module,
                host="30.0.1", protocol=30, limits=integration.LIMITS, method=method, expected=calls[-1][2:],
                soro=dict(obs, role="soro", implementation=local[module], costs=vectors["soro"]),
                sdk=dict(obs, role="reference", implementation=sdk[module]),
                release=dict(obs, role="upstream", implementation=original[module], protocol=20),
                release_excess=[], host_errors=[], scenario_errors=[]))
        fixture = dict(calls=calls, observations=dict(reference=hashes, first=hashes))
        (directory / "integration.json").write_text(json.dumps({"soroswap": fixture}))
        self.report = self.path.with_suffix(".report.json")

    def check(self, rows):
        self.report.unlink(missing_ok=True)
        self.path.write_text("".join((row if isinstance(row, str) else json.dumps(row)) + "\n" for row in rows))
        return integration.check(self.path, {"soroswap"})

    def dispositions(self):
        return [row["disposition"] for row in json.loads(self.report.read_text())["operations"]]

    def rejected(self, rows, reason):
        with self.assertRaises(ExceptionGroup) as failure:
            self.check(rows)
        self.assertRegex("\n".join(map(str, failure.exception.exceptions)), reason)

    def test_complete_ordered_journal(self):
        self.assertEqual(self.check(self.rows), {"soroswap": 2})
        self.assertEqual(self.dispositions(), ["EXACT", "EXACT"])
        first, last = self.rows
        for rows in [[], [first], [first, last, last | dict(sequence=2)], [first, last | dict(sequence=0)],
                     [last | dict(sequence=0), first | dict(sequence=1)], [first, last | dict(test="extra")]]:
            self.rejected(rows, "misordered|unexpected|missing|duplicate")

    def test_unreadable_or_missing_record_does_not_shift_later_verdicts(self):
        last = self.rows[1]
        for rows in [["{", last], [last], [last | dict(sequence=0)], [self.rows[0] | dict(soro=None), last]]:
            self.rejected(rows, "missing")
            self.assertEqual(self.dispositions(), ["MISMATCH", "EXACT"])
            report = json.loads(self.report.read_text())
            self.assertEqual(report["operations"][1]["sequence"], rows[-1]["sequence"])

    def test_invalid_sequence_cannot_hide_a_changed_operation(self):
        first, last = self.rows
        for sequence in (0, 2):
            self.rejected([first, last | dict(sequence=sequence, host_errors=["bad auth"])], "misordered")
            report = json.loads(self.report.read_text())
            self.assertIn("bad auth", str(report["operations"][1]["errors"]))

    def test_failed_scenario_with_a_complete_prefix_still_fails(self):
        self.rows[0]["scenario_errors"] = ["unexpected invocation history (3 calls)"]
        self.rejected(self.rows, "unexpected invocation history")
        self.assertEqual(json.loads(self.report.read_text())["errors"], self.rows[0]["scenario_errors"])
        self.assertEqual(self.dispositions(), ["EXACT", "EXACT"])

    def test_physical_identity_limits_rollback_and_outcomes(self):
        first, last = self.rows
        for change in [
            dict(limits=[400_000_001, 41943040]), dict(revision="a" * 40), dict(host="30.0.0"),
            dict(release=last["sdk"]), dict(soro=last["soro"] | dict(implementation="b" * 64)),
            dict(sdk=last["sdk"] | dict(protocol=20)), dict(soro=last["soro"] | dict(ok=True)),
            dict(release=last["release"] | dict(rollback=False)), dict(host_errors=["input mismatch"]),
        ]:
            with self.subTest(change=change):
                self.rejected([first, last | change], "environment|implementation|outcome|rollback|failed comparison")
                self.assertEqual(self.dispositions(), ["EXACT", "MISMATCH"])

    def test_shared_drift_is_rejected(self):
        for change in [dict(timestamp=1), dict(args=encoded(vec(addr(2)))), dict(auth=[[]]),
                       dict(events=[["AAAAAA==", False]]), dict(after=[instance(501, target=f"{1:064x}")])]:
            rows = deepcopy(self.rows)
            for role in ("soro", "sdk", "release"):
                rows[0][role].update(change)
            with self.subTest(change=change):
                self.rejected(rows, "changed inputs, effects or reference costs")
                self.assertEqual(self.dispositions(), ["MISMATCH", "EXACT"])

    def test_all_deployment_costs_use_sdk30_and_reference_meters_are_pinned(self):
        for j in range(16):
            rows = deepcopy(self.rows)
            rows[0]["soro"]["costs"][j] = rows[0]["sdk"]["costs"][j] + 1
            with self.subTest(counter=j):
                self.rejected(rows, "exceeds")
        for role in ("sdk", "release"):
            rows = deepcopy(self.rows)
            rows[0][role]["costs"] = [n + 1 for n in rows[0][role]["costs"]]
            with self.subTest(role=role):
                self.rejected(rows, "changed .* costs")
                self.assertEqual(self.dispositions(), ["MISMATCH", "EXACT"])

    def test_independent_host_checks_identify_each_bad_cost_vector(self):
        # A lower fee clears the ceilings but contradicts the metered resources.
        for i, row in enumerate(self.rows):
            row["soro"]["costs"][12] -= 1
            self.rejected(self.rows, "wrong fees or rent")
            operations = json.loads(self.report.read_text())["operations"]
            for j, operation in enumerate(operations):
                self.assertEqual(operation["disposition"], "MISMATCH" if j <= i else "EXACT")
                if j <= i:
                    self.assertIn("wrong fees or rent", str(operation["errors"]))

    def test_unfinished_host_cannot_pass_any_operation(self):
        with patch("paired.cargo_executable", return_value="paired_evidence"), \
                patch("paired.subprocess.run") as host:
            host.return_value.returncode = 1
            host.return_value.stderr = "interrupted"
            self.rejected(self.rows, "interrupted")
            self.assertEqual(self.dispositions(), ["MISMATCH", "MISMATCH"])
            self.assertIn("interrupted", str(json.loads(self.report.read_text())["unresolved"]))

    def test_independent_failures_and_host_batch_survive_a_missing_observation(self):
        first, last = self.rows
        scenarios = [("soroswap", "reference", 2), ("soroswap", "first", 2)]
        other = [row | dict(profile="first", sequence=i + 2,
                            sdk=row["sdk"] | dict(role="first"),
                            release=row["release"] | dict(role="upstream-first"))
                 for i, row in enumerate(self.rows)]
        other[1]["host_errors"] = ["auth mismatch"]
        with patch.object(integration, "inventory", return_value=[(first["test"], "soroswap", scenarios)]), \
                patch("paired.cargo_executable", return_value="paired_evidence"), \
                patch("paired.subprocess.run") as host:
            host.return_value.returncode = 0
            self.rejected([first | dict(sdk=None), last, *other], "failed comparison: soroswap first #1 mint")
            self.assertEqual(self.dispositions(), ["MISMATCH", "EXACT", "EXACT", "MISMATCH"])
            host.assert_called_once()
