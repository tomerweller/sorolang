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

        calls, self.rows = [], []
        history, effects, meters = sha256(), sha256(), sha256()
        target = addr(1)
        ledger = [instance(500, target=f"{1:064x}")]
        for i, (method, ok, result) in enumerate([("__constructor", True, target), ("mint", False, u32(0) + u32(1))]):
            calls.append([module, method, ok, encoded(result)])
            history.update(bytes(12) + target[4:] + u32(len(method)) + method.encode() + vec() + bytes([ok]) + result)
            vectors = costs(deployment=ok)
            meters.update(b"".join(n.to_bytes(8) for n in vectors["sdk"]))
            state = [ledger if i else [], ledger, [deployment_auth(vec()) if ok else []], [], not ok]
            effects.update(json.dumps(state, separators=(",", ":")).encode() + b"\n")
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
                release_excess=[], disposition="EXACT"))
        roles = ("reference", "upstream")
        fixture = dict(calls=calls, histories=dict.fromkeys(roles, history.hexdigest()),
                       costs=dict.fromkeys(roles, meters.hexdigest()), effects=effects.hexdigest())
        (directory / "integration.json").write_text(json.dumps({"soroswap": fixture}))

    def check(self, rows):
        self.path.write_text("".join(json.dumps(row) + "\n" for row in rows))
        return integration.check(self.path, {"soroswap"})

    def test_complete_ordered_journal(self):
        self.assertEqual(self.check(self.rows), {"soroswap": 2})
        first, last = self.rows
        for rows in [[], [first], [first, last, last | dict(sequence=2)], [first, last | dict(sequence=0)],
                     [last | dict(sequence=0), first | dict(sequence=1)], [first, last | dict(test="extra")]]:
            with self.assertRaises(ValueError):
                self.check(rows)

    def test_physical_identity_limits_rollback_and_outcomes(self):
        first, last = self.rows
        for change in [
            dict(limits=[400_000_001, 41943040]), dict(revision="a" * 40), dict(host="30.0.0"),
            dict(release=last["sdk"]), dict(soro=last["soro"] | dict(implementation="b" * 64)),
            dict(sdk=last["sdk"] | dict(protocol=20)), dict(soro=last["soro"] | dict(ok=True)),
            dict(release=last["release"] | dict(rollback=False)), dict(disposition="MISMATCH"),
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check([first, last | change])

    def test_shared_drift_is_rejected(self):
        for change in [dict(timestamp=1), dict(args=encoded(vec(addr(2)))), dict(auth=[[]]),
                       dict(events=[["AAAAAA==", False]]), dict(after=[instance(501, target=f"{1:064x}")])]:
            rows = deepcopy(self.rows)
            for role in ("soro", "sdk", "release"):
                rows[0][role].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "effects|history"):
                self.check(rows)

    def test_all_deployment_costs_use_sdk30_and_reference_meters_are_pinned(self):
        for j in range(16):
            rows = deepcopy(self.rows)
            rows[0]["soro"]["costs"][j] = rows[0]["sdk"]["costs"][j] + 1
            with self.subTest(counter=j), self.assertRaisesRegex(ValueError, "exceeds"):
                self.check(rows)
        for role in ("sdk", "release"):
            rows = deepcopy(self.rows)
            rows[0][role]["costs"] = [n + 1 for n in rows[0][role]["costs"]]
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, "changed .* costs"):
                self.check(rows)
