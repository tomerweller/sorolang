import json
import subprocess
from hashlib import sha256
from io import StringIO
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import oz_gate
from oz_gate import inspect, oz_stock, read_seal


class RegistrySeal(unittest.TestCase):
    def vectors(self):
        suite = "registry_vectors"

        def role(name, pin):
            frames = [dict(method=m, costs=[1, 0] + [1] * 14) for m in ("first", "second")]
            return dict(role=name, registry=pin, implementation=pin, diagnostics=["ok"],
                        ledger={"protocol": 30}, exceeded=[False] * 4, costs=[1] * 16, success=True,
                        outcome="00", before=[], after=[], auth=[], target="a", method="root",
                        args="", verify=None, deployment=False, upgrade=False, result="ok",
                        events=[], frames=frames)

        identity = dict(suite=suite, ordinal=0, label="test")
        row = dict(**identity, roles=[role(*item) for item in oz_stock.PINS.items()],
                   revision=oz_gate.oz.OZ, host="30.0.1", reference=oz_gate.oz.CANONICAL,
                   protocol=28, limits=[100_000_000, 40 << 20], findings=dict(canonical=[], historical=[]),
                   disposition="EXACT", expected_by_role=["00"] * 3, expected="00")
        timing = role("sdk30", oz_gate.oz.SHA256["oz_verifier_sdk30"])
        return row, dict(**identity, sdk="30.0.0", protocol=30, role=timing)

    def inspect_vectors(self, row, observation):
        suite = row["suite"]
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        path = folder / suite
        path.mkdir()
        data = json.dumps(row).encode()
        (path / "calls.jsonl").write_bytes(data)
        seal = dict(version=1, suite=suite, roots=1, children=2, sha256=sha256(data).hexdigest(),
                    modules=list(oz_stock.PINS.items()), abi_matches=["0.1.0", "0.1.1"])
        (path / "seal.json").write_text(json.dumps(seal))
        report = StringIO()
        with patch.dict(oz_gate.INVENTORY, {suite: (1, 2)}), \
                patch.object(oz_gate, "timing_rows", return_value=[observation]):
            counts, _, gaps = inspect(folder, suite, report)
        return counts, gaps, list(map(json.loads, report.getvalue().splitlines()))

    def test_all_roles_require_valid_root_and_child_counters(self):
        for index in range(4):
            for child, metric, value in [(False, 1, 0), (False, 12, -1), (False, 12, 0),
                                         (True, 12, 0), (True, 1, -1), (True, 4, True),
                                         (True, 4, 2**63)]:
                row, timing = self.vectors()
                role = [*row["roles"], timing["role"]][index]
                frame = role["frames"][0] if child else role
                frame["costs"][metric] = value
                with self.subTest(role=role["role"], child=child, metric=metric, value=value), \
                        self.assertRaises(ValueError):
                    self.inspect_vectors(row, timing)

    def test_sdk30_behavior_mismatches_belong_to_the_changed_frame(self):
        for changed in (None, 1):
            row, timing = self.vectors()
            role = timing["role"]
            frame = role if changed is None else role["frames"][changed]
            frame["method"] = "changed"
            with self.subTest(changed=changed):
                counts, gaps, rows = self.inspect_vectors(row, timing)
                self.assertEqual(len(gaps), 1)
                self.assertEqual(counts["sdk30_MISMATCH"], 1)
                self.assertEqual([r["disposition"] for r in rows], ["EXACT"] * 3)
                self.assertEqual({r["child"]: r["sdk30_disposition"] for r in rows},
                                 {i: "MISMATCH" if i == changed else "EXACT" for i in (None, 0, 1)})

    def test_failed_process_wrong_test_and_invalid_seal_do_not_hide_later_suites(self):
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        names = ["registry_stock_depths", "registry_vectors", "registry_controls", "registry_ttl"]
        self.enterContext(patch.object(oz_gate, "INVENTORY", dict.fromkeys(names)))

        def cargo(command, *, env, stdout, stderr):
            self.assertEqual(env["OZ_RUN"], folder.name)
            self.assertIn("--show-output", command)
            self.assertNotIn("--nocapture", command)
            self.assertEqual(stdout, subprocess.PIPE)
            name = command[command.index("--lib") + 1]
            suite = name.split("::")[-1]
            stderr.write(b"compiler diagnostics\n")
            actual = "wrong" if suite == names[1] else name
            output = (f"running 1 test\ntest {actual} ... ok\nsuccesses:\ntest {name} ... ok\n"
                      "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 12 filtered out; finished in 0.01s\n")
            return subprocess.CompletedProcess(command, 101 if suite == names[0] else 0, output.encode())

        with patch.object(oz_gate.subprocess, "run", side_effect=cargo) as run, \
                patch.object(oz_gate, "inspect", side_effect=[ValueError("bad seal"), ({}, [], [])]) as inspect_suite, \
                self.assertRaises(ExceptionGroup) as failure:
            oz_gate.validate(folder, None, execute=True)
        self.assertEqual(len(failure.exception.exceptions), 3)
        self.assertEqual(run.call_count, len(names))
        self.assertEqual([call.args[1] for call in inspect_suite.call_args_list], names[2:])
        for suite in names:
            text = (folder / f"{suite}.log").read_text()
            self.assertIn("compiler diagnostics", text)
            self.assertIn("successes:", text)
        self.assertIn("children::oz_upgrade::boundaries::registry_ttl", text)

    def test_registry_seal_requires_both_references_and_the_complete_inventory(self):
        roles = list(oz_stock.PINS.items())
        suite = "registry_stock_depths"
        seal = dict(version=1, suite=suite, roots=40, children=8, sha256=sha256(b"original").hexdigest(),
                    modules=roles, abi_matches=["0.1.0", "0.1.1"])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / suite / "seal.json"
            path.parent.mkdir()
            path.write_text(json.dumps(seal))
            self.assertEqual(read_seal(path, suite), seal["sha256"])
            path.with_name("calls.jsonl").write_bytes(b"changed")
            with self.assertRaisesRegex(SystemExit, "journal seal"):
                inspect(Path(folder), suite, None)
            for edit in (dict(version=True), dict(suite="registry_ttl"), dict(roots=39),
                         dict(children=7), dict(modules=roles[::-1]), dict(abi_matches=["0.1.1"])):
                with self.subTest(edit=edit), self.assertRaises((ValueError, SystemExit)):
                    path.write_text(json.dumps(seal | edit))
                    read_seal(path, suite)
