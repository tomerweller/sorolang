"""Negative controls for versioned paired-meter evidence, without upstream artifacts."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from paired import APPROVALS, DEPOSIT, NATIVE, ROOT, VOTES, expected_inventory, read_runs


class PairedEvidence(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.path = self.root / "meter.jsonl"
        (self.root / "examples").mkdir()
        (self.root / "conformance").mkdir()
        (self.root / "conformance/oz-tests.txt").write_text("")
        (self.root / "conformance/status.json").write_text(json.dumps({
            "artifacts": {"alloc": {"sha256": [["a" * 64], "b" * 64]}}
        }))
        self.case = "alloc"
        self.suite(self.case, "alloc::test::space # · and punctuation")
        self.module = dict(suite="stellar", case=self.case, protocol=30, sdk_protocol=30,
                           soro="a" * 64, sdk="b" * 64, full=None, core=None, companion=None, linker=None)
        self.rows = [
            dict(kind="inventory", profile="reference", strict=True, filter=self.case,
                 local=None, modules=[self.module]),
            self.call(0, "__constructor"), self.call(1, "sum"), self.call(2, "sum"),
            dict(kind="summary", calls=3, constructors=1, approved=0, regressions=0),
        ]

    def suite(self, case, *names):
        (self.root / "conformance/stellar-tests.txt").write_text(f"{case}\tfixture.soro\t{len(names)}\n")
        (self.root / "examples/fixture.soro").write_text("contract Fixture {}\n")
        (self.root / "examples/fixture.test.soro").write_text(
            "".join(f'test "{name}" {{ assert true }}\n' for name in names))

    def call(self, index, method):
        return dict(kind="call", case=self.case, scenario="alloc::test::space # · and punctuation",
                    ordinal=index, method=method, deployment=index == 0,
                    implementations=[self.module["soro"], self.module["sdk"]],
                    costs=dict(soro=[1] * 16, sdk=[2] * 16), probe=None, child=None, disposition="EXACT")

    def lines(self):
        return [json.dumps(dict(version=1, sequence=i, **row)) + "\n"
                for i, row in enumerate(self.rows)]

    def read(self, lines=None):
        self.path.write_text("".join(self.lines() if lines is None else lines))
        run, = read_runs(self.path, NATIVE, self.case, local=self.rows[0]["local"],
                         strict=self.rows[0]["strict"], root=self.root)
        return run

    def test_missing_module_or_scenario_even_after_recounting(self):
        self.case = self.rows[0]["filter"] = ""
        self.suite("alloc", self.rows[1]["scenario"], "alloc::second")
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()
        self.rows.insert(-1, dict(self.rows[1], scenario="alloc::second"))
        self.rows[-1].update(calls=4, constructors=2)
        with self.assertRaisesRegex(ValueError, "missing methods"):
            self.read()
        self.rows.insert(-1, dict(self.rows[2], scenario="alloc::second"))
        self.rows[-1]["calls"] = 5
        self.read()
        self.rows[0]["modules"].append(dict(self.module, case="counter"))
        with (self.root / "conformance/stellar-tests.txt").open("a") as f:
            f.write("counter\tcounter.soro\t1\n")
        (self.root / "examples/counter.soro").write_text("contract Counter {}\n")
        (self.root / "examples/counter.test.soro").write_text('test "counter::one" { assert true }\n')
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()
        for row in self.rows[1:3]:
            self.rows.insert(-1, dict(row, case="counter", scenario="counter::one"))
        self.rows[-1].update(calls=7, constructors=3)
        self.read()
        del self.rows[4:6]
        self.rows[-1].update(calls=5, constructors=2)
        with self.assertRaisesRegex(ValueError, "scenario inventory"):
            self.read()

    def test_native_floor_and_exclusions(self):
        self.rows[0]["strict"] = False
        self.rows.pop(1)
        self.rows[-1].update(calls=2, constructors=0)
        for row in self.rows[1:-1]:
            row["disposition"] = "CPU_ONLY"
        self.read()
        self.case = self.rows[0]["filter"] = ""
        with self.assertRaisesRegex(ValueError, "incomplete paired native"):
            self.read()
        modules, traces = expected_inventory(NATIVE, "", ROOT, False, None)
        self.assertEqual({case for _, case in modules} - {case for case, _ in traces},
                         {"modular_account", "examples/upgradeable/v2"})
        self.assertNotIn(VOTES, {case for case, _ in traces})
        _, strict = expected_inventory(NATIVE, "", ROOT, True, None)
        self.assertIn(VOTES, {case for case, _ in strict})
        self.assertTrue(set(traces) < set(strict))

    def test_native_calls_and_inventory_bind_both_hashes(self):
        self.rows[0]["strict"] = False
        self.rows.pop(1)
        self.rows[-1].update(calls=2, constructors=0)
        for row in self.rows[1:-1]:
            row["disposition"] = "CPU_ONLY"
        self.read()
        for index, key in enumerate(("soro", "sdk")):
            original = self.module[key]
            self.rows[1]["implementations"][index] = "c" * 64
            with self.assertRaisesRegex(ValueError, "wrong implementation"):
                self.read()
            self.module[key] = self.rows[2]["implementations"][index] = "c" * 64
            with self.assertRaisesRegex(ValueError, "wrong native module"):
                self.read()
            self.module[key] = original
            for row in self.rows[1:-1]:
                row["implementations"][index] = original

    def test_companion_starts_v2_and_switches_only_after_upgrade(self):
        self.case = "examples/upgradeable/v2"
        scenario = self.case + "::test::test_mint_between_upgrade_and_migrate"
        self.suite(self.case, scenario)
        self.module["case"] = self.rows[0]["filter"] = self.case
        self.module["companion"] = dict(case="examples/upgradeable/v1", protocol=26,
                                        soro="c" * 64, sdk="d" * 64)
        methods = ["__constructor", "grant_role", "grant_role", "grant_role", "upgrade",
                   "mint", "total_supply", "migrate", "total_supply"]
        v1, v2 = ["c" * 64, "d" * 64], ["a" * 64, "b" * 64]
        self.rows[1:-1] = [dict(self.call(i, method), scenario=scenario, implementations=v1 if i < 5 else v2)
                           for i, method in enumerate(methods)]
        self.rows[-1]["calls"] = len(methods)
        self.read()
        for i, row in enumerate(self.rows[1:-1]):
            row["implementations"] = v2 if i < 5 else v1
            with self.subTest(ordinal=i), self.assertRaisesRegex(ValueError, "wrong implementation"):
                self.read()
            row["implementations"] = v1 if i < 5 else v2
        self.rows[5]["method"] = "grant_role"
        with self.assertRaisesRegex(ValueError, "wrong upgrade sequence"):
            self.read()

    def test_framing_and_order(self):
        self.assertEqual(self.read().calls[1].scenario, self.rows[2]["scenario"])
        a, b, c, d, e = self.lines()
        for lines in ([], [a, b, c, d], [a, b, d, c, e], [a, b, c, c, d, e],
                      [a, b, c, d, e, e], [a, b, c, d, e.rstrip()],
                      [a.replace('"version": 1', '"version": 2'), b, c, d, e],
                      [a, b, c.replace('"ordinal": 1', '"ordinal": 1, "ordinal": 1'), d, e]):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                self.read(lines)

    def test_exact_schema_identity_and_inventory(self):
        original = deepcopy(self.rows)
        for i, change in [
            (0, dict(profile="first")), (0, dict(strict=1)), (0, dict(modules=[])),
            (0, dict(modules=[self.module, self.module])), (0, dict(modules=[dict(self.module, protocol=28)])),
            (1, dict(deployment=1)), (2, dict(ordinal=2)), (2, dict(method="")),
            (2, dict(costs=dict(soro=[1] * 15, sdk=[2] * 15))), (2, dict(unexpected=True)),
            (2, dict(implementations=["a" * 64, "c" * 64])), (2, dict(disposition="APPROVED_DIFFERENCE")),
            (-1, dict(calls=4)), (-1, dict(approved=1)), (-1, dict(regressions=1)),
        ]:
            self.rows = deepcopy(original)
            self.rows[i].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.read()
        del self.rows[1]["probe"]
        self.rows[-1]["regressions"] = 0
        with self.assertRaises(ValueError):
            self.read()

    def test_each_field_and_each_repeated_invocation(self):
        for index in (1, 2, 3):
            values = self.rows[index]["costs"]["soro"]
            for counter in range(16):
                for bad in (True, -1, 1.0, 2**63, 3):
                    values[counter] = bad
                    with self.subTest(index=index, counter=counter, bad=bad), self.assertRaises(ValueError):
                        self.read()
                values[counter] = 1

    def test_envelope_is_required_and_gated_separately(self):
        self.case = "modular_account"
        self.suite(self.case, "modular_account::test::test")
        self.module["case"] = self.rows[0]["filter"] = self.case
        for row in self.rows[1:4]:
            row.update(case=self.case, scenario="modular_account::test::test")
        self.rows.pop(3)
        self.rows[-1]["calls"] = 2
        self.rows[2]["method"] = "__check_auth"
        with self.assertRaisesRegex(ValueError, "probe coverage"):
            self.read()
        self.rows[2]["probe"] = dict(soro=[2] * 16, sdk=[2] * 16)
        self.read()
        self.rows[2]["probe"]["soro"][15] += 1
        with self.assertRaisesRegex(ValueError, "protected"):
            self.read()
        self.rows[2].update(method="protected", probe=None)
        with self.assertRaisesRegex(ValueError, "callback sequence"):
            self.read()
        self.rows.pop(2)
        self.rows[-1]["calls"] = 1
        with self.assertRaisesRegex(ValueError, "callback sequence"):
            self.read()

    def test_approved_deposit_is_required_and_does_not_cover_the_first(self):
        self.case, scenario, _, method = DEPOSIT
        self.suite(self.case, scenario)
        self.module.update(case=self.case, sdk=APPROVALS[DEPOSIT])
        self.rows[0].update(filter=self.case, local=scenario)
        self.rows[1:4] = [dict(self.call(i, op), scenario=scenario)
                          for i, op in enumerate(("__constructor", method, method))]
        self.rows[3]["disposition"] = "APPROVED_DIFFERENCE"
        self.rows[-1]["approved"] = 1
        self.rows[3]["costs"]["soro"][4] = 3  # Successful write after SDK budget exhaustion.
        self.read()
        self.rows[2]["costs"]["soro"][4] = 3
        with self.assertRaises(ValueError):
            self.read()
        self.rows[2]["costs"]["soro"][4] = 1
        self.rows[3]["costs"]["soro"][0] = 2
        with self.assertRaises(ValueError):
            self.read()
        self.rows.pop(3)
        self.rows[-1].update(calls=2, approved=0)
        with self.assertRaises(ValueError):
            self.read()
