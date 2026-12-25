"""Negative controls for versioned paired-meter evidence, without upstream artifacts."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from paired import APPROVALS, DEPOSIT, NATIVE, read_runs


class PairedEvidence(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "meter.jsonl"
        self.case = "alloc"
        self.module = dict(suite="stellar", case=self.case, protocol=30, sdk_protocol=30,
                           soro="a" * 64, sdk="b" * 64, full=None, core=None, companion=None, linker=None)
        self.rows = [
            dict(kind="inventory", profile="reference", strict=True, filter=self.case,
                 local=None, modules=[self.module]),
            self.call(0, "__constructor"), self.call(1, "sum"), self.call(2, "sum"),
            dict(kind="summary", calls=3, constructors=1, approved=0, regressions=0),
        ]

    def call(self, index, method):
        return dict(kind="call", case=self.case, scenario='space " # · \\ and\nnewline',
                    ordinal=index, method=method, deployment=index == 0,
                    implementations=[self.module["soro"], self.module["sdk"]],
                    costs=dict(soro=[1] * 16, sdk=[2] * 16), probe=None, child=None, disposition="EXACT")

    def lines(self):
        return [json.dumps(dict(version=1, sequence=i, **row)) + "\n"
                for i, row in enumerate(self.rows)]

    def read(self, lines=None):
        self.path.write_text("".join(self.lines() if lines is None else lines))
        run, = read_runs(self.path, NATIVE, self.case, local=self.rows[0]["local"])
        return run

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
        self.module["case"] = self.rows[0]["filter"] = self.case
        for row in self.rows[1:4]:
            row["case"] = self.case
        self.rows[2]["method"] = "__check_auth"
        with self.assertRaisesRegex(ValueError, "probe coverage"):
            self.read()
        self.rows[2]["probe"] = dict(soro=[2] * 16, sdk=[2] * 16)
        self.read()
        self.rows[2]["probe"]["soro"][15] += 1
        with self.assertRaisesRegex(ValueError, "protected"):
            self.read()

    def test_approved_deposit_is_required_and_does_not_cover_the_first(self):
        self.case, scenario, _, method = DEPOSIT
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
