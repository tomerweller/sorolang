"""Negative controls for the per-invocation stock evidence gate."""
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import allocation
import security
import stock


def sample(spec, pins):
    case, ordinal, operation, args, a, b = deepcopy(spec)
    costs = [1] * 16
    return dict(version=1, kind="call", suite="account" if pins == security.PINS else "alloc",
                case=case, ordinal=ordinal, operation=operation, input=args,
                soro=dict(a, sha256=pins[0], costs=costs.copy()),
                sdk=dict(b, sha256=pins[1], costs=costs.copy()))


class Evidence(unittest.TestCase):
    def setUp(self):
        self.enterContext(redirect_stdout(StringIO()))

    def test_journal_framing_and_diagnostics(self):
        specs = list(security.manifest("local::empty_signatures"))
        rows = [sample(spec, security.PINS) for spec in specs]
        first, second = [json.dumps(row) + "\n" for row in rows]
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "stock.jsonl"
            path.write_text(first + second)
            self.assertEqual(list(stock.observations(path)), rows)
            for bad in ("not JSON\n", "\n", "NaN\n", first.replace('"version": 1', '"version": 1, "version": 1'),
                        first.replace('"version": 1', '"version": true'), first.replace('"version": 1', '"version": 2')):
                path.write_text(bad + second)
                output = StringIO()
                self.assertFalse(stock.report("account", security.PINS, specs, list(stock.observations(path)), output))
                a, b = map(json.loads, output.getvalue().splitlines())
                self.assertEqual((a["disposition"], b["disposition"]), ("MISMATCH", "APPROVED_DIFFERENCE"))
                self.assertEqual((b["version"], b["kind"], b["actual"]), (1, "comparison", rows[1]))
            path.write_text(first + second.rstrip())
            self.assertIn("malformed", list(stock.observations(path))[1])

    def allocation_fixture(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(stock, "ROOT", root))
        (root / "Cargo.lock").write_text('[[package]]\nname="soroban-env-host"\nversion="30.0.1"\n')
        reference = root / "target/reference/matched/alloc/reference.wasm"
        reference.parent.mkdir(parents=True)
        reference.write_bytes(b"reference")
        pins = allocation.PINS[0], sha256(reference.read_bytes()).hexdigest()
        spec = next(allocation.manifest())

        def run():
            return stock.run("alloc", pins, [spec], "allocation::paired_allocation_limits")

        return run, sample(spec, pins)

    @patch.object(stock.subprocess, "run")
    def test_failed_or_missing_producer_cannot_reuse_evidence(self, cargo):
        run, row = self.allocation_fixture()

        def produce(*args, env, **kwargs):
            (Path(env["SORO_STOCK_EVIDENCE"]) / "alloc.jsonl").write_text(json.dumps(row) + "\n")
            return cargo.return_value

        cargo.side_effect = produce
        cargo.return_value.returncode = 0
        self.assertTrue(run())
        cargo.return_value.returncode = 1
        self.assertFalse(run())
        cargo.side_effect = None
        cargo.return_value.returncode = 0
        self.assertFalse(run())
        self.assertEqual(len(list(stock.ROOT.glob("target/stock/*/alloc.jsonl"))), 2)

    @patch.object(stock.subprocess, "run")
    def test_overlapping_runs_check_only_their_own_evidence(self, cargo):
        run, valid = self.allocation_fixture()
        invalid = dict(valid, ordinal=99)
        directories = []

        def produce(*args, env, **kwargs):
            directory = Path(env["SORO_STOCK_EVIDENCE"])
            directories.append(directory)
            outer = len(directories) == 1
            (directory / "alloc.jsonl").write_text(json.dumps(invalid if outer else valid) + "\n")
            if outer:
                # Complete a valid run between the first producer's write and its validation.
                self.assertTrue(run())
            return cargo.return_value

        cargo.side_effect = produce
        cargo.return_value.returncode = 0
        self.assertFalse(run())
        self.assertEqual(len(set(directories)), 2)
        for directory, row, verdict in zip(directories, (invalid, valid), ("MISMATCH", "EXACT"), strict=True):
            self.assertEqual(json.loads((directory / "alloc.jsonl").read_text()), row)
            report = json.loads((directory / "alloc-report.jsonl").read_text())
            self.assertEqual((report["actual"], report["disposition"]), (row, verdict))

    def test_allocation_requires_real_exhaustion_and_recovery(self):
        specs = {(s[0], s[1]): s for s in allocation.manifest()}
        self.assertEqual(len(specs), 243)
        self.assertEqual(sum(s[4] != s[5] for s in specs.values()), 21)
        self.assertNotIn(("sum(500001)", 1), specs)
        pins = allocation.PINS
        for n in (489023, 500000, 533036):
            spec = specs[f"sum({n})", 1]
            row = sample(spec, pins)
            self.assertEqual(stock.validate("alloc", pins, spec, row), "MISMATCH")
            row["sdk"]["costs"][0] = stock.CPU + 1
            self.assertEqual(stock.validate("alloc", pins, spec, row), "APPROVED_DIFFERENCE")
            for other in (("sum(489022)", 1), ("sum(533037)", 1), (f"sum({n})", 2)):
                wrong = deepcopy(row)
                wrong.update(case=other[0], ordinal=other[1], input=specs[other][3])
                self.assertEqual(stock.validate("alloc", pins, specs[other], wrong), "MISMATCH")
            row["soro"]["costs"][0] = stock.CPU + 1
            self.assertEqual(stock.validate("alloc", pins, spec, row), "MISMATCH")

    def test_account(self):
        specs = list(security.manifest("local::distinct_signers"))
        rows = [sample(spec, security.PINS) for spec in specs]

        def accepted(observed):
            return stock.report("account", security.PINS, specs, observed, StringIO())

        self.assertTrue(accepted(rows))
        for invalid in [[], rows[:-1], rows + rows[:1], [rows[1], *rows[1:]], rows[::-1],
                        [None, *rows[1:]], [{"malformed": "{"}, *rows[1:]]]:
            self.assertFalse(accepted(invalid))
        for field in ("version", "kind", "suite", "case", "ordinal", "operation", "input"):
            wrong = deepcopy(rows)
            wrong[0][field] = "different"
            self.assertFalse(accepted(wrong))
        for side in ("soro", "sdk"):
            for field in ("sha256", "outcome", "success", "costs"):
                wrong = deepcopy(rows)
                del wrong[1][side][field]
                self.assertFalse(accepted(wrong))
            for field in rows[0][side]["effects"]:
                wrong = deepcopy(rows)
                del wrong[0][side]["effects"][field]
                self.assertFalse(accepted(wrong))
            for change in ({"auth": []}, {"ledger": 1}, {"code_ttl": 4094},
                           {"events": ["unexpected"]}, {"rollback": True}):
                wrong = deepcopy(rows)
                wrong[0][side]["effects"].update(change)
                self.assertFalse(accepted(wrong))
            wrong = deepcopy(rows)
            wrong[0][side]["effects"]["after"][0][2] += 1
            self.assertFalse(accepted(wrong))
        # Agreement on either side's outcome is not the reviewed difference.
        wrong = deepcopy(rows)
        wrong[1]["sdk"]["outcome"] = "Void"
        wrong[1]["sdk"]["success"] = True
        self.assertFalse(accepted(wrong))
        for i in range(16):
            wrong = deepcopy(rows)
            wrong[0]["soro"]["costs"][i] += 1
            self.assertFalse(accepted(wrong))
