from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import replay
from compare import RUST_SHA256, SDK30_SHA256, local_run
from paired_fixtures import costs, observations
from upstream import PINS

SORO = "a" * 64


def write(path, rows):
    path.write_text("".join(json.dumps(row) + "\n" for row in rows))


class ReplayInventory(unittest.TestCase):
    @staticmethod
    def output(count=137):
        tests = "".join(f"test case{i} ... ok\n" for i in range(count))
        return (f"running {count} tests\n{tests}\ntest result: ok. {count} passed; 0 failed; "
                "0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n")

    @patch("replay.subprocess.run")
    def test_an_incomplete_native_run_cannot_define_the_expected_tests(self, run):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        run.return_value = subprocess.CompletedProcess([], 0, self.output(136))
        with self.assertRaisesRegex(ValueError, "expected 137 tests"):
            replay.test_names([], root, {}, root / "native.log")

    @patch("replay.compare", return_value=True)
    @patch("replay.harness", return_value="observer")
    @patch("replay.subprocess.run")
    def test_a_substituted_test_fails_without_suppressing_the_other_sides(self, run, harness, compare):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        native = self.output()
        changed = native.replace("case136", "different")
        run.side_effect = [subprocess.CompletedProcess([], 0, text)
                           for text in ("", native, changed, native, native)]
        with self.assertRaises(ExceptionGroup) as caught:
            replay.replay(root, root, "upstream", "reference", "soro", SORO)
        error, = caught.exception.exceptions
        self.assertIn("rust: changed upstream tests: ['case136', 'different']", str(error))
        self.assertEqual(run.call_count, 5)
        compare.assert_called_once_with(root, SORO)

    @patch("replay.compare", return_value=False)
    @patch("replay.harness", return_value="observer")
    @patch("replay.subprocess.run")
    def test_local_native_observer_and_journal_failures_are_all_reported(self, run, harness, compare):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        ok = subprocess.CompletedProcess([], 0, self.output())
        run.side_effect = [subprocess.CalledProcessError(1, "local"),
                           subprocess.CompletedProcess([], 0, self.output(136)),
                           subprocess.CompletedProcess("rust", 101, ""), ok, ok]
        with self.assertRaises(ExceptionGroup) as caught:
            replay.replay(root, root, "upstream", "reference", "soro", SORO)
        local, native, observer, journals = caught.exception.exceptions
        self.assertTrue(run.call_args_list[0].kwargs["check"])
        self.assertEqual(local.cmd, "local")
        self.assertIn("expected 137 tests", str(native))
        self.assertEqual(observer.cmd, "rust")
        self.assertIn("mismatched PageBook calls", str(journals))
        self.assertEqual([c.kwargs["env"]["PAGEBOOK_SIDE"] for c in run.call_args_list[2:]],
                         ["rust", "sdk30", "soro"])
        compare.assert_called_once_with(root, SORO)


class UpstreamObservations(unittest.TestCase):
    def setUp(self):
        target = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.target = target
        self.rust = target / "pagebook-rust.jsonl"
        self.sdk30 = target / "pagebook-sdk30.jsonl"
        self.soro = target / "pagebook-soro.jsonl"
        self.row = dict(version=1, case="a", ordinal=0, method="bid", digest="1" * 64,
                        metrics=[1] * 16, side="rust", wasm_sha256=RUST_SHA256)
        self.calls = [dict(self.row, ordinal=i, method=m) for i, m in enumerate(["bid", "fill", "bid"])]
        self.write_pair()
        rows = replay.traces(self.rust, "rust", RUST_SHA256)
        self.expected = replay.inventory(rows)
        self.enterContext(patch.object(replay, "TRACE", replay.observations(rows)))
        refs = dict.fromkeys(("rust", "sdk30"), replay.fingerprint(rows))
        self.enterContext(patch.object(replay, "REFERENCE_TRACES", refs))

    def write_pair(self):
        write(self.rust, self.calls)
        write(self.sdk30, [dict(c, side="sdk30", wasm_sha256=SDK30_SHA256) for c in self.calls])
        write(self.soro, [dict(c, side="soro", wasm_sha256=SORO) for c in self.calls])

    def check_journal_errors(self, *messages):
        with patch.object(replay, "INVENTORY", self.expected), self.assertRaises(ExceptionGroup) as caught:
            replay.compare(self.target, SORO)
        for message, error in zip(messages, caught.exception.exceptions, strict=True):
            self.assertIsInstance(error, ValueError)
            self.assertIn(message, str(error))

    def test_copied_and_swapped_journals_are_rejected(self):
        rust, soro = self.rust.read_bytes(), self.soro.read_bytes()
        self.soro.write_bytes(rust)
        self.check_journal_errors("expected soro side")
        self.rust.write_bytes(soro)
        self.check_journal_errors("expected rust side", "expected soro side")

    def test_relabeling_or_replacing_a_single_executable_is_rejected(self):
        write(self.soro, [dict(c, side="soro") for c in self.calls])
        self.check_journal_errors("unexpected soro WASM")
        self.write_pair()
        self.calls[-1]["wasm_sha256"] = "b" * 64
        write(self.rust, self.calls)
        self.check_journal_errors("unexpected rust WASM")
        with self.assertRaisesRegex(ValueError, "identical PageBook executables"):
            replay.compare(self.target, RUST_SHA256)

    def test_sdk30_substitution_is_rejected(self):
        write(self.sdk30, [dict(c, side="sdk30") for c in self.calls])
        self.check_journal_errors("unexpected sdk30 WASM")
        with self.assertRaisesRegex(ValueError, "identical PageBook executables"):
            replay.compare(self.target, SDK30_SHA256)

    def test_each_side_requires_cpu_memory_and_fee(self):
        for side, wasm in [("soro", SORO), ("rust", RUST_SHA256), ("sdk30", SDK30_SHA256)]:
            path = getattr(self, side)
            for index in (0, 1, 12):
                metrics = [1] * 16
                metrics[index] = 0
                write(path, [dict(self.row, side=side, wasm_sha256=wasm, metrics=metrics)])
                with self.subTest(side=side, index=index), self.assertRaisesRegex(ValueError, "missing"):
                    replay.traces(path, side, wasm)

    def test_each_reference_independently_bounds_every_metric_and_trace(self):
        actual = ("place", "a", [1] * 16)
        self.assertEqual(replay.mismatches(actual, actual, actual), [])
        for index, side in enumerate(("rust", "sdk30")):
            refs = [actual, actual]
            refs[index] = ("place", "b", [1] * 16)
            self.assertEqual(replay.mismatches(actual, *refs), [f"{side}:trace"])
            for i, metric in enumerate(replay.RESOURCE_FIELDS):
                limits = [2] * 16
                limits[i] = 0
                refs[index] = ("place", "a", limits)
                self.assertEqual(replay.mismatches(actual, *refs), [f"{side}:{metric}"])

    def test_identical_method_substitution_on_all_sides_is_rejected(self):
        self.calls[-1]["method"] = "fill"
        self.write_pair()
        self.check_journal_errors(*(f"{side}: upstream method inventory changed" for side in ("rust", "sdk30", "soro")))

    def test_identical_trace_substitution_on_all_sides_is_rejected(self):
        self.calls[-1]["digest"] = "2" * 64
        self.write_pair()
        self.check_journal_errors("rust: upstream observations", "rust: reference trace",
                                  "sdk30: upstream observations", "sdk30: reference trace",
                                  "soro: upstream observations")
        self.assertEqual(len((self.target / "pagebook.csv").read_text().splitlines()), 4)

    def test_both_reference_cost_histories_are_pinned(self):
        self.calls[-1]["metrics"] = [2] * 16
        self.write_pair()
        self.check_journal_errors("rust: reference trace or costs", "sdk30: reference trace or costs")

    def test_parallel_tests_keep_separate_call_order(self):
        def read(*calls):
            write(self.rust, calls)
            return replay.traces(self.rust, "rust", RUST_SHA256)

        row = self.row
        result = read(row, dict(row, case="b"), dict(row, ordinal=1))
        self.assertEqual([len(result[k]) for k in ("a", "b")], [2, 1])
        for edit in (dict(version=2), dict(ordinal=1), dict(metrics=[1] * 15),
                     dict(metrics=[True] * 16), dict(digest="abc"), dict(method="")):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                read(row | edit)
        for field in ("side", "wasm_sha256"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                read({k: v for k, v in row.items() if k != field})
        with self.assertRaises(ValueError):
            read(row, row)


class LocalObservations(unittest.TestCase):
    def test_matching_inventory_and_calls_must_also_match_all_builds(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / "conformance").mkdir()
        (root / "conformance/protocol-tests.txt").write_text("pagebook\tpagebook.soro\t1\n")
        (root / "examples").mkdir()
        (root / "examples/pagebook.soro").write_text("contract PageBook {}\n")
        scenario = "pagebook::matching::overflow_rolls_back_the_walk"
        (root / "examples/pagebook.test.soro").write_text(f'test "{scenario}" {{ assert true }}\n')
        path = root / "pagebook-local.jsonl"
        reference = root / "target/reference/matched/pagebook/reference.wasm"
        reference.parent.mkdir(parents=True)
        reference.write_bytes(b"SDK")
        sdk = sha256(reference.read_bytes()).hexdigest()
        original = reference.with_name("upstream.wasm")
        original.write_bytes(b"upstream")
        upstream = sha256(original.read_bytes()).hexdigest()
        self.enterContext(patch("compare.RUST_SHA256", upstream))
        self.enterContext(patch("compare.SDK30_SHA256", sdk))
        self.enterContext(patch("paired.observation_pins", return_value={
            "pagebook": "d2c090b18cb3d0c5c21640e8cfa44e17ca2fd591f56dc0b53244009b4a99d473"
        }))

        def check(soro, sdk, upstream=upstream):
            module = dict(suite="protocol", case="pagebook", protocol=30, sdk_protocol=30, upstream=upstream,
                          revision=PINS["pagebook"][1],
                          soro=soro, sdk=sdk, full=[1, 2], core=[1, 2], companion=None, linker=None)
            def call(i, method):
                deploy = i == 0
                return dict(kind="call", case="pagebook", scenario=scenario, implementations=[soro, sdk],
                            ordinal=i, method=method, deployment=deploy, costs=costs(deploy),
                            probe=None, child=None, disposition="EXACT", **observations(deploy))
            rows = [
                dict(kind="inventory", host="30.0.1", profile="reference", filter="", local=None, modules=[module]),
                call(0, "__constructor"), call(1, "create_market"), *(call(i, "place") for i in range(2, 5)),
                dict(kind="summary", calls=5, constructors=1, approved=0, regressions=0),
            ]
            write(path, [dict(row, version=3, sequence=i) for i, row in enumerate(rows)])
            return local_run(path, root, SORO)

        self.assertEqual(check(SORO, sdk).summary.calls, 5)
        with self.assertRaises(ValueError):
            check(SORO, sdk, sdk)
        for pair in ((sdk, SORO), ("b" * 64, sdk), (SORO, "b" * 64)):
            with self.subTest(pair=pair), self.assertRaisesRegex(ValueError, "unexpected local PageBook WASM|wrong PageBook reference hash"):
                check(*pair)
        with self.assertRaisesRegex(ValueError, "wrong implementation"):
            check(sdk, sdk)
