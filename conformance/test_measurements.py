import json
import os
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from benchmark import BLEND, BLEND_SIGNATURES, benchmark, blend_measurements, stellar_cpu, stellar_measurements
from check_snapshots import SNAPSHOTS
from measurements import RESOURCE_FIELDS, soro_sources
from paired import records
import status
import suites


def libtest(*names, captured="", filtered=0):
    rows = "".join(f"test {name} ... ok\n" for name in names)
    if captured:
        rows += f"\nsuccesses:\n{captured}\n"
    return (f"running {len(names)} tests\n{rows}\ntest result: ok. {len(names)} passed; "
            f"0 failed; 0 ignored; 0 measured; {filtered} filtered out; finished in 0.01s\n")


class JournalIsolation(unittest.TestCase):
    def test_only_existing_evidence_is_published_on_failure(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        output = root / "outputs"
        self.enterContext(patch("suites.ROOT", root))
        self.enterContext(patch.dict(os.environ, GITHUB_OUTPUT=str(output)))
        with patch("suites.subprocess.run", side_effect=subprocess.CalledProcessError(1, "cargo")), \
                self.assertRaises(subprocess.CalledProcessError):
            suites.native_journal()
        with self.assertRaises(SystemExit), suites.evidence_path("pagebook"):
            raise SystemExit(1)
        self.assertFalse(output.exists())
        expected = []
        for name, filename in (("native", "costs.jsonl"), ("pagebook", "")):
            with self.assertRaises(KeyboardInterrupt), suites.evidence_path(name, filename) as path:
                (path if filename else path / "partial.log").write_text("partial")
                expected.append(f"{name}={path.relative_to(root)}")
                raise KeyboardInterrupt
        self.assertEqual(output.read_text().splitlines(), expected)

    @patch("suites.subprocess.run")
    def test_passed_tests_exclude_captured_output_in_every_binary(self, cargo):
        args = ("--test", "a", "--test", "b", "--", "--show-output")
        output = (libtest("first", captured="test fake ... ok") +
                  libtest("second", captured="test other ... ok"))
        cargo.return_value = subprocess.CompletedProcess([], 0, output)
        self.assertEqual(suites.run_tests(["first", "second"], *args), ["first", "second"])
        for wrong in (["first"], ["first", "fake"], ["first", "second", "other"]):
            with self.assertRaisesRegex(ValueError, "expected tests"):
                suites.run_tests(wrong, *args)
        for bad in [output + libtest(), libtest("first", "second"),
                    output.replace("test first ... ok", ""), libtest("first") * 2]:
            cargo.return_value = subprocess.CompletedProcess([], 0, bad)
            with self.assertRaises(ValueError):
                suites.run_tests(["first", "second"], *args)

    @patch("suites.subprocess.run")
    def test_only_explicit_selections_allow_filtered_tests(self, cargo):
        output = libtest("first", filtered=2)
        cargo.return_value = subprocess.CompletedProcess([], 0, output)
        for args in [(), ("--include-ignored",), ("--exact", "--include-ignored")]:
            with self.assertRaises(ValueError):
                suites.run_tests(["first"], "--test", "a", "--", *args)
        suites.run_tests(["first"], "--test", "a", "--", "--ignored")
        cargo.return_value = subprocess.CompletedProcess([], 0, output + libtest(filtered=3))
        suites.run_tests(["first"], "--test", "a", "--test", "b", "--", "--include-ignored", "--exact", "first")
        for bad in [output.replace("0 ignored", "1 ignored"), output.replace("0 measured", "1 measured"),
                    output.replace("0 failed", "1 failed"), output.replace("running 1", "running 2"),
                    output.split("test result:")[0], libtest("first", "first")]:
            cargo.return_value = subprocess.CompletedProcess([], 0, bad)
            with self.assertRaises(ValueError):
                suites.run_tests(["first"], "--test", "a", "--", "--ignored")

    def test_matched_requires_each_replay_and_votes(self):
        tests = ["abi::metadata::matched_stellar_metadata", "abi::metadata::matched_oz_metadata",
                 "abi::metadata::matched_votes_metadata"]
        with patch("suites.subprocess.run") as cargo:
            for missing in tests:
                output = libtest(*(name for name in tests if name != missing))
                cargo.return_value = subprocess.CompletedProcess([], 0, output)
                with self.assertRaisesRegex(ValueError, "expected tests"):
                    suites.check("matched")
            cargo.return_value = subprocess.CompletedProcess([], 0, libtest(*tests))
            suites.check("matched")
            self.assertEqual(cargo.call_args.args[0][-3:], tests)

    def test_graphs_require_both_tests_even_when_cargo_succeeds(self):
        role = "children::paired_child_roles"
        swap = "children::sibling::paired_sdk_sibling"
        with patch.dict(os.environ, SORO_METER_CASE="governor_"), patch("suites.subprocess.run") as cargo:
            for output in ("", libtest(role), libtest(swap), libtest(role, role),
                           libtest(role, captured=f"test {swap} ... ok")):
                cargo.return_value = subprocess.CompletedProcess([], 0, output)
                with self.assertRaises(ValueError):
                    suites.check("graphs")
            cargo.return_value = subprocess.CompletedProcess([], 0, libtest(role, swap))
            suites.check("graphs")
            self.assertNotIn("SORO_METER_CASE", cargo.call_args.kwargs["env"])
            self.assertIn("--show-output", cargo.call_args.args[0])

    def test_native_ignores_shell_selections(self):
        flags = dict(SORO_METER_CASE="governor_", SORO_METER_LOCAL="local::test", SORO_METER_EVIDENCE="unrelated")
        with TemporaryDirectory() as folder, patch("suites.ROOT", Path(folder)), \
                patch.dict(os.environ, flags, GITHUB_OUTPUT=""), patch("suites.subprocess.run") as cargo:
            cargo.return_value = subprocess.CompletedProcess([], 0, libtest("paired_invocations"))
            path = suites.native_journal()
            env = cargo.call_args.kwargs["env"]
            self.assertEqual({k: env[k] for k in flags if k in env}, {"SORO_METER_EVIDENCE": str(path)})
            self.assertIn("--exact", cargo.call_args.args[0])

    def test_prebuilt_runner_requires_the_selected_test_in_its_own_workspace(self):
        with patch.dict(os.environ, SORO_METER_CASE="stale"), patch("suites.subprocess.run") as run:
            work, runner = Path("workspace"), Path("/bin/runner")
            run.return_value = subprocess.CompletedProcess([], 0, libtest("paired_invocations"))
            with self.assertRaisesRegex(ValueError, "expected tests"):
                suites.run_meter("book", runner=runner, cwd=work, test="protocol_invocations")
            self.assertNotIn("SORO_METER_CASE", run.call_args.kwargs["env"])
            selection = ("token", "local::history")
            suites.run_meter("journal", *selection, runner=runner, cwd=work)
            command, = run.call_args.args
            self.assertEqual(command[0], runner)
            self.assertIn("--exact", command)
            self.assertEqual(run.call_args.kwargs["cwd"], work)
            env = run.call_args.kwargs["env"]
            self.assertEqual((env["SORO_METER_CASE"], env["SORO_METER_LOCAL"]), selection)
            self.assertEqual(env["SORO_METER_EVIDENCE"], "journal")

    def test_supplemental_runs_every_scenario_after_an_earlier_failure(self):
        with TemporaryDirectory() as folder, patch("suites.ROOT", Path(folder)), \
                patch.dict(os.environ, GITHUB_OUTPUT=""), patch("suites.subprocess.run") as cargo, \
                patch("suites.check_supplemental") as check:
            total = len(suites.SUPPLEMENTAL)
            cargo.side_effect = [subprocess.CompletedProcess([], 0, "")] + [
                subprocess.CompletedProcess([], 0, libtest("paired_invocations"))] * (total - 1)
            with self.assertRaises(ExceptionGroup) as failure:
                suites.check("supplemental")
            self.assertEqual(len(failure.exception.exceptions), 1)
            self.assertEqual(check.call_count, total - 1)
            self.assertEqual(cargo.call_count, total)
            for call, (name, (case, label)) in zip(cargo.call_args_list, suites.SUPPLEMENTAL.items(), strict=True):
                self.assertIn("--exact", call.args[0])
                env = call.kwargs["env"]
                self.assertEqual(Path(env["SORO_METER_EVIDENCE"]).name, f"{name}.jsonl")
                self.assertEqual((env["SORO_METER_CASE"], env["SORO_METER_LOCAL"]), (case, label))

    def test_measured_suites_check_the_journal_they_recorded(self):
        expected = {
            "aquarius": ("amm_invocations", "aquarius_", True),
            "governor": ("protocol_invocations", "governor_", True),
            "reflector": ("protocol_invocations", "reflector", True),
            "oz": ("paired_invocations", "examples/", False),
        }
        flags = dict(SORO_METER_CASE="stale", SORO_METER_LOCAL="local::stale")
        for suite, (test, case, release) in expected.items():
            with self.subTest(suite=suite), TemporaryDirectory() as folder, \
                    patch("suites.ROOT", Path(folder)), patch.dict(os.environ, flags, GITHUB_OUTPUT=""), \
                    patch("suites.subprocess.run") as cargo:
                cargo.return_value = subprocess.CompletedProcess([], 0, libtest())
                with patch("suites.check_suite") as check, self.assertRaisesRegex(ValueError, "expected tests"):
                    suites.check(suite)
                check.assert_not_called()

                def record(command, *, env, **kwargs):
                    Path(env["SORO_METER_EVIDENCE"]).write_text("{}\n")
                    return subprocess.CompletedProcess(command, 0, libtest(test))

                cargo.side_effect = record
                # A passing test must not hide a journal the checker rejects.
                with self.assertRaises(ValueError):
                    suites.check(suite)
                command, = cargo.call_args.args
                env = cargo.call_args.kwargs["env"]
                self.assertEqual("--release" in command, release)
                self.assertIn("--exact", command)
                self.assertEqual(command[-1], test)
                self.assertEqual(env["SORO_METER_CASE"], case)
                self.assertNotIn("SORO_METER_LOCAL", env)

    def test_overlapping_commands_keep_their_own_evidence(self):
        for suite in ("stellar", "blend", "native"):
            with self.subTest(suite=suite), TemporaryDirectory() as folder:
                root = Path(folder)
                output = root / "outputs"
                paths = []

                def invoke():
                    if suite == "native":
                        return suites.native_journal()
                    return benchmark(suite, ["example"], "fixture", "--")

                def cargo(cmd, *, env, **kwargs):
                    path = Path(env["SORO_METER_EVIDENCE" if suite == "native"
                                    else "SORO_BENCHMARK_EVIDENCE"])
                    paths.append(path)
                    first = len(paths) == 1
                    with path.open("x") as file:
                        file.write('{"version":1' if first else '{"version":1,"sequence":0}\n')
                    if first:
                        # The other process finishes after this writer closes,
                        # before the first caller can open its journal.
                        second = invoke()
                        self.assertEqual(list(records(second)), [{"sequence": 0}])
                    test = "paired_invocations" if suite == "native" else "example"
                    return subprocess.CompletedProcess(cmd, 0, libtest(test))

                with patch("suites.ROOT", root), patch("suites.subprocess.run", cargo), \
                        patch.dict(os.environ, GITHUB_OUTPUT=str(output)):
                    first = invoke()
                with self.assertRaisesRegex(ValueError, "truncated line"):
                    list(records(first))
                self.assertEqual(first, paths[0])
                self.assertNotEqual(*paths)
                self.assertEqual(output.read_text().splitlines(),
                                 [f"{suite}={path.relative_to(root)}" for path in reversed(paths)])


class SourceAccounting(unittest.TestCase):
    def test_private_settlement_is_counted_once(self):
        numbered = Path("examples/swap/swap.soro")
        sibling = Path("examples/soroban-examples/atomic_swap/sdk_swap.soro")
        helper = Path("packages/exchange/settle.soro")
        for entry in (numbered, sibling):
            self.assertEqual(soro_sources([entry]), [entry, helper])
        self.assertEqual(soro_sources([numbered, sibling]), [numbered, helper, sibling])
        matcher = Path("examples/soroban-examples/atomic_multiswap/atomic_multiswap.soro")
        self.assertEqual(soro_sources([matcher]), [matcher])


class ReplayArtifacts(unittest.TestCase):
    def test_one_bad_artifact_does_not_stop_its_suite(self):
        contracts = status.Contracts()
        pairs = [("a", "a.soro"), ("b", "b.soro"), ("c", "c.soro")]
        sizes = {"a": 1, "b": 2, "c": 3, "extra": 4}
        with patch("status.replay_sizes", return_value=sizes), \
                patch("status.ensure_source", return_value=Path("sdk")), \
                patch("status.matched_sources", return_value=pairs), \
                patch.object(contracts, "add", side_effect=[SystemExit("digest"), None, ValueError("length")]) as add, \
                self.assertRaises(ExceptionGroup) as failure:
            contracts.replay("run", "stellar")
        self.assertEqual([call.args[0] for call in add.call_args_list], ["a", "b", "c"])
        self.assertEqual([str(e) for e in failure.exception.exceptions],
                         ["digest", "length", "Unexpected sizes: ['extra']"])


class BenchmarkReports(unittest.TestCase):
    def setUp(self):
        self.artifacts = json.loads(Path("conformance/status.json").read_text())["artifacts"]
        self.replay = self.enterContext(patch.object(status.Contracts, "replay", autospec=True))
        self.replay.side_effect = self.measure
        self.native = self.enterContext(patch("status.native_calls", return_value=({}, {})))
        self.blend = self.enterContext(patch("status.blend", return_value=({}, {}, [])))
        self.write = self.enterContext(patch.object(Path, "write_text"))

    def measure(self, contracts, run, key):
        if key == "stellar":
            contracts.artifacts.update(self.artifacts)
            contracts.lines["increment"] = [1, 2]

    def test_stale_snapshot_still_collects_both_journals(self):
        self.artifacts["increment"]["full"][0] += 1
        with self.assertRaises(ExceptionGroup) as failure:
            status.snapshots("run")
        error, = failure.exception.exceptions
        self.assertIn("benchmark and replay artifacts differ", str(error))
        self.native.assert_called_once()
        self.blend.assert_called_once()
        self.write.assert_not_called()

    def test_size_failures_keep_the_verified_pairs_for_other_comparisons(self):
        for case, metric in [("examples/fungible-votes", "core"), ("blend/factory", "full")]:
            row = self.artifacts[case]
            row[metric][0] = row[metric][1] + 1
        with self.assertRaises(ExceptionGroup) as failure:
            status.snapshots("run")
        error, = failure.exception.exceptions
        self.assertIn("examples/fungible-votes core:", str(error))
        self.assertIn("blend/factory full:", str(error))
        self.native.assert_called_once_with(self.artifacts)
        self.blend.assert_called_once()
        self.write.assert_not_called()

    def test_independent_failures_are_reported_together(self):
        self.native.side_effect = subprocess.CalledProcessError(1, "cargo")
        self.blend.side_effect = ValueError("Blend measurement")
        with self.assertRaises(ExceptionGroup) as failure:
            status.snapshots("run")
        self.assertEqual(failure.exception.exceptions, (self.native.side_effect, self.blend.side_effect))
        self.write.assert_not_called()

    def test_failed_build_cannot_reuse_cached_blend_references(self):
        with patch.dict(os.environ, SORO_BUILDS=""), self.assertRaises(ExceptionGroup) as failure:
            status.snapshots("run")
        error, = failure.exception.exceptions
        self.assertIn("missing Blend reference build", str(error))
        self.native.assert_called_once()
        self.blend.assert_not_called()
        self.write.assert_not_called()

    def test_replay_failure_does_not_block_other_checks(self):
        self.replay.side_effect = [SystemExit("wrong WASM"), None]
        with self.assertRaises(ExceptionGroup) as failure:
            status.snapshots("run")
        self.assertEqual(str(failure.exception.exceptions[0]), "wrong WASM")
        self.assertEqual([call.args[2] for call in self.replay.call_args_list], list(status.REPOS))
        self.native.assert_called_once()
        self.blend.assert_called_once()
        self.write.assert_not_called()

    def test_all_reports_are_rendered_before_publication(self):
        outputs = status.snapshots("run")
        self.assertEqual(set(outputs), set(map(Path, SNAPSHOTS["matched"])))
        with patch("status.section", side_effect=["ready", ValueError("missing section")]), \
                self.assertRaisesRegex(ValueError, "missing section"):
            status.snapshots("run")
        self.write.assert_not_called()


class StellarSnapshot(unittest.TestCase):
    def setUp(self):
        self.snapshot = json.loads(Path(__file__).with_name("benchmarks.json").read_text())

    def test_exact_operation_inventory(self):
        self.assertEqual(len(stellar_cpu(self.snapshot)), 20)
        for field in ("operations", "resources"):
            ops = self.snapshot[field]["token"]
            row = ops.pop("mint")
            with self.assertRaisesRegex(ValueError, "operation inventory"):
                stellar_cpu(self.snapshot)
            ops["other"] = row
            with self.assertRaisesRegex(ValueError, "operation inventory"):
                stellar_cpu(self.snapshot)
            ops["mint"] = ops.pop("other")
        for field in ("operations", "resources"):
            ops = self.snapshot[field]["token"]
            ops["other"] = ops.pop("mint")
        with self.assertRaisesRegex(ValueError, "operation inventory"):
            stellar_cpu(self.snapshot)

    def test_cpu_must_match_full_vectors(self):
        for side in (0, 1):
            cpu = self.snapshot["operations"]["token"]["mint"]["cpu"]
            cpu[side] += 1
            with self.assertRaisesRegex(ValueError, "CPU differs"):
                stellar_cpu(self.snapshot)
            cpu[side] -= 1
        self.snapshot["resourceFields"].reverse()
        with self.assertRaisesRegex(ValueError, "resource order"):
            stellar_cpu(self.snapshot)


class CostGates(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "benchmark.jsonl"
        self.artifact = dict(kind="artifact", case="timelock", full=[8, 10], sha256=["a"*64, "b"*64])
        self.stellar = [self.artifact, *(
            dict(kind="measurement", case="timelock", operation=op, rust=rust,
                 bytes=size, implementation=self.artifact["sha256"][rust], costs=[n]*16)
            for rust, size, n in ((False, 8, 1), (True, 10, 10))
            for op in ("deposit", "claim"))]

    def write(self, rows, test="timelock"):
        self.path.write_text("".join(json.dumps(dict(version=1, test=test, sequence=i) | row) + "\n"
                                     for i, row in enumerate(rows)))
        return self.path

    def test_regression_cannot_be_offset_by_another_operation(self):
        self.assertEqual(len(RESOURCE_FIELDS), 16)
        _, metrics = stellar_measurements(self.write(self.stellar), ["timelock"])
        self.assertEqual(metrics["timelock", "deposit"]["soro"], [8] + [1]*16)
        for i, metric in enumerate(RESOURCE_FIELDS):
            counters = [1]*16
            counters[i] = 11
            self.stellar[1]["costs"] = counters
            with self.subTest(metric=metric), self.assertRaisesRegex(ValueError, f"timelock.deposit: {metric}"):
                stellar_measurements(self.write(self.stellar), ["timelock"])
        self.artifact["full"] = [11, 10]
        with self.assertRaisesRegex(ValueError, "invalid artifact"):
            stellar_measurements(self.write(self.stellar), ["timelock"])

    def test_missing_costs_are_not_zero(self):
        for values in ([1]*15, [0]*16, [1]*15 + [-1], [True]*16, [1]*12 + [0]*4):
            self.stellar[1]["costs"] = values
            with self.assertRaises(ValueError):
                stellar_measurements(self.write(self.stellar), ["timelock"])

    def test_duplicate_cannot_mask_a_regression(self):
        first, second, *rest = self.stellar
        for rows in ([first, second, second, *rest], [first, *rest, second],
                     self.stellar[:-1], self.stellar + [first]):
            with self.assertRaises(ValueError):
                stellar_measurements(self.write(rows), ["timelock"])
        for change in (dict(version=2), dict(test="other"), dict(sequence=2), dict(extra=0),
                       dict(bytes=9), dict(operation="claim"), dict(rust=True), dict(kind="trace")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                stellar_measurements(self.write([first, second | change, *rest]), ["timelock"])

    def test_swap_requires_both_loads_of_the_same_market(self):
        market = self.artifact | dict(case="atomic_swap")
        pair = [self.stellar[i] | dict(case="atomic_swap", operation="swap") for i in (1, 3)]
        for loads in ([market], [market, market | dict(sha256=["c"*64, "b"*64])],
                      [market, market | dict(case="other")]):
            with self.assertRaises(ValueError):
                stellar_measurements(self.write(loads + pair, "atomic_swap"), ["atomic_swap"])

    def test_same_size_substitution(self):
        for index in (1, 3):
            rows = self.stellar.copy()
            rows[index] = rows[index] | dict(implementation="c"*64)
            with self.assertRaisesRegex(ValueError, "WASM digest differs"):
                stellar_measurements(self.write(rows), ["timelock"])

    def test_identical_implementations_cannot_pass_by_matching_measurements(self):
        self.artifact.update(full=[8, 8], sha256=["a"*64]*2)
        for row in self.stellar[1:]:
            row.update(bytes=8, implementation="a"*64, costs=[1]*16)
        with self.assertRaisesRegex(ValueError, "identical implementations"):
            stellar_measurements(self.write(self.stellar), ["timelock"])

    @patch.dict(BLEND, {"blend::pool_setup": ("pool", [("pool", 2)])}, clear=True)
    @patch.dict(BLEND_SIGNATURES, pool="816558707023879713522c17eb549d779d981af5fd663bed8132f6ddb3994348")
    def test_rejected_blend_operation(self):
        trace = dict(kind="trace", method="submit", ok=False, cpu=10, memory=10)
        call = dict(kind="call", scenario="pool", input="c"*64, soro=[1]*16, sdk=[10]*16)
        rows = [self.artifact | dict(case="pool"),
                trace | dict(implementation="a"*64, cpu=1, memory=1),
                trace | dict(implementation="b"*64),
                call | dict(ordinal=0, method="__constructor", outcome="ok:" + "d"*64),
                call | dict(ordinal=1, method="submit", outcome="error:Contract(1)")]
        _, calls = blend_measurements(self.write(rows, "blend::pool_setup"))
        self.assertEqual(calls[1]["sdk"], [10]*16)
        for index, change in ((1, dict(implementation="b"*64)), (2, dict(ok=True)),
                              (2, dict(method="swap")), (2, dict(cpu=2)), (3, dict(ordinal=1)),
                              (3, dict(soro=[1]*15 + [11])), (4, dict(soro=[1, 11] + [1]*14)),
                              (4, dict(scenario="other")), (4, dict(input="bad"))):
            changed = rows.copy()
            changed[index] = rows[index] | change
            with self.subTest(index=index, change=change), self.assertRaises(ValueError):
                blend_measurements(self.write(changed, "blend::pool_setup"))
        for indices, change in (((1, 2, 4), dict(method="swap")), ((4,), dict(input="a"*64)),
                                ((3,), dict(outcome="ok:" + "a"*64)), ((4,), dict(outcome="error:garbage")),
                                ((4,), dict(outcome="error:Contract(2)"))):
            changed = [row | change if i in indices else row for i, row in enumerate(rows)]
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "changed Blend scenario"):
                blend_measurements(self.write(changed, "blend::pool_setup"))
