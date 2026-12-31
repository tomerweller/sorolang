"""Regression checks for paired artifact identity and size inventories."""
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay
import oz_replay
from sizes import check_limits, measure, replay_path, replay_sizes
from upstream import ROOT, REPOS, STELLAR_MODULES, cargo_executable, compile_module


class ReplayJournals(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch.object(replay, "ROOT", self.root))
        self.enterContext(patch.object(replay, "OUT", self.root / "target/reference"))
        self.build = self.enterContext(patch.object(replay, "soro_cli"))
        (self.root / "conformance").mkdir()
        for key in REPOS:
            (self.root / f"conformance/{key}-tests.txt").write_text("coverage\n")
        self.record = dict(version=1, sequence=0, case="increment", full=[81, 82],
                           sha256=["a"*64, "b"*64])

    def test_private_helpers_leave_production_sources_and_binaries_unchanged(self):
        tree = self.root
        (tree / "soro/examples").mkdir(parents=True)
        (tree / "soro/packages").symlink_to(ROOT / "packages")
        sdk = tree / "reference.wasm"
        sdk.write_bytes(b"sdk")
        shared = "openzeppelin/governance/governance_token"
        for case, name, symbol in [("token", replay.STELLAR_PORTS["token"], "Token"),
                                   *(row for row in replay.CASES["oz"] if row[1] == shared)]:
            src = tree / f"soro/examples/{name}.soro"
            original = (ROOT / f"examples/{name}.soro").read_bytes()
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(original)
            binary = src.with_suffix(".wasm")
            binary.write_bytes(b"production")
            client = tree / case / "src/test.rs"
            client.parent.mkdir(parents=True)
            client.write_text(f"env.register({symbol}, ());")
            with patch.object(replay, "subprocess") as cargo:
                cargo.run.return_value = subprocess.CompletedProcess([], 0,
                    "running 1 test\ntest example ... ok\n\ntest result: ok. 1 passed; "
                    "0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n")
                self.assertEqual(replay.replay_tests(tree, case, symbol, src, {symbol: binary}, sdk), ["example"])
            if case == "token":
                self.assertIn("token_test.wasm", client.read_text())
                self.assertIn("get_allowance", (tree / "token/token_test.soro").read_text())
            else:
                self.assertIn(str(binary), client.read_text())
                self.assertNotIn('use "openzeppelin/voting_token"', replay.fixture_source(tree, src))
            self.assertEqual(src.read_bytes(), original)
            self.assertEqual(binary.read_bytes(), b"production")

    def test_inlined_packages_keep_their_imports(self):
        (self.root / "soro").mkdir()
        (self.root / "soro/packages").symlink_to(ROOT / "packages")
        for _, name, _ in replay.CASES["oz"]:
            source = replay.fixture_source(self.root, ROOT / f"examples/{name}.soro")
            self.assertNotIn('"./', source, name)

    def test_ttl_reference_must_run_the_same_tests(self):
        client = self.root / "ttl/src/test.rs"
        client.parent.mkdir(parents=True)
        sdk = self.root / "sdk.wasm"
        sdk.write_bytes(b"sdk")
        binary = self.root / "ttl.wasm"
        summary = "0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n"
        passed = "running 1 test\ntest restore ... ok\n\ntest result: ok. 1 passed; " + summary
        empty = "running 0 tests\n\ntest result: ok. 0 passed; " + summary

        def replay_with(reference):
            client.write_text("env.register(TtlContract, ());\nassert_eq!(resources.write_entries, 2);")

            def cargo(cmd, **kwargs):
                rust = "--lib" in cmd
                self.assertIn(str(sdk if rust else binary), client.read_text())
                return subprocess.CompletedProcess(cmd, 0, reference if rust else passed)

            with patch.object(replay.subprocess, "run", cargo):
                return replay.replay_tests(self.root, "ttl", "TtlContract", binary.with_suffix(".soro"),
                                           {"TtlContract": binary}, sdk)

        self.assertEqual(replay_with(passed), ["restore"])
        for bad in (empty, passed.replace("restore", "other"), passed.replace("0 filtered", "1 filtered")):
            with self.assertRaises(ValueError):
                replay_with(bad)
            self.assertIn(str(binary), client.read_text())

    def test_replay_reserves_selected_suites_before_build(self):
        for key in REPOS:
            old = replay_path(self.root, "previous", key)
            old.parent.mkdir(parents=True)
            replay.publish(old, "previous", key, "coverage\n", [self.record])
        self.build.side_effect = RuntimeError("build failed")
        for i, args in enumerate(([], ["oz", "stellar"], ["stellar", "--rebuild-reference"])):
            run = str(i)
            with self.assertRaisesRegex(RuntimeError, "build failed"):
                replay.main(["--run", run, *args])
            for key in REPOS:
                path = replay_path(self.root, run, key)
                self.assertEqual(path.parent.exists(), key in (args or REPOS))
                with self.assertRaises(FileNotFoundError):
                    replay_sizes(self.root, run, key)
                self.assertIn("increment", replay_sizes(self.root, "previous", key))

    def test_failed_suite_never_publishes_but_runs_the_next_suite(self):
        for tree in ("examples", "packages"):
            (self.root / tree).mkdir()
        failures = []
        with replay.attempt(failures, "SDK reference"):
            raise SystemExit("wrong digest")
        broken = ExceptionGroup("incomplete stellar replay", failures)
        with patch.object(replay, "extract_archive", side_effect=lambda key, tree: (tree / "packages").mkdir()), \
                patch.object(replay, "inventory", return_value="coverage\n") as inventory, \
                patch.object(replay, "replay_suite", side_effect=[broken, ({}, [self.record])]), \
                self.assertRaises(ExceptionGroup) as error:
            replay.main(["--run", "partial", "--update"])
        self.assertEqual(error.exception.exceptions, (broken,))
        self.assertEqual(str(broken.exceptions[0]), "wrong digest")
        self.assertEqual(broken.exceptions[0].__notes__, ["SDK reference"])
        self.assertIsInstance(broken.exceptions[0].__cause__, SystemExit)
        self.assertEqual(inventory.call_count, 1)
        self.assertEqual(inventory.call_args.args[1], "oz")
        self.assertFalse(replay_path(self.root, "partial", "stellar").exists())
        self.assertIn("increment", replay_sizes(self.root, "partial", "oz"))

    def test_references_precede_clients_and_only_complete_builds_are_stamped(self):
        cases = [("a", "one", ""), ("b", "two", "B"), ("c", "three", "C")]
        stamp = self.root / ".stamp"
        output = self.root / "github"
        for broken in (False, True):
            calls = []
            stamp.write_text("obsolete")
            output.write_text("")

            def reference(tree, case, *args, **kwargs):
                calls.append(f"build {case}")
                if broken and case == "a":
                    raise SystemExit("failed build")
                return tree / f"{case}.wasm"

            def client(tree, case, symbol, src, bindings, wasm):
                calls.append(f"test {case}")
                self.assertEqual(wasm, tree / f"{case}.wasm")
                if case == "b":
                    raise ValueError("failed test")
                return ["ok"]

            with patch.dict(os.environ, GITHUB_OUTPUT=str(output), CARGO_TARGET_DIR="saved"), \
                    patch.dict(replay.CASES, stellar=cases), \
                    patch.object(replay, "reference_cache", return_value=(stamp, "stamp", [], {}, {})), \
                    patch.object(replay, "sdk_reference", reference), \
                    patch.object(replay, "sdk_graph", return_value=nullcontext()), \
                    patch.object(replay, "production_pair", return_value=("src", {})), \
                    patch.object(replay, "replay_tests", client):
                with self.assertRaises(ExceptionGroup) as error:
                    replay.replay_suite(self.root, "stellar")
                self.assertEqual(os.environ["CARGO_TARGET_DIR"], "saved")
            self.assertEqual(calls, ["build a", "build b", "build c"] +
                             ([] if broken else ["test a"]) + ["test b", "test c"])
            self.assertEqual([str(e) for e in error.exception.exceptions],
                             (["failed build"] if broken else []) + ["failed test"])
            self.assertEqual(stamp.exists(), not broken)
            self.assertEqual(output.read_text(), "" if broken else "references=true\n")

    def test_failed_client_restores_every_temporary_import(self):
        tree = self.root
        crate = tree / "increment_with_pause"
        (crate / "src").mkdir(parents=True)
        (crate / "src/lib.rs").write_text('file = "old.wasm"; file = "absent.wasm";')
        child = tree / f"soro/examples/{replay.STELLAR_PORTS['pause']}.wasm"
        child.parent.mkdir(parents=True)
        child.write_bytes(b"soro")
        old, absent = crate / "old.wasm", crate / "absent.wasm"
        old.write_bytes(b"original")

        def fail(*args, **kwargs):
            self.assertEqual([p.read_bytes() for p in (old, absent)], [b"soro"] * 2)
            raise ValueError("failed client")

        with patch.object(replay.subprocess, "run", fail), self.assertRaisesRegex(ValueError, "failed client"):
            replay.replay_tests(tree, crate.name, "Counter", tree / "c.soro", {}, tree / "sdk.wasm")
        self.assertEqual(old.read_bytes(), b"original")
        self.assertFalse(absent.exists())

    def test_registry_failures_preserve_other_roles_and_check_the_release_lock(self):
        with patch.object(oz_replay.oz, "verify_lock") as verify, \
                patch.object(oz_replay.oz, "canonical_reference", return_value="canonical"), \
                patch.object(oz_replay.sdk30, "test_host", return_value=nullcontext()), \
                patch.object(oz_replay, "execute", side_effect=[["one"], SystemExit("failed"), [], ["one"]]) as run, \
                self.assertRaises(ExceptionGroup) as error:
            oz_replay.replay_registry(self.root, self.root / "v.soro", "sdk", None)
        self.assertEqual([c.args[1] for c in run.call_args_list],
                         ["native", oz_replay.oz.CANONICAL, "sdk30", "soro"])
        self.assertEqual([str(e) for e in error.exception.exceptions], ["failed", "sdk30 test inventory mismatch"])
        self.assertEqual(verify.call_count, 2)

    def test_overlapping_replay_cannot_replace_a_suite(self):
        def build(*cmd):
            if self.build.call_count == 1:
                with self.assertRaises(FileExistsError):
                    replay.main(["--run", "first", "stellar"])
                replay.main(["--run", "second", "stellar"])

        self.build.side_effect = build
        for tree in ("examples", "packages"):
            (self.root / tree).mkdir()
        second = self.record | dict(full=[80, 82])
        with patch.object(replay, "extract_archive"), \
                patch.object(replay, "inventory", return_value="coverage\n"), \
                patch.object(replay, "replay_suite", side_effect=[({}, [second]), ({}, [self.record])]):
            replay.main(["--run", "first", "stellar"])
        with self.assertRaises(FileExistsError):
            replay.main(["--run", "first", "stellar"])
        for run, size in (("first", 81), ("second", 80)):
            self.assertEqual(replay_sizes(self.root, run, "stellar")["increment"].full, [size, 82])
        self.assertEqual(self.build.call_count, 2)

    def test_interrupted_publication_leaves_no_readable_journal(self):
        path = replay_path(self.root, "current", "stellar")
        path.parent.mkdir(parents=True)
        with self.assertRaises(TypeError):
            replay.publish(path, "current", "stellar", "coverage\n", [self.record, object()])
        with self.assertRaises(FileNotFoundError):
            replay_sizes(self.root, "current", "stellar")

    def test_replay_rejects_another_run_suite_pin_or_inventory(self):
        path = replay_path(self.root, "current", "stellar")
        path.parent.mkdir(parents=True)
        replay.publish(path, "current", "stellar", "coverage\n", [self.record])
        header, row = path.read_text().splitlines()
        for field in ("run", "suite", "revision", "inventory"):
            changed = json.loads(header) | {field: "other"}
            path.write_text(json.dumps(changed) + "\n" + row + "\n")
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "wrong replay"):
                replay_sizes(self.root, "current", "stellar")

    def test_status_requires_explicit_run_and_rejects_legacy_log(self):
        for args in ([], ["target/replay.log"]):
            result = subprocess.run([sys.executable, ROOT / "conformance/status.py", *args],
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("Usage: python3 conformance/status.py", result.stderr)

    def test_replay_records(self):
        record = self.record
        line = json.dumps(record) + "\n"
        path = replay_path(self.root, "current", "stellar")
        path.parent.mkdir(parents=True)
        replay.publish(path, "current", "stellar", "coverage\n", [record])
        artifact = replay_sizes(self.root, "current", "stellar")["increment"]
        self.assertEqual((artifact.full, artifact.sha256), ([81, 82], ["a"*64, "b"*64]))
        header = path.read_text().splitlines(keepends=True)[0]
        for log in ("", line*2, line + json.dumps(record | dict(sequence=1)) + "\n",
                    line[:-1], "SIZE increment 81 82\n", line + " extra\n",
                    line.replace('"version": 1', '"version": 2'),
                    line.replace('"version": 1', '"version": 1, "version": 1'),
                    line.replace("a"*64, "b"*64),
                    line.replace("a"*64, "a"*63)):
            path.write_text(header + log)
            with self.assertRaises(ValueError):
                replay_sizes(self.root, "current", "stellar")


class Sizes(unittest.TestCase):
    def test_replay_reuses_cargos_cli_path_for_disposable_modules(self):
        cargo_executable.cache_clear()
        self.addCleanup(cargo_executable.cache_clear)
        directory = Path(self.enterContext(TemporaryDirectory()))
        executable = directory / "custom target/debug/soro"
        output = json.dumps({"executable": str(executable)}) + '\n{"reason":"build-finished"}\n'
        with patch("upstream.subprocess.check_output", return_value=output) as build, \
                patch("upstream.subprocess.run") as run:
            self.assertEqual(replay.soro_cli(), executable)
            src = directory / "fixture.soro"
            self.assertEqual(compile_module(src), src.with_suffix(".wasm"))
            self.assertEqual(run.call_args.args[0][0], executable)
            build.assert_called_once()
            self.assertIn("--locked", build.call_args.args[0])

    @patch("sizes.cargo_executable", return_value="wasm_sizes")
    @patch("sizes.subprocess.check_output")
    def test_size_helper_schema(self, output, executable):
        module = dict(full=8, core=8, custom=0, contractspecv0=0, sha256="a"*64)
        with TemporaryDirectory() as folder:
            a, b = (Path(folder) / name for name in ("a.wasm", "b.wasm"))
            for path in (a, b):
                path.write_bytes(b"\0asm\x01\0\0\0")
            reference = module | dict(sha256="b"*64)
            for version, change in ((2, {}), (True, {}), (1, dict(core=True)), (1, dict(custom=1)),
                                    (1, dict(contractspecv0=1)), (1, dict(contractspecv0=-1)),
                                    (1, dict(custom=-1, core=9, contractspecv0=-1)), (1, dict(extra=1))):
                output.return_value = json.dumps(dict(version=version, modules=[module | change, reference]))
                with self.subTest(change=change), self.assertRaises(ValueError):
                    measure("fixture", [a], b, ["a"*64, "b"*64])

    def test_real_artifact_and_same_length_drift(self):
        with TemporaryDirectory() as folder:
            soro = compile_module(ROOT / "examples/soroban-examples/counter/counter.soro", Path(folder) / "s.wasm")
            reference = Path(folder) / "r.wasm"
            original = soro.read_bytes()
            # A valid additional custom section: id, length, name length, name.
            reference.write_bytes(original + b"\0\2\1x")
            hashes = [sha256(p.read_bytes()).hexdigest() for p in (soro, reference)]
            full = [len(original), len(original) + 4]
            row = measure("counter", [soro], reference, hashes, full)
            self.assertEqual(row["core"][0], row["core"][1])
            self.assertEqual(row["custom"][1] - row["custom"][0], 4)
            self.assertGreater(row["contractspecv0"][0], 0)
            with self.assertRaisesRegex(SystemExit, "length mismatch"):
                measure("counter", [soro], reference, hashes, full[::-1])
            reference.write_bytes(original + b"\0\2\1y")
            with self.assertRaisesRegex(SystemExit, "digest mismatch"):
                measure("counter", [soro], reference, hashes, full)
            reference.write_bytes(original)
            with self.assertRaisesRegex(ValueError, "identical implementations"):
                measure("counter", [soro], reference, [hashes[0]] * 2)

    def test_independent_size_ceilings(self):
        with TemporaryDirectory() as folder:
            a, b = (Path(folder) / name for name in ("a.wasm", "b.wasm"))
            header = b"\0asm\x01\0\0\0"
            memory = b"\x05\x03\x01\0\x01"
            custom = b"\0\x05\x04name"
            for left, right, error in [
                (custom, b"", "full: Soro 15 > Rust 8"),
                (memory, custom, "core: Soro 13 > Rust 8"),
                (memory, b"", "full: Soro 13 > Rust 8.*core: Soro 13 > Rust 8"),
            ]:
                a.write_bytes(header + left)
                b.write_bytes(header + right)
                hashes = [sha256(p.read_bytes()).hexdigest() for p in (a, b)]
                row = measure("fixture", [a], b, hashes)
                self.assertEqual(row["sha256"], [[hashes[0]], hashes[1]])
                with self.assertRaisesRegex(ValueError, error):
                    check_limits({"fixture": row})

    def test_published_inventories(self):
        root = ROOT / "conformance"
        matched = {"blend/factory", "blend/pool", "blend/backstop"}
        for repo in REPOS:
            for line in (root / f"{repo}-tests.txt").read_text().splitlines():
                if not line.startswith(" "):
                    matched.add(line.split("\t")[0])
        stellar = {Path(case).name for case in STELLAR_MODULES}
        status, benchmarks = (json.loads((root / f"{name}.json").read_text())
                              for name in ("status", "benchmarks"))
        for data, inventory in ((status, matched), (benchmarks, stellar)):
            self.assertEqual(data["artifacts"].keys(), inventory)
            for case, row in data["artifacts"].items():
                for metric in ("full", "core"):
                    self.assertLessEqual(*row[metric], msg=f"{case} {metric}")
                for full, core, custom, spec in zip(*(row[k] for k in
                        ("full", "core", "custom", "contractspecv0")), strict=True):
                    self.assertEqual(full, core + custom, case)
                    self.assertGreaterEqual(core, 8)
                    self.assertTrue(0 <= spec <= custom)
        for key, field in (("modules", "full"), ("core", "core")):
            reduction = median((r-s)/r for s, r in (row[field] for row in status["artifacts"].values()))
            self.assertEqual(status["summary"][key], f"{reduction:.1%}")
