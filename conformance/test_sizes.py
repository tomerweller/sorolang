"""Regression checks for paired artifact identity and size inventories."""
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay
from sizes import build_tools, compile_module, measure, replay_sizes
from upstream import ROOT, REPOS, STELLAR_MODULES


class Sizes(unittest.TestCase):
    def test_replay_invalidates_selected_suites_before_build(self):
        with TemporaryDirectory() as folder, patch.object(replay, "ROOT", Path(folder)), \
                patch.object(replay, "OUT", Path(folder) / "target/reference"), \
                patch.object(replay, "run", side_effect=RuntimeError("build failed")):
            paths = {key: Path(folder) / f"target/replay-{key}.jsonl" for key in REPOS}
            (Path(folder) / "target").mkdir()
            for args in ([], ["oz", "stellar"], ["stellar", "--rebuild-reference"]):
                for path in paths.values():
                    path.write_text("stale\n")
                with self.assertRaisesRegex(RuntimeError, "build failed"):
                    replay.main(args)
                for key, path in paths.items():
                    self.assertEqual(path.exists(), key not in (args or REPOS))

    def test_status_rejects_legacy_log(self):
        result = subprocess.run([sys.executable, ROOT / "conformance/status.py", "target/replay.log"],
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Usage: python3 conformance/status.py", result.stderr)

    def test_replay_records(self):
        record = dict(version=1, sequence=0, case="increment", full=[81, 82], sha256=["a"*64, "b"*64])
        line = json.dumps(record) + "\n"
        with TemporaryDirectory() as folder:
            path = Path(folder) / "replay.jsonl"
            path.write_text(line)
            artifact = replay_sizes(path)["increment"]
            self.assertEqual((artifact.full, artifact.sha256), ([81, 82], ["a"*64, "b"*64]))
            for log in ("", line*2, line + json.dumps(record | dict(sequence=1)) + "\n",
                        line[:-1], "SIZE increment 81 82\n", line + " extra\n",
                        line.replace('"version": 1', '"version": 2'),
                        line.replace('"version": 1', '"version": 1, "version": 1'),
                        line.replace("a"*64, "a"*63)):
                path.write_text(log)
                with self.assertRaises(ValueError):
                    replay_sizes(path)

    @patch("sizes.subprocess.check_output")
    def test_size_helper_schema(self, output):
        module = dict(full=8, core=8, custom=0, contractspecv0=0, sha256="a"*64)
        with TemporaryDirectory() as folder:
            a, b = (Path(folder) / name for name in ("a.wasm", "b.wasm"))
            for path in (a, b):
                path.write_bytes(b"\0asm\x01\0\0\0")
            for version, change in ((2, {}), (True, {}), (1, dict(core=True)), (1, dict(custom=1)),
                                    (1, dict(contractspecv0=1)), (1, dict(extra=1))):
                output.return_value = json.dumps(dict(version=version, modules=[module | change, module]))
                with self.assertRaises(ValueError):
                    measure("fixture", [a], b, ["a"*64]*2)

    def test_real_artifact_and_same_length_drift(self):
        build_tools()
        with TemporaryDirectory(dir=ROOT / "target") as folder:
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

    def test_independent_size_ceilings(self):
        build_tools()
        with TemporaryDirectory(dir=ROOT / "target") as folder:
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
                with self.assertRaisesRegex(SystemExit, error):
                    measure("fixture", [a], b, hashes)

    def test_published_inventories(self):
        root = ROOT / "conformance"
        matched = {"blend/factory", "blend/pool", "blend/backstop"}
        for repo in REPOS:
            for line in (root / f"{repo}-tests.txt").read_text().splitlines():
                if not line.startswith(" "):
                    matched.add(line.split("\t")[0])
        stellar = {Path(case).name for case in STELLAR_MODULES}
        for name, inventory, cohort in (("status", matched, matched),
                                        ("benchmarks", stellar, stellar)):
            data = json.loads((root / f"{name}.json").read_text())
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
                pairs = {case: data["artifacts"][case][field] for case in cohort}
                self.assertEqual(data[key], pairs)
                reduction = median((r-s)/r for s, r in pairs.values())
                self.assertEqual(data["summary"][key], f"{reduction:.1%}")
