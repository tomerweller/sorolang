"""Regression checks for paired artifact identity and size inventories."""
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
import unittest

from sizes import build_tools, compile_module, measure, replay_sizes
from upstream import ROOT, REPOS, EXTRA_EXPORTS, STELLAR_MODULES


class Sizes(unittest.TestCase):
    def test_replay_records(self):
        record = f"SIZE increment 81 82 {'a'*64} {'b'*64}"
        self.assertEqual(replay_sizes(record)["increment"], ([81, 82], ["a"*64, "b"*64]))
        for log in (record + "\n" + record, record[:-1], "SIZE increment 81 82", record + " extra"):
            with self.assertRaises(SystemExit):
                replay_sizes(log)

    def test_real_artifact_and_same_length_drift(self):
        build_tools()
        with TemporaryDirectory(dir=ROOT / "target") as folder:
            soro = compile_module(ROOT / "examples/counter/counter.soro", Path(folder) / "s.wasm")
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
                if not line.startswith(" ") and not line.endswith("\tPENDING"):
                    matched.add(line.split("\t")[0])
        stellar = {Path(case).name for case in STELLAR_MODULES}
        for name, inventory, cohort in (("status", matched, matched - EXTRA_EXPORTS),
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
