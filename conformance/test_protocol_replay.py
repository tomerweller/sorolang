"""Coverage and input checks for the pinned protocol SDK replays."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import protocol_replay as replay


class ProtocolReplay(unittest.TestCase):
    def test_cargo_targets_are_distinguished_by_source(self):
        tree = Path("/workspace")
        paths = ["contracts/tests/src/lib.rs", "contracts/tests/tests/lib.rs"]
        messages = [json.dumps(dict(target=dict(src_path=str(tree / path)), profile=dict(test=True),
                                    manifest_path=str(tree / "contracts/tests/Cargo.toml"),
                                    executable=f"binary-{i}")) for i, path in enumerate(paths)]
        with patch.object(replay.subprocess, "check_output", return_value="\n".join(messages)) as cargo:
            self.assertEqual(replay.test_binaries(tree, {}), {
                path: (f"binary-{i}", tree / "contracts/tests") for i, path in enumerate(paths)})
            cargo.return_value = "\n".join(messages * 2)
            with self.assertRaisesRegex(ValueError, "duplicate"):
                replay.test_binaries(tree, {})

    def test_pinned_inventory(self):
        for suite, counts in (("reflector", [34, 35, 64]), ("governor", [0, 0, 1, 2, 3, 18, 34, 78])):
            lines = (replay.ROOT / f"conformance/{suite}-replay.txt").read_text().splitlines()
            passed = {}
            for line in lines[1:]:
                if line.startswith("  "):
                    names.append(line[2:])
                else:
                    source, _ = line.split("\t")
                    names = passed[source] = []
            replay.check_inventory(suite, passed)
            self.assertEqual(sorted(map(len, passed.values())), counts)
            for names in passed.values():
                self.assertEqual(names, sorted(set(names)))

            first, second = [names for names in passed.values() if names][:2]
            first[0], second[0] = second[0], first[0]
            with self.assertRaises(ValueError):
                replay.check_inventory(suite, passed)
            first[0], second[0] = second[0], first[0]
            first[0] = "replacement"
            with self.assertRaises(ValueError):
                replay.check_inventory(suite, passed)
            with self.assertRaises(ValueError):
                replay.check_inventory(suite, {})

    def test_requires_complete_libtest_results(self):
        output = ("running 2 tests\ntest b - should panic ... ok\ntest a ... ok\n"
                  "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n")
        self.assertEqual(replay.passed_tests(output), ["b - should panic", "a"])
        for bad in (output.replace("b - should panic", "a"), output.replace("0 ignored", "1 ignored"),
                    output.replace("0 filtered", "1 filtered"), output.replace("2 passed", "1 passed"),
                    output + output, ""):
            with self.assertRaises(ValueError):
                replay.passed_tests(bad)

    def test_fresh_inputs_require_pinned_bytes_and_exact_cases(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        rows = replay.inventory("reflector")
        pins = {case: sha256(source.encode()).hexdigest() for case, source, _ in rows}
        self.enterContext(patch.object(replay, "soro_hashes", return_value=pins))
        compile_module = self.enterContext(patch.object(replay, "compile_module"))
        compile_module.side_effect = lambda src, out: out.write_bytes(
            str(src.relative_to(replay.ROOT / "examples")).encode())
        replay.compile_inputs("reflector", root / "fresh")
        self.assertEqual(compile_module.call_count, len(rows))
        with self.assertRaises(FileExistsError):
            replay.compile_inputs("reflector", root / "fresh")
        compile_module.side_effect = None
        with self.assertRaises(FileNotFoundError):
            replay.compile_inputs("reflector", root / "missing")
        compile_module.side_effect = lambda src, out: out.write_bytes(b"wrong")
        with self.assertRaisesRegex(ValueError, "differs"):
            replay.compile_inputs("reflector", root / "wrong")
        for cases in (rows[:-1], rows + rows[:1]):
            with patch.object(replay, "inventory", return_value=cases), self.assertRaisesRegex(
                    ValueError, "unexpected replay contracts"):
                replay.compile_inputs("reflector", root / "invalid")
