"""Reference cache regressions. Run with python3 -m unittest discover -s conformance."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import protocols
from upstream import artifact_stamp, cache_matches


class ReferenceCache(unittest.TestCase):
    def test_interrupted_suite_rebuild(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            stamp = root / ".stamp"
            outputs = [root / "a.wasm", root / "b.wasm"]
            for path in outputs:
                path.write_bytes(path.name.encode())
            stamp.write_text(artifact_stamp("old\n", outputs))
            self.assertTrue(cache_matches(stamp, "old\n", outputs))
            self.assertFalse(cache_matches(stamp, "new\n", outputs))
            # An interrupted build replaced only one module. Even switching
            # back to the old pin must not reuse that mixed suite.
            outputs[1].write_bytes(outputs[0].read_bytes())
            self.assertFalse(cache_matches(stamp, "old\n", outputs))
            outputs[1].unlink()
            self.assertFalse(cache_matches(stamp, "old\n", outputs))

    def test_swapped_protocol_artifacts(self):
        with TemporaryDirectory() as tmp, patch.object(protocols, "REF", Path(tmp)), \
                patch.object(protocols, "ensure_source", return_value=Path(tmp)), \
                patch.object(protocols, "tool_stamp", return_value="current\n"), \
                patch.object(protocols.subprocess, "run") as run:
            release = Path(tmp) / "target/wasm32v1-none/release"
            release.mkdir(parents=True)
            outputs = []
            for case, _, artifact in protocols.inventory("reflector"):
                (release / f"{artifact}.wasm").write_bytes(case.encode())
                outputs.append(Path(tmp) / "matched" / case / "reference.wasm")
            protocols.build("reflector")
            run.reset_mock()
            protocols.build("reflector")
            run.assert_not_called()
            a, b = outputs
            a.write_bytes(b.read_bytes())
            protocols.build("reflector")
            self.assertEqual(a.read_bytes(), b"reflector_pulse")
            self.assertNotEqual(a.read_bytes(), b.read_bytes())
