"""Reference cache regressions. Run with python3 -m unittest discover -s conformance."""
from hashlib import sha256
from pathlib import Path
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import amm
import protocols
from upstream import artifact_stamp, cache_matches


class ReferenceCache(unittest.TestCase):
    def test_aquarius_pins_reject_restamped_substitution_and_changed_lock(self):
        with TemporaryDirectory() as tmp, patch.object(amm, "REFERENCE", Path(tmp)), \
                patch.object(amm, "ROOT", Path(tmp)), \
                patch.object(amm, "ensure_source", return_value=Path(tmp)), \
                patch.object(amm, "tool_stamp", return_value="current\n"), \
                patch.object(amm.subprocess, "run", return_value=CompletedProcess([], 0)), \
                patch.object(amm, "build_contracts") as rebuild, patch("builtins.print"):
            root = Path(tmp)
            lock = root / "Cargo.lock"
            lock.write_text('[[package]]\nname="soroban-sdk"\nversion="22.0.6"\nchecksum="test"\n')
            cases = [f"aquarius_{i}" for i in range(10)]
            conf = root / "conformance"
            conf.mkdir()
            (conf / "amm-tests.txt").write_text("".join(f"{c} example artifact\n" for c in cases))
            pins = conf / "aquarius-markers.txt"
            pins.write_text("".join(
                f"{c}\t{amm.PINS['aquarius'][1]}\t22.0.6\t{sha256(c.encode()).hexdigest()}\n"
                for c in cases))

            (conf / "aquarius-sdk30.txt").write_text("".join(
                f"{c}\t{sha256(('sdk30-' + c).encode()).hexdigest()}\n" for c in cases))

            def cache(case, data, filename="upstream.wasm"):
                wasm = root / "matched" / case / filename
                wasm.parent.mkdir(parents=True, exist_ok=True)
                wasm.write_bytes(data)
                wasm.with_suffix(".revision").write_text(artifact_stamp(f"current\n{case}\n", [wasm]))

            for case in cases:
                cache(case, case.encode())
                cache(case, ("sdk30-" + case).encode(), "reference.wasm")
            with patch.object(amm, "AQUARIUS_LOCK", sha256(lock.read_bytes()).hexdigest()):
                amm.build("aquarius")
                cache(cases[0], cases[1].encode())
                with self.assertRaisesRegex(SystemExit, "aquarius-markers"):
                    amm.build("aquarius")
                cache(cases[0], cases[0].encode())
                cache(cases[0], cases[0].encode(), "reference.wasm")
                with self.assertRaisesRegex(SystemExit, "aquarius-sdk30"):
                    amm.build("aquarius")
                cache(cases[0], ("sdk30-" + cases[0]).encode(), "reference.wasm")
                lock.write_text(lock.read_text() + "# changed dependency graph\n")
                with self.assertRaisesRegex(SystemExit, "Cargo.lock"):
                    amm.build("aquarius")
            rebuild.assert_not_called()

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
                patch.object(protocols, "ROOT", Path(tmp)), \
                patch.object(protocols, "REFLECTOR", {}) as original, \
                patch.object(protocols, "extract_archive"), \
                patch.object(protocols.sdk30, "test_host"), \
                patch.object(protocols, "ensure_source", return_value=Path(tmp)), \
                patch.object(protocols, "tool_stamp", return_value="current\n"), \
                patch.object(protocols.subprocess, "run") as run:
            release = Path(tmp) / "target/wasm32v1-none/release"
            release.mkdir(parents=True)
            sdk = Path(tmp) / "reflector-sdk30/target/wasm32v1-none/release"
            sdk.mkdir(parents=True)
            manifest = Path(tmp) / "conformance/reflector-sdk30.txt"
            manifest.parent.mkdir()
            pins = []
            outputs = []
            for case, _, artifact in protocols.inventory("reflector"):
                upstream = f"original {case}".encode()
                (release / f"{artifact}.wasm").write_bytes(upstream)
                original[case] = sha256(upstream).hexdigest()
                (sdk / f"{artifact}.wasm").write_bytes(case.encode())
                pins.append(f"{case}\t{sha256(case.encode()).hexdigest()}\n")
                outputs.append(Path(tmp) / "matched" / case / "reference.wasm")
            manifest.write_text("".join(pins))
            protocols.build("reflector")
            run.reset_mock()
            protocols.build("reflector")
            run.assert_not_called()
            a, b = outputs
            a.write_bytes(b.read_bytes())
            protocols.build("reflector")
            self.assertEqual(a.read_bytes(), b"reflector_pulse")
            self.assertNotEqual(a.read_bytes(), b.read_bytes())
            original_a = a.with_name("upstream.wasm")
            self.assertEqual(original_a.read_bytes(), b"original reflector_pulse")
            for path in (a, original_a):
                name = path.stem
                path.write_bytes(b.read_bytes())
                stamp = path.with_suffix(".revision")
                stamp.write_text(artifact_stamp(f"current\n{name}\nreflector_pulse\n", [path]))
                with self.assertRaisesRegex(SystemExit, f"unexpected {name}.wasm hashes"):
                    protocols.build("reflector")
                stamp.unlink()
                protocols.build("reflector")
