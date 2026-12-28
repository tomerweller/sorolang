"""Offline selector regressions against the retained reference pair."""
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import oz_upgrade as oz
from replay import CASES, PINS
from upstream import source_tree


class Registry(unittest.TestCase):
    def test_exact_release_inventory(self):
        old = dict(vers=oz.HISTORICAL, cksum=oz.OLD, yanked=True)
        new = dict(vers=oz.CANONICAL, cksum=oz.NEW, yanked=False)
        oz.verify_registry([new, old])
        for entries in ([new], [old], [old, new, old], [old, new, dict(new, vers="0.1.2")],
                        [dict(old, yanked=False), new], [old, dict(new, yanked=True)],
                        [dict(old, cksum=oz.NEW), new], [old, dict(new, cksum=oz.OLD)]):
            with self.subTest(entries=entries), self.assertRaisesRegex(SystemExit, "review registry"):
                oz.verify_registry(entries)


class Selector(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir="target", prefix="oz-selector-")
        self.addCleanup(temp.cleanup)
        scratch = Path(temp.name).resolve()
        # Use the retained bytes without ever writing in the evidence tree.
        for path in [*oz.destinations().values(), oz.MATCHED / "provenance.json"]:
            copy = scratch / path.relative_to(oz.MATCHED)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, copy)
        self.enterContext(patch.object(oz, "MATCHED", scratch))
        self.enterContext(patch("builtins.print"))
        self.canonical = oz.destinations()[oz.CANONICAL]
        self.history = oz.destinations()[oz.HISTORICAL]
        self.meta = scratch / "provenance.json"

    def select(self):
        return oz.select_registry("examples/confidential/verifier",
                                  "openzeppelin/confidential/verifier",
                                  "ConfidentialVerifierContract",
                                  "confidential_verifier_example.wasm", PINS["oz"][1])

    def test_exact_case_only(self):
        self.assertEqual(self.select(), self.canonical)
        for case, name, symbol in CASES["oz"]:
            if case == oz.CASE:
                self.assertEqual((case, name, symbol), oz.REGISTRY[:3])
                continue
            self.assertIsNone(oz.select_registry(case, name, symbol, "other.wasm", oz.OZ))
        identity = (*oz.REGISTRY, oz.OZ)
        for i in range(len(identity)):
            changed = list(identity)
            changed[i] += "-other"
            with self.subTest(field=i), self.assertRaisesRegex(SystemExit, "identity"):
                oz.select_registry(*changed)

    def test_no_historical_fallback_or_restamping(self):
        original = self.canonical.read_bytes()
        self.canonical.unlink()
        with self.assertRaisesRegex(SystemExit, "missing"):
            self.select()
        self.canonical.write_bytes(self.history.read_bytes())
        with self.assertRaisesRegex(SystemExit, "0.1.1 reference mismatch"):
            self.select()
        self.history.write_bytes(original)
        with self.assertRaisesRegex(SystemExit, "reference mismatch"):
            self.select()
        data = json.loads(self.meta.read_bytes())
        pins = data["wasm_sha256"]
        pins[oz.CANONICAL], pins[oz.HISTORICAL] = pins[oz.HISTORICAL], pins[oz.CANONICAL]
        self.meta.write_text(json.dumps(data, indent=2) + "\n")
        with self.assertRaisesRegex(SystemExit, "provenance"):
            self.select()

    def test_missing_historical_or_linked_copy(self):
        saved = self.history.rename(oz.MATCHED / "saved.wasm")
        with self.assertRaisesRegex(SystemExit, "missing"):
            self.select()
        self.history.symlink_to(saved)
        with self.assertRaisesRegex(SystemExit, "linked"):
            self.select()

    def test_repair_stale_cache_only_from_verified_outputs(self):
        repo = source_tree("oz")
        self.history.write_bytes(b"truncated")
        self.meta.write_bytes(b"old metadata")
        unchanged = self.canonical.stat().st_mtime_ns
        with patch.dict(oz.WASM, {oz.CANONICAL: "0" * 64}), \
                self.assertRaisesRegex(SystemExit, "WASM mismatch"):
            oz.adopt(repo, oz.OUT)
        self.assertEqual(self.history.read_bytes(), b"truncated")
        self.assertEqual(self.meta.read_bytes(), b"old metadata")
        oz.adopt(repo, oz.OUT)
        self.assertEqual(self.select(), self.canonical)
        self.assertEqual(self.canonical.stat().st_mtime_ns, unchanged)

    def test_repair_rejects_linked_destinations_before_publishing(self):
        self.history.write_bytes(b"truncated")
        saved = self.meta.rename(oz.MATCHED / "saved")
        self.meta.symlink_to(saved)
        with self.assertRaisesRegex(SystemExit, "linked"):
            oz.adopt(source_tree("oz"), oz.OUT)
        self.assertTrue(self.meta.is_symlink())
        self.assertEqual(self.history.read_bytes(), b"truncated")

    def test_ambiguous_or_missing_provenance(self):
        metadata = self.meta.read_text()
        self.meta.write_text(metadata.replace("{", '{"canonical":"0.1.0",', 1))
        with self.assertRaisesRegex(SystemExit, "provenance"):
            self.select()
        self.meta.unlink()
        with self.assertRaisesRegex(SystemExit, "missing"):
            self.select()

    def test_changed_lock_or_patch_with_correct_wasms(self):
        scratch = oz.MATCHED / "retained"
        for version in oz.WASM:
            root = scratch / version
            (root / "wasm").mkdir(parents=True)
            for name in ("Cargo.lock", f"wasm/{oz.REGISTRY[3]}"):
                shutil.copyfile(oz.OUT / version / name, root / name)
        lock = scratch / oz.CANONICAL / "Cargo.lock"
        original = lock.read_bytes()
        with patch.object(oz, "OUT", scratch):
            lock.write_bytes(original + b"\n")
            with self.assertRaisesRegex(SystemExit, "retained build mismatch"):
                self.select()
            lock.write_bytes(original)
            (scratch / "upgrade.patch").write_text("different change\n")
            with self.assertRaisesRegex(SystemExit, "wrong patch"):
                self.select()


if __name__ == "__main__":
    unittest.main()
