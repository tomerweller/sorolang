"""Exercise unified verification with the proofs job's Certora Prover toolchain."""
import json
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest


class LockedContracts(unittest.TestCase):
    def test_locked_contracts(self):
        tallies = Path("examples/tallies/tallies.soro")
        sources = {
            lock.with_suffix("").with_suffix(".soro")
            for root in ("examples", "packages")
            for lock in Path(root).rglob("*.spec.lock")
        }
        for source in sorted(sources | {tallies}):
            with self.subTest(source=source):
                args = ["--deep", "--cases", "12"] if source == tallies else []
                print(f"Verifying {source}", flush=True)
                subprocess.run(["target/debug/soro", "verify", source, *args], check=True)


class VerificationFailures(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for suffix in (".soro", ".test.soro", ".spec.lock"):
            shutil.copy(Path("examples/tallies") / ("tallies" + suffix), self.root)

    def failure(self, **env):
        merged = {**os.environ, **env}
        for key, value in list(merged.items()):
            if value is None:
                merged.pop(key, None)
        result = subprocess.run(
            [Path("target/debug/soro").resolve(), "verify", "tallies.soro", "--cases", "4"],
            cwd=self.root, env=merged, capture_output=True, text=True,
        )
        self.assertNotEqual(result.returncode, 0, result)
        report = self.root / "target/verification/Tallies/report.json"
        data = json.loads(report.read_text())
        self.assertEqual(data["host"], "completed")
        for field in ("examples", "sequences", "generated_calls"):
            self.assertGreater(data["runs"][field], 0)
        self.assertIn("Certora: " + data["proof"], result.stdout)
        self.assertIn('specification lock: "' + data["spec_lock"] + '"', result.stdout)
        return data, result.stderr

    def test_missing_certora(self):
        data, error = self.failure(
            SORO_CERTORA_JAR=str(self.root / "missing-prover.jar"),
            PATH=str(self.root),
        )
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("certora-prover-8.22.0.jar", error)
        self.assertIn("--quick", error)

    def test_changed_lock(self):
        lock = self.root / "tallies.spec.lock"
        lock.write_text("stale\n")
        data, error = self.failure()
        self.assertEqual(data["proof"], "checked")
        self.assertEqual(data["spec_lock"], "changed")
        self.assertIn("-stale", error)
        self.assertEqual(lock.read_text(), "stale\n")

    def test_failed_proof_does_not_check_lock(self):
        source = self.root / "tallies.soro"
        text = source.read_text()
        source.write_text(
            text.rstrip().removesuffix("}")
            + "\n    spec { increment(user, value) { ensures result != 123456789 } }\n}\n"
        )
        (self.root / "tallies.spec.lock").write_text("stale\n")
        data, error = self.failure()
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("verification incomplete", error)


if __name__ == "__main__":
    unittest.main()
