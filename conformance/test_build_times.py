import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build_times import CASES, SNAPSHOT, checked_timings, rename_export, source_revision
from upstream import ROOT, matched_sources


SWAP = """contract Swap {
    pub fn swap(a: Address) {
        swap_helper(a)
    }
    // pub fn swap(a: Address)
    pub fn swap_helper(a: Address) {}
}
"""


class TimedEdits(unittest.TestCase):
    def test_reports_bind_timings_to_the_measured_artifacts_and_samples(self):
        artifacts = json.loads(SNAPSHOT.with_name("status.json").read_text())["artifacts"]
        data = checked_timings(artifacts)
        with patch.dict(artifacts["increment"], sha256=[["f" * 64], "e" * 64]), \
                self.assertRaisesRegex(ValueError, "Stale Stellar.*increment"):
            checked_timings(artifacts)
        with patch("build_times.SNAPSHOT") as path:
            for key, value in (("speedup", "10000×"), ("soroRevision", "HEAD"), ("stellarRevision", "bad")):
                path.read_text.return_value = json.dumps(data | {key: value})
                with self.subTest(key=key), self.assertRaises(ValueError):
                    checked_timings(artifacts)
            data["cases"]["increment"]["ns"][0][0] = True
            path.read_text.return_value = json.dumps(data)
            with self.assertRaisesRegex(ValueError, "incomplete build timings"):
                checked_timings(artifacts)

    def test_timing_revision_allows_reports_but_requires_committed_inputs(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        self.enterContext(patch("build_times.ROOT", root))
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

        git("init", "-q")
        (root / "conformance").mkdir()
        report = root / "conformance/RESULTS.md"
        report.touch()
        (root / "src").mkdir()
        source = root / "src/main.rs"
        source.touch()
        git("add", ".")
        git("-c", "user.name=Tester", "-c", "user.email=test@example.org",
            "commit", "--no-gpg-sign", "-qm", "baseline")
        report.write_text("updated")
        self.assertEqual(source_revision(), git("rev-parse", "HEAD"))
        source.write_text("fn main() {}")
        with self.assertRaisesRegex(SystemExit, "src/main.rs"):
            source_revision()
        git("add", "src")
        with self.assertRaisesRegex(SystemExit, "src/main.rs"):
            source_revision()

    def test_only_the_export_changes(self):
        self.assertEqual(rename_export(SWAP, "swap", "swap00"), SWAP.replace("swap(", "swap00(", 1))

    def test_missing_or_duplicate_targets_fail(self):
        for text in ("// pub fn swap()", SWAP + SWAP):
            with self.assertRaises(ValueError):
                rename_export(text, "swap", "swap01")

    def test_timed_sources(self):
        paths = dict(matched_sources("stellar"))
        for case, method in CASES.items():
            with self.subTest(case=case):
                text = (ROOT / "examples" / paths[case]).read_text()
                self.assertIn(f"pub fn {method}00(", rename_export(text, method, method + "00"))
