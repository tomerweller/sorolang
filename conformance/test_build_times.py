from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from build_times import CASES, rename_export, source_revision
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
