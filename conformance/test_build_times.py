import unittest

from build_times import CASES, rename_export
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
