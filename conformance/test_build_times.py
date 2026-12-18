import unittest

from build_times import rename_soro


SWAP = """contract Swap {
    pub fn swap(a: Address) {
        swap_helper(a)
    }
    spec {
        swap(a) {
            ensures authorized(a)
        }
        rule example(a: Address) {
            // call swap(a)
            call swap(a)
        }
    }
}
"""


class TimedEdits(unittest.TestCase):
    def test_only_export_and_its_proof_references_change(self):
        edited = rename_soro(SWAP, "swap", "swap00")
        self.assertEqual(edited.count("swap00("), 3)
        self.assertIn("// call swap(a)", edited)
        self.assertEqual(edited.replace("swap00(", "swap("), SWAP)

    def test_missing_or_duplicate_targets_fail(self):
        for target in ("    pub fn swap(", "        swap(", "            call swap("):
            for replacement in ("", target + "\n" + target):
                with self.subTest(target=target, replacement=replacement), self.assertRaises(ValueError):
                    rename_soro(SWAP.replace(target, replacement), "swap", "swap01")

    def test_plain_export(self):
        text = "    pub fn increment() -> u32 {\n"
        self.assertEqual(rename_soro(text, "increment", "increment11"),
                         "    pub fn increment11() -> u32 {\n")
