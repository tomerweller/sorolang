import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

import oz_gate


class RegistryStock(unittest.TestCase):
    def test_resealed_stock_journals_need_independent_review(self):
        suite = "registry_stock_depths"
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            (folder / suite).mkdir()
            path = folder / suite / "sdk30.jsonl"
            path.write_bytes(b"{}\n")
            path.with_suffix(".sha256").write_text(sha256(path.read_bytes()).hexdigest())
            with self.assertRaisesRegex(SystemExit, "unreviewed SDK30 stock journal"):
                list(oz_gate.timing_rows(folder, suite))
