import json
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from oz_gate import inspect, oz_stock, read_seal


class RegistrySeal(unittest.TestCase):
    def test_registry_seal_requires_both_references_and_the_complete_inventory(self):
        roles = list(oz_stock.PINS.items())
        suite = "registry_stock_depths"
        seal = dict(version=1, suite=suite, roots=40, children=8, sha256=sha256(b"original").hexdigest(),
                    modules=roles, abi_matches=["0.1.0", "0.1.1"])
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / suite / "seal.json"
            path.parent.mkdir()
            path.write_text(json.dumps(seal))
            self.assertEqual(read_seal(path, suite), seal["sha256"])
            path.with_name("calls.jsonl").write_bytes(b"changed")
            with self.assertRaisesRegex(SystemExit, "journal seal"):
                inspect(Path(folder), suite, None)
            for edit in (dict(version=True), dict(suite="registry_ttl"), dict(roots=39),
                         dict(children=7), dict(modules=roles[::-1]), dict(abi_matches=["0.1.1"])):
                with self.subTest(edit=edit), self.assertRaises((ValueError, SystemExit)):
                    path.write_text(json.dumps(seal | edit))
                    read_seal(path, suite)
