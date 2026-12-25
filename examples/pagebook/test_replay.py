import json
from pathlib import Path
import tempfile
import unittest

from replay import traces


class UpstreamObservations(unittest.TestCase):
    def test_parallel_tests_keep_separate_call_order(self):
        row = dict(version=1, case="a", ordinal=0, method="bid", digest="1" * 64, metrics=[1] * 16)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "calls.jsonl"
            def read(*calls):
                path.write_text("".join(json.dumps(c) + "\n" for c in calls))
                return traces(path)

            result = read(row, dict(row, case="b"), dict(row, ordinal=1))
            self.assertEqual([len(result[k]) for k in ("a", "b")], [2, 1])
            for edit in (dict(version=2), dict(ordinal=1), dict(metrics=[1] * 15),
                         dict(metrics=[True] * 16), dict(digest="abc"), dict(method="")):
                with self.subTest(edit=edit), self.assertRaises(ValueError):
                    read(row | edit)
            with self.assertRaises(ValueError):
                read(row, row)
