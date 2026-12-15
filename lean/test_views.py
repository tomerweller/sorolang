"""Negative replay tests for the shared optional-address proof."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from lean import views


class ViewReplay(unittest.TestCase):
    def test_source_key_and_absent_branch(self):
        soro = os.environ.get("SORO", "target/debug/soro")
        source = Path("examples/openzeppelin/rwa/compliance_max_balance.soro")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env = views.prepare(soro, root)
            artifact = root / "original.wasm"
            subprocess.run([soro, "build", source, "--out", artifact], check=True)
            data = artifact.read_bytes()

            def check(proof, expected=None):
                result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                                        input=proof, env=env, text=True, capture_output=True)
                if expected is None:
                    self.assertEqual(result.returncode, 0, result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(expected, result.stdout)

            proof = views.admin(soro, source, data, data)
            check(proof)
            entry = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                             "get_admin"], text=True)
            self.assertEqual(proof.count(entry), 1)
            check(proof.replace(entry, entry.replace("#Admin", "#Other")), "entry = reviewed")

            # Replace only the absent result (void -> false), leaving the
            # export index, imports, sibling functions and metadata intact.
            end = bytes([66, 205, 0, 82, 4, 64, 0, 11, 32, 0, 5, 66, 2, 11, 11])
            self.assertEqual(data.count(end), 1)
            changed = data.replace(end, end[:-3] + bytes([0, 11, 11]))
            self.assertEqual(views.metadata(changed), views.metadata(data))
            altered = views.admin(soro, source, changed, data)
            check(altered.split("theorem image")[0] + """
example : leaf.isSome = true := by decide +kernel
example : leaf.any (matchesLeaf links key 2) = false := by decide +kernel
end AdminView
""")
