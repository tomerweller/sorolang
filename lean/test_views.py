"""Negative replay tests for shared address and indexed role reads."""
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
            role = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                            "get_role_admin"], text=True)
            self.assertEqual(proof.count(role), 1)
            check(proof.replace(role, role.replace("1537920", "1537921")), "entry = reviewed")

            # Change the low payload bit of the threshold, then separately
            # replace the second vector word with a duplicate of the first.
            renew = bytes([16, 85, 66, 1, 66, 132, 128, 128, 128, 128, 240, 221, 11,
                           66, 132, 128, 128, 128, 128, 224, 238, 11, 16, 7, 26, 11,
                           66, 142, 230, 174, 185, 202, 209, 198, 233, 29])
            helper = bytes([65, 192, 2, 32, 0, 55, 3, 0, 65, 200, 2, 32, 1, 55, 3, 0])
            for needle, pos, mask, decoded in [(renew, 9, 16, "true"), (helper, 12, 1, "false")]:
                self.assertEqual(data.count(needle), 1)
                damaged = bytearray(data)
                damaged[data.index(needle) + pos] ^= mask
                self.assertEqual(views.metadata(damaged), views.metadata(data))
                altered = views.admin(soro, source, bytes(damaged), data)
                check(altered.split("def entry : Entry")[0] + f"""
def candidate := IndexedImage.decode wasm metadata
example : candidate.isSome = {decoded} := by decide +kernel
example : candidate.any IndexedImage.accepts = false := by decide +kernel
end AdminView
""")
