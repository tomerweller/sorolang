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
            # A rank of zero is encoded as 4, not the missing value 2.
            # Check the source key independently of both vector layouts.
            rank = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                            "has_role"], text=True)
            self.assertEqual(proof.count(rank), 1)
            wrong = rank.replace('["account","role"],1537920', '["role","account"],1537920')
            self.assertNotEqual(rank, wrong)
            check(f"""import CheckedRank
example : {wrong} ≠ CheckedRank.reviewed := by decide +kernel
example : CheckedRank.encode (some 0) = 4 := by decide +kernel
example : CheckedRank.checked (m := Option) none none = some none := rfl
example : CheckedRank.checked (m := Option) none (some (-1)) = none := rfl
example : CheckedRank.checked (m := Option) none (some (2^32)) = none := rfl
""")

            def reject_image(original, needle, pos, new, decoded, image="RankImage"):
                self.assertEqual(original.count(needle), 1)
                damaged = bytearray(original)
                offset = original.index(needle) + pos
                self.assertNotEqual(damaged[offset], new)
                if isinstance(new, bytes):
                    damaged[offset:offset + len(new)] = new
                else:
                    damaged[offset] = new
                spec = views.metadata(original)
                self.assertEqual(views.metadata(damaged), spec)
                check(f"""import {image}
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def candidate := {image}.decode {list(damaged)} {list(spec)}
example : candidate.isSome = {decoded} := by decide +kernel
example : candidate.any {image}.accepts = false := by decide +kernel
""")

            triple = bytes([65, 208, 2, 32, 0, 55, 3, 0, 65, 216, 2, 32, 1, 55, 3, 0,
                            65, 224, 2, 32, 2, 55, 3, 0])
            reject_image(data, triple, 20, 1, "false")
            missing = bytes([34, 4, 167, 65, 4, 71, 4, 64, 0, 11, 32, 4, 5, 66, 2, 11, 11])
            reject_image(data, missing, 14, 4, "true")
            inline = root / "inline.wasm"
            subprocess.run([soro, "build", "examples/openzeppelin/confidential/allowlist_policy.soro",
                            "--out", inline], check=True)
            pushes = bytes([66, 142, 212, 177, 186, 135, 183, 206, 0, 16, 3, 32, 0, 16, 3,
                            32, 1, 16, 3, 34, 3])
            reject_image(inline.read_bytes(), pushes, 16, 0, "true")

            count = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                             "get_role_member_count"], text=True)
            self.assertEqual(proof.count(count), 1)
            changed = count.replace("⟩,0⟩", "⟩,1⟩")
            self.assertNotEqual(count, changed)
            check(f"""import CheckedCount
example : {changed} ≠ CheckedCount.reviewed := by decide +kernel
""")
            # Change the data without touching the caller, then redirect
            # only the initial symbol pointer, then return void on absence.
            reject_image(data, b"RoleAccountsCount", 16, ord("s"), "true", "CountImage")
            address = bytes([66, 132, 128, 128, 128, 208, 16, 66, 132, 128, 128,
                             128, 144, 2, 16, 3, 32, 0, 16, 85, 34, 2])
            reject_image(data, address, 5, 224, "true", "CountImage")
            zero = missing[:-3] + bytes([4, 11, 11])
            reject_image(data, zero, 14, 2, "true", "CountImage")

            # For groups the logical location uses a '#' prefix, but
            # only the unprefixed symbol belongs in the WASM key.
            groups = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                              "get_existing_roles"], text=True)
            self.assertEqual(proof.count(groups), 1)
            wrong = groups.replace("#ExistingRoles", "ExistingRoles")
            self.assertNotEqual(groups, wrong)
            check(f"""import CheckedGroups
example : {wrong} ≠ CheckedGroups.reviewed := by decide +kernel
""")
            reject_image(data, b"ExistingRoles", 0, ord("e"), "true", "GroupImage")
            empty = bytes([34, 2, 66, 255, 1, 131, 66, 203, 0, 82, 4, 64, 0, 11,
                           32, 2, 5, 16, 9, 11, 11])
            reject_image(data, empty, 17, bytes([66, 2]), "true", "GroupImage")
            reject_image(data, empty, 7, 205, "true", "GroupImage")

            # Relocate both stores and the vector import together. The
            # helper remains valid, but now overwrites the symbol at 133.
            original = bytes([65, 192, 2, 32, 0, 55, 3, 0, 65, 200, 2, 32, 1, 55, 3, 0,
                              66, 132, 128, 128, 128, 128, 40])
            self.assertEqual(data.count(original), 1)
            overlap = bytearray(original)
            overlap[1:3] = bytes([136, 1])
            overlap[9:11] = bytes([144, 1])
            overlap[-1] = 17
            damaged = data.replace(original, overlap)
            self.assertEqual(views.metadata(damaged), views.metadata(data))
            check(f"""import CountImage
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
def img := CountImage.decode {list(damaged)} {list(views.metadata(data))}
example : (img.map fun i => (i.ptr, i.helper.ptr,
    CheckedCount.bytes (CountImage.initial i) i.ptr 17 == CheckedCount.literal,
    CountImage.accepts i)) = some (133, 136, true, false) := by decide +kernel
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
