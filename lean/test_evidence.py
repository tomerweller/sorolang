"""Check that a reported claim is an axiom-audited Lean theorem."""
import subprocess
import unittest

from lean.evidence import Evidence


class ClaimAudit(unittest.TestCase):
    def test_each_evidence_slot_is_checked(self):
        declarations = """import Lean
theorem proved : True := True.intro
def definition : Nat := 1
axiom untrusted : False
theorem intermediate : False := untrusted
theorem dependent : True := False.elim intermediate
"""
        for claims, reason in [
            (("proved", "proved", "proved"), None),
            (("definition", "proved", "proved"), "not a theorem: definition"),
            (("proved", "missingClaim", "proved"), "missingClaim"),
            (("proved", "proved", "proved dependent"), "unexpected axiom untrusted in dependent"),
        ]:
            with self.subTest(claims=claims):
                audit = Evidence(str, *claims).audit()
                result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                                        input=declarations + audit, capture_output=True, text=True)
                if reason is None:
                    self.assertEqual(result.returncode, 0, result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(reason, result.stdout)
