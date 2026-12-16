"""Exercise unified verification with the proofs job's Certora Prover toolchain."""
import json
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import time
import unittest


EXPECTED_COVERAGE = {
    "examples/counter/counter.soro": ("Counter", "partial", 5, 6),
    "examples/mint_lock/mint_lock.soro": ("MintLock", "partial", 6, 7),
    "examples/openzeppelin/fungible_pausable/fungible_pausable.soro": ("PausableToken", "partial", 50, 69),
    "examples/single_offer/single_offer.soro": ("SingleOffer", "partial", 8, 6),
    "examples/swap/swap.soro": ("Swap", "partial", 4, 7),
    "examples/tallies/tallies.soro": ("Tallies", "partial", 8, 11),
    "examples/upgrade/old_contract.soro": ("Old", "partial", 6, 4),
}
# Contract: (SUCCESS including native satisfy, FAIL for deliberate reachability violations).
EXPECTED_OUTCOMES = {
    "Counter": (3, 2),
    "MintLock": (3, 3),
    "PausableToken": (36, 14),
    "SingleOffer": (4, 4),
    "Swap": (3, 1),
    "Tallies": (5, 3),
    "Old": (3, 3),
}

# Pin identities independently of the rule generator. A different successful
# rule must not compensate for an omitted entry, policy or invariant step.
POSTCONDITIONS = {
    "Counter": ["increment"],
    "MintLock": ["__constructor", "admin", "set_admin"],
    "PausableToken": [
        "approve", "balance", "burn", "burn_from", "mint", "pause", "paused",
        "total_supply", "transfer", "transfer_from", "unpause",
    ],
    "SingleOffer": ["create", "trade", "updt_price", "withdraw"],
    "Swap": ["swap"],
    "Tallies": ["increment", "total"],
    "Old": ["__constructor", "upgrade", "version"],
}
INVARIANT_STEPS = {
    "Counter": ["increment"],
    "Tallies": ["increment", "total"],
    "PausableToken": [
        "allowance", "approve", "balance", "burn", "burn_from", "decimals",
        "mint", "name", "pause", "paused", "symbol", "total_supply",
        "transfer", "transfer_from", "unpause",
    ],
}


def expected_rules(contract):
    rules = {}
    for method in POSTCONDITIONS[contract]:
        rules[f"__certora_method_{method}"] = "SUCCESS"
        rules[f"__certora_reach_{method}"] = "FAIL"
    if contract == "Swap":
        rules["__certora_rule_positive_refunds"] = "SUCCESS"
        rules["__certora_witness_positive_refunds"] = "SUCCESS"
    if contract in INVARIANT_STEPS:
        rules["__certora_inv_0_init"] = "SUCCESS"
        rules["__certora_inv_0_sat"] = "FAIL"
        for method in INVARIANT_STEPS[contract]:
            rules[f"__certora_inv_0_{method}"] = "SUCCESS"
    if contract == "PausableToken":
        rules["__certora_inv_0_init_reach"] = "FAIL"
        rules["__certora_policy_sat_paused_neg"] = "FAIL"
        for method in [
            "_token_burn_from_untracked", "_token_burn_untracked",
            "_token_increase_supply", "_token_issue", "_token_issue_untracked",
            "burn", "burn_from", "transfer", "transfer_from",
        ]:
            rules[f"__certora_policy_0_{method}"] = "SUCCESS"
    return rules


class LockedContracts(unittest.TestCase):
    def test_pausable(self):
        self.check_contracts(pausable=True)

    def test_other(self):
        self.check_contracts(pausable=False)

    def check_contracts(self, *, pausable):
        tallies = Path("examples/tallies/tallies.soro")
        sources = {
            lock.with_suffix("").with_suffix(".soro")
            for root in ("examples", "packages")
            for lock in Path(root).rglob("*.spec.lock")
        }
        self.assertEqual({str(s) for s in sources}, set(EXPECTED_COVERAGE))
        for source in sorted(sources):
            contract, want_proof, want_rules, want_proven = EXPECTED_COVERAGE[str(source)]
            if (contract == "PausableToken") != pausable:
                continue
            with self.subTest(source=source):
                args = ["--deep", "--cases", "12"] if source == tallies else []
                print(f"Verifying {source}", flush=True)
                start = time.monotonic()
                try:
                    subprocess.run(["target/debug/soro", "verify", source, *args], check=True)
                finally:
                    print(f"{contract}: {time.monotonic() - start:.1f}s", flush=True)
                report = json.loads(
                    (Path("target/verification") / contract / "report.json").read_text()
                )
                self.assertEqual(report["proof"], want_proof)
                self.assertEqual(report["spec_lock"], "matched")
                self.assertEqual(
                    report["certora"]["release_sha256"], report["compiled_sha256"]
                )
                self.assertEqual(len(report["certora"]["rules"]), want_rules)
                self.assertDictEqual(report["certora"]["rules"], expected_rules(contract))
                self.assertRegex(report["certora"]["instrumented_sha256"], r"^[0-9a-f]{64}$")
                entries = report["certora"]["entries"]
                self.assertTrue(entries)
                for name, entry in entries.items():
                    if entry["postconditions"]:
                        self.assertIn("__certora_reach_" + name, entry["witnesses"])
                        self.assertEqual(entry["postconditions"], ["__certora_method_" + name])
                        self.assertEqual(report["certora"]["rules"]["__certora_reach_" + name], "FAIL")
                    else:
                        self.assertTrue(any(s["method"] == name for s in report["certora"]["skipped"]))
                proven = sum(1 for row in report["claims"] if row["proof"] == "checked")
                self.assertEqual(proven, want_proven)
                # Native satisfy succeeds; deliberate false assertions must fail.
                outcomes = list(report["certora"]["rules"].values())
                self.assertEqual(
                    (outcomes.count("SUCCESS"), outcomes.count("FAIL")),
                    EXPECTED_OUTCOMES[contract],
                )
                skipped = [s["claim"] for s in report["certora"]["skipped"]]
                self.assertTrue(skipped)
                for row in report["claims"]:
                    # Named policy error identity is never credited to Certora.
                    if row["scope"] == "policy" and " else " in row["claim"]:
                        self.assertEqual(
                            row["proof"],
                            "checked" if row["claim"].endswith(" else trap") else "unmodeled",
                            row,
                        )
                if contract == "SingleOffer":
                    self.assertEqual(
                        sorted((row["method"], row["claim"], row["proof"], row["host"])
                               for row in report["claims"] if "authorized(" in row["claim"]),
                        [
                            ("create", "ensures authorized(seller)", "checked", "tested"),
                            ("trade", "ensures authorized(buyer)", "checked", "tested"),
                            ("updt_price", "ensures authorized(old(current.seller))", "checked", "tested"),
                            ("withdraw", "ensures authorized(old(current.seller))", "checked", "tested"),
                        ],
                    )
                if contract == "Swap":
                    unmodeled = [
                        "ensures authorized(a) for (token_a, token_b, amount_a, min_b_for_a)",
                        "ensures authorized(b) for (token_b, token_a, amount_b, min_a_for_b)",
                        "ensures auth_count() == 2",
                        "ensures event_count() == 0",
                    ]
                    self.assertCountEqual(skipped, unmodeled)
                    self.assertCountEqual(
                        [row["claim"] for row in report["claims"]
                         if row["method"] == "swap" and row["proof"] == "unmodeled"],
                        unmodeled,
                    )
                if contract == "PausableToken":
                    invariant, = [r for r in report["claims"] if r["scope"] == "invariant"]
                    self.assertEqual(invariant["proof"], "partial")
                    self.assertIn("closure", invariant["proof_note"])
                    policies = [r for r in report["claims"] if r["scope"] == "policy"]
                    self.assertEqual(
                        sorted(r["proof"] for r in policies),
                        ["checked"] * 9 + ["unmodeled"] * 9,
                    )


class VerificationFailures(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for suffix in (".soro", ".test.soro", ".spec.lock"):
            shutil.copy(Path("examples/tallies") / ("tallies" + suffix), self.root)

    def failure(self, **env):
        merged = {**os.environ, **env}
        for key, value in list(merged.items()):
            if value is None:
                merged.pop(key, None)
        result = subprocess.run(
            [Path("target/debug/soro").resolve(), "verify", "tallies.soro", "--cases", "4"],
            cwd=self.root, env=merged, capture_output=True, text=True,
        )
        self.assertNotEqual(result.returncode, 0, result)
        report = self.root / "target/verification/Tallies/report.json"
        data = json.loads(report.read_text())
        self.assertEqual(data["host"], "completed")
        for field in ("examples", "sequences", "generated_calls"):
            self.assertGreater(data["runs"][field], 0)
        self.assertIn("Certora: " + data["proof"], result.stdout)
        self.assertIn('specification lock: "' + data["spec_lock"] + '"', result.stdout)
        return data, result.stderr

    def test_missing_certora(self):
        data, error = self.failure(
            SORO_CERTORA_JAR=str(self.root / "missing-prover.jar"),
            PATH=str(self.root),
        )
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("certora-prover-8.22.0.jar", error)
        self.assertIn("--quick", error)

    def test_changed_lock(self):
        lock = self.root / "tallies.spec.lock"
        lock.write_text("stale\n")
        data, error = self.failure(TMPDIR=".")
        self.assertEqual(data["proof"], "partial")
        self.assertEqual(data["spec_lock"], "changed")
        self.assertIn("-stale", error)
        self.assertEqual(lock.read_text(), "stale\n")

    @unittest.skipUnless(os.name == "posix", "POSIX subprocess fixture")
    def test_hung_prover_cannot_reach_lock_check(self):
        java = self.root / "java"
        java.write_text("#!/bin/sh\necho started\nexec sleep 60\n")
        java.chmod(0o700)
        data, error = self.failure(
            PATH=f"{self.root}:{os.environ['PATH']}", TMPDIR=".",
            SORO_CERTORA_WALL_SECS="1", SORO_KEEP_CERTORA="1",
        )
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("exceeded 1s wall time", error)
        run, = self.root.glob("soro-certora-prove-*")
        self.assertEqual(run.stat().st_mode & 0o077, 0)
        self.assertEqual((run / "prover.log").read_text(), "started\n")

    def test_failed_proof_does_not_check_lock(self):
        source = self.root / "tallies.soro"
        text = source.read_text()
        source.write_text(
            text.rstrip().removesuffix("}")
            + "\n    spec { increment(user, value) { ensures result != 123456789 } }\n}\n"
        )
        (self.root / "tallies.spec.lock").write_text("stale\n")
        data, error = self.failure()
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("verification incomplete", error)


if __name__ == "__main__":
    unittest.main()
