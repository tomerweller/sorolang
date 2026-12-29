"""Exercise unified verification with the proofs job's Certora Prover toolchain."""
import hashlib
import json
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "conformance"))
from upstream import soro_cli


EXPECTED_COVERAGE = {
    "examples/soroban-examples/counter/counter.soro": ("Counter", "checked", 5, 9),
    "examples/soroban-examples/mint_lock/mint_lock.soro": ("MintLock", "partial", 6, 17),
    "examples/openzeppelin/fungible_pausable/fungible_pausable.soro": ("PausableToken", "partial", 72, 106),
    "examples/soroban-examples/single_offer/single_offer.soro": ("SingleOffer", "partial", 8, 6),
    "examples/swap/swap.soro": ("Swap", "checked", 4, 11),
    "examples/tallies/tallies.soro": ("Tallies", "checked", 8, 18),
    "examples/soroban-examples/upgrade/old_contract.soro": ("Old", "checked", 6, 17),
}
# Pin the inventory separately from the proof counts. Every contract has
# rollback, including contracts without any other runtime requirement.
EXPECTED_CHANNELS = {
    # formal, runtime, audit
    "Counter": (9, 1, 0),
    "MintLock": (17, 7, 0),
    "PausableToken": (106, 8, 0),
    "SingleOffer": (6, 1, 0),
    "Swap": (11, 1, 0),
    "Tallies": (18, 2, 0),
    "Old": (17, 1, 1),
}
# Contract: (SUCCESS including native satisfy, FAIL for deliberate reachability violations).
EXPECTED_OUTCOMES = {
    "Counter": (3, 2),
    "MintLock": (3, 3),
    "PausableToken": (58, 14),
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


TOKEN_RULES = {
    "plain_transfer_balance", "delegated_transfer_balance", "burn_balance",
    "delegated_burn_balance", "mint_balance", "plain_payment", "plain_self_payment",
    "delegated_payment", "delegated_self_payment", "positive_burn", "positive_delegated_burn",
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
            rules[f"__certora_inv_0_step_{method}"] = "SUCCESS"
    if contract == "PausableToken":
        for name in TOKEN_RULES:
            rules[f"__certora_rule_{name}"] = "SUCCESS"
            rules[f"__certora_witness_{name}"] = "SUCCESS"
        rules["__certora_inv_0_init_reach"] = "FAIL"
        rules["__certora_policy_sat_paused_neg"] = "FAIL"
        for method in [
            "5_token_19_burn_from_untracked", "5_token_14_burn_untracked",
            "5_token_15_increase_supply", "5_token_5_issue", "5_token_15_issue_untracked",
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
                    subprocess.run([soro_cli(), "verify", source, *args], check=True)
                finally:
                    print(f"{contract}: {time.monotonic() - start:.1f}s", flush=True)
                report = json.loads(
                    (Path("target/verification") / contract / "report.json").read_text(),
                    object_pairs_hook=unique,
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
                self.assertEqual(bool(skipped), want_proof == "partial")
                self.assertEqual(report["claim_summary"]["proven"], want_proven)
                for channel, count in zip(("formal", "runtime", "audit"), EXPECTED_CHANNELS[contract]):
                    self.assertEqual(report["claim_summary"][channel], count)
                    self.assertEqual(sum(r["channel"] == channel for r in report["claims"]), count)
                for row in report["claims"]:
                    self.assertEqual(row["channel"] != "formal", row["proof"] == "not applicable")
                    if row["scope"] == "policy" and " else " in row["claim"]:
                        self.assertEqual(row["proof"], "checked", row)
                if contract == "Tallies":
                    denial, = [r for r in report["claims"] if r["scope"] == "rejects"]
                    self.assertEqual((denial["method"], denial["host"]), ("increment", "tested"))
                    self.assertGreater(denial["observations"], 0)
                    self.assertEqual(denial["observations"],
                                     report["coverage"]["increment"]["rejections"]["Error(Auth(InvalidAction))"])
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
                    requests = [
                        "ensures authorized(a) for (token_a, token_b, amount_a, min_b_for_a)",
                        "ensures authorized(b) for (token_b, token_a, amount_b, min_a_for_b)",
                        "ensures auth_count() == 2",
                        "ensures event_count() == 0",
                    ]
                    self.assertEqual(skipped, [])
                    self.assertCountEqual(
                        [row["claim"] for row in report["claims"]
                         if row["method"] == "swap" and row["proof"] == "checked"
                         and row["claim"].startswith(("ensures authorized(", "ensures auth_count(", "ensures event_count("))],
                        requests,
                    )
                if contract == "PausableToken":
                    self.assertEqual({
                        r["claim"][5:].split("(")[0] for r in report["claims"]
                        if r["claim"].startswith("rule ") and r["proof"] == "checked"
                    }, TOKEN_RULES)
                    invariant, = [r for r in report["claims"] if r["scope"] == "invariant"]
                    self.assertEqual(invariant["proof"], "checked")
                    policies = [r for r in report["claims"] if r["scope"] == "policy"]
                    self.assertEqual(
                        sorted(r["proof"] for r in policies),
                        ["checked"] * 9,
                    )
                    self.assertTrue(all(p["claim"].endswith(" else EnforcedPause") for p in policies))


MUTANT_REPORT = Path("target/token-mutants.json")
MUTANT_FAILURES = {
    "rule_plain_transfer_balance", "rule_delegated_transfer_balance",
    "rule_burn_balance", "rule_delegated_burn_balance", "rule_mint_balance",
    "witness_plain_payment", "method_mint",
    "method_approve", "method_burn",
}


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate proof output")
    return result


def expected_mutant_rules():
    # Double minting also refutes the pre-existing mint balance postcondition.
    rules = expected_rules("PausableToken")
    for name in MUTANT_FAILURES:
        rules[f"__certora_{name}"] = "FAIL"
    return rules


class NegativeProof(unittest.TestCase):
    def check_refutations(self, root, stderr, expected, failures):
        # A timeout, infrastructure failure or unrelated refutation must fail
        # the control even if the CLI correctly leaves the lock unchecked.
        lines = stderr.splitlines()
        self.assertEqual(len(lines), len(failures) + 3, stderr)
        self.assertTrue(lines[0].startswith("Retained Certora run: "), stderr)
        self.assertEqual(lines[1], "verification incomplete: Certora Prover reported rule failures:",
                         stderr)
        self.assertEqual(
            lines[-1],
            "Arithmetic failures include definedness checks: check each evaluated intermediate magnitude "
            "against 2^128 - 1, including in rule premises. Replay with a host test for "
            "unbounded specification arithmetic.",
            stderr,
        )
        actual = []
        for line in lines[2:-1]:
            match = re.fullmatch(r"  __certora_(\w+) \([^)]+\) failed: expected SUCCESS, got FAIL \[.*\]", line)
            self.assertIsNotNone(match, stderr)
            actual.append(match[1])
        self.assertCountEqual(actual, failures, stderr)
        report, = root.glob("soro-certora-prove-*/*/Reports/output.json")
        rules = json.loads(report.read_text(), object_pairs_hook=unique)["rules"]
        self.assertDictEqual(rules, expected)
        return report.parents[2] / "check.wasm", rules


class VerificationFailures(NegativeProof):
    def setUp(self):
        self.root = Path(tempfile.mkdtemp(prefix="tallies-control-"))
        if os.environ.get("SORO_KEEP_CERTORA") != "1":
            self.addCleanup(shutil.rmtree, self.root)
        for suffix in (".soro", ".test.soro", ".spec.lock"):
            shutil.copy(Path("examples/tallies") / ("tallies" + suffix), self.root)

    def failure(self, **env):
        merged = {**os.environ, **env}
        for key, value in list(merged.items()):
            if value is None:
                merged.pop(key, None)
        result = subprocess.run(
            [soro_cli(), "verify", "tallies.soro", "--cases", "4"],
            cwd=self.root, env=merged, capture_output=True, text=True,
        )
        (self.root / "stderr.log").write_text(result.stderr)
        self.assertEqual(result.returncode, 1, result)
        report = self.root / "target/verification/Tallies/report.json"
        data = json.loads(report.read_text(), object_pairs_hook=unique)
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
        self.assertIn("certora-prover-8.22.0-soro.3.jar", error)
        self.assertIn("--quick", error)

    def test_wrong_prover_build(self):
        jar = self.root / "certora-prover-8.22.0-soro.3.jar"
        jar.write_bytes(b"untrusted build")
        data, error = self.failure(SORO_CERTORA_JAR=str(jar), PATH=str(self.root))
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("JAR SHA-256 does not match version 8.22.0-soro.3", error)

    def test_changed_lock(self):
        lock = self.root / "tallies.spec.lock"
        lock.write_text("stale\n")
        data, error = self.failure(TMPDIR=".")
        self.assertEqual(data["proof"], "checked")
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
        data, error = self.failure(TMPDIR=".", SORO_KEEP_CERTORA="1")
        self.assertEqual(data["proof"], "incomplete")
        self.assertEqual(data["spec_lock"], "not checked")
        self.assertIn("ensures result != 123456789", error)
        expected = expected_rules("Tallies")
        expected["__certora_method_increment"] = "FAIL"
        self.check_refutations(self.root, error, expected, ["method_increment"])


class TokenMutations(NegativeProof):
    def write_mutant(self, root):
        parent = Path("examples/openzeppelin/fungible_pausable/fungible_pausable.soro").read_text()
        package = Path("packages/openzeppelin")
        module = (package / "fungible.soro").read_text()
        for dependency in re.findall(r'^\s*use "\./(\w+)"', module, re.MULTILINE):
            shutil.copy(package / f"{dependency}.soro", root)
        # Preserve supply updates. The event defects keep the event count
        # unchanged, so they require checking topics and data respectively.
        for method, before, after in [
            ("approve", "['approve', owner, spender]", "['approve', spender, owner]"),
            ("burn_untracked", "Amount(amount: amount)", "Amount(amount: 0i128)"),
            ("transfer", "credit(dest, amount)", "if dest != from { credit(dest, amount) }"),
            ("transfer_from", "credit(to, amount)",
             "credit(to, amount)\n"
             "        if spender != from && spender != to { credit(spender, amount) }"),
            ("burn_untracked", "debit(from, amount)",
             "debit(from, amount)\n        credit(from, amount)"),
            ("burn_from_untracked", "spend(spender, from, amount)",
             "spend(spender, from, amount)\n        credit(from, amount)"),
        ]:
            start = module.index(f"pub fn {method}(")
            end = module.index("\n    }", start)
            body = module[start:end]
            self.assertEqual(body.count(before), 1)
            module = module[:start] + body.replace(before, after) + module[end:]
        (root / "fungible.soro").write_text(module)
        source = root / "token.soro"
        for before, after in [
            ('"openzeppelin/fungible"', '"./fungible"'),
            ("token.issue(to, amount)", "token.issue(to, amount)\n        token.issue_untracked(to, amount)"),
            ("satisfy amount > 0 && from != to\n", "satisfy amount > 0 && from == to && from != to\n"),
        ]:
            self.assertEqual(parent.count(before), 1)
            parent = parent.replace(before, after)
        source.write_text(parent)
        return source

    def test_token_balance_mutations(self):
        cli = soro_cli()
        MUTANT_REPORT.parent.mkdir(exist_ok=True)
        MUTANT_REPORT.unlink(missing_ok=True)
        # Leave the exact sources, check.wasm, stderr and raw report on failure.
        root = Path(tempfile.mkdtemp(prefix="token-mutant-", dir=MUTANT_REPORT.parent.resolve()))
        print("Mutant evidence:", root, flush=True)
        source = self.write_mutant(root)
        # Pin the actual mutation input and compare the independently emitted
        # bundle to the one the JVM received, even on a negative proof.
        release, bundle = root / "token.wasm", root / "token.certora.wasm"
        for command, output in [("build", release), ("emit-certora", bundle)]:
            subprocess.run([cli, command, source, "--out", output],
                           check=True, stdout=subprocess.DEVNULL)
        inputs = [cli, Path(__file__), *sorted(root.glob("*.soro")), release, bundle]
        print("PausableToken mutants, protocol 30:", {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in inputs
        }, flush=True)
        start = time.monotonic()
        result = subprocess.run(
            [cli, "verify", source, "--infer"],
            env={
                **os.environ,
                "SORO_KEEP_CERTORA": "1",
                "TMPDIR": str(root),
                # Preserve CI's processor cap. Only SAT can win this extra search.
                "JAVA_TOOL_OPTIONS": (
                    os.environ.get("JAVA_TOOL_OPTIONS", "") + " -Dcvt.soroban.smallWitness=true"
                ).strip(),
            },
            capture_output=True, text=True,
        )
        print(f"PausableToken mutants: {time.monotonic() - start:.1f}s", flush=True)
        (root / "stderr.log").write_text(result.stderr)
        self.assertEqual(result.returncode, 1, result.stderr)
        wasm, rules = self.check_refutations(root, result.stderr, expected_mutant_rules(), MUTANT_FAILURES)
        self.assertEqual(wasm.read_bytes(), bundle.read_bytes())
        MUTANT_REPORT.write_text(json.dumps(rules, sort_keys=True))
        if os.environ.get("SORO_KEEP_CERTORA") != "1":
            shutil.rmtree(root)

if __name__ == "__main__":
    unittest.main()
