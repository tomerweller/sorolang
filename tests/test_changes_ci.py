from contextlib import chdir
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from changes_ci import needs_differential, select_jobs
from conformance import check_snapshots


class DifferentialSelection(unittest.TestCase):
    def test_upstream_cache_keys_include_revision_pins(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml"
        keys = [line for line in workflow.read_text().splitlines()
                if "key:" in line and "'conformance/upstream.py'" in line]
        self.assertTrue(keys)
        for key in keys:
            self.assertIn("'conformance/pins.json'", key)

    def test_conformance_inputs(self):
        for name in [
            "soroswap-limits.json", "oz_witness.nr", "oz-fixtures/.gitattributes",
            "oz-fixtures/gen/register/register.vk.bin", "oz-fixtures/gen/register/vk_fields.json",
            "oz-fixtures/gen/register_keccak/vk", "oz-fixtures/proofs/register_token/proof",
            "oz-fixtures/proofs/register_token/public_inputs", "future/input.unknown",
            "future/evidence.md", "new-suite/README.md",
            "amm.py", "votes.rs", "votes.sha256", "oz-tests.txt", "blend-costs.jsonl",
            "benchmarks.json", "build_times.json", "status.json", "RESULTS.md", "SIZES.md",
        ]:
            self.assertTrue(needs_differential("conformance/" + name), name)

    def test_other_inputs_and_docs(self):
        for path in [
            "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", ".github/workflows/ci.yml",
            ".github/actions/install-stellar-tools/action.yml", "tests/changes_ci.py",
            "tests/test_changes_ci.py", "docs/public/soroban-examples-LICENSE.txt",
            "src/test_runner.rs", "crates/soro-compiler/src/backend.rs",
            "crates/soro-conformance/src/lib.rs", "stdlib/stellar/token.soro", "examples/aquarius/soro.build.json",
            "packages/exchange/settle.soro", "tests/fixtures/probe.soro", "tests/calls.rs",
            "tests/support/benchmark.rs", "tests/correctness/amm.rs", "correctness/report.py",
        ]:
            self.assertTrue(needs_differential(path), path)
        for path in ["conformance/PARITY.md", "conformance/oz-fixtures/README.md",
                     "tests/README.md", "docs/src/content/docs/tallies.md", "docs/package.json",
                     ".github/workflows/docs.yml", ".github/runner/README.md"]:
            self.assertFalse(needs_differential(path), path)


class GitSelection(unittest.TestCase):
    def setUp(self):
        root = self.enterContext(TemporaryDirectory(dir="."))
        self.enterContext(chdir(root))
        subprocess.run(["git", "init", "-q"], check=True)

    def commit(self):
        subprocess.run(["git", "add", "-A"], check=True)
        subprocess.run(["git", "-c", "user.name=CI", "-c", "user.email=ci@example.org",
                        "commit", "--no-gpg-sign", "-qm", "change"], check=True)

    def test_missing_parent_and_non_pr_events(self):
        Path("docs.md").write_text("first")
        self.commit()
        self.assertEqual(select_jobs("pull_request"), (True, True))
        Path("docs.md").write_text("second")
        self.commit()
        self.assertEqual(select_jobs("pull_request"), (False, False))
        for event in ("push", "workflow_dispatch"):
            self.assertEqual(select_jobs(event), (True, True))

    def test_renames_and_deletion(self):
        Path("conformance").mkdir()
        fixture = Path("conformance/proof\nwith spaces")
        fixture.write_text("fixture")
        self.commit()
        moved = fixture.rename("notes.md")
        self.commit()
        self.assertEqual(select_jobs("pull_request"), (True, False))
        moved.rename(fixture)
        self.commit()
        self.assertEqual(select_jobs("pull_request"), (True, False))
        fixture.unlink()
        Path("packages").mkdir()
        Path("packages/new.spec.lock").touch()
        self.commit()
        self.assertEqual(select_jobs("pull_request"), (True, True))

    def test_generated_readme_sections(self):
        for name, marker in [("README.md", "benchmarks"), ("conformance/README.md", "build-times")]:
            with self.subTest(path=name):
                path = Path(name)
                path.parent.mkdir(exist_ok=True)
                block = f"<!-- {marker} -->\nresult\n<!-- /{marker} -->"
                path.write_text(block)
                self.commit()
                path.write_text("intro\n" + block + "\nmore prose")
                self.commit()
                self.assertEqual(select_jobs("pull_request"), (False, False))
                changed = block.replace("result", "changed")
                for contents in [changed, changed * 2, "missing markers"]:
                    path.write_text(contents)
                    self.commit()
                    self.assertEqual(select_jobs("pull_request"), (True, False))
                path.unlink()
                self.commit()
                self.assertEqual(select_jobs("pull_request"), (True, False))

    def test_regenerated_snapshots_must_be_tracked_and_unchanged(self):
        for suite, paths in check_snapshots.SNAPSHOTS.items():
            command = [sys.executable, check_snapshots.__file__, suite]
            for path in map(Path, paths):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("snapshot")
            self.commit()
            subprocess.run(command, check=True, capture_output=True)
            for path in map(Path, paths):
                with self.subTest(suite=suite, path=path):
                    path.write_text("stale")
                    self.assertNotEqual(subprocess.run(command, capture_output=True).returncode, 0)
                    path.unlink()
                    self.commit()
                    self.assertEqual(select_jobs("pull_request"), (True, False))
                    path.write_text("snapshot")
                    # This replacement has the expected content but is absent from HEAD.
                    self.assertNotEqual(subprocess.run(command, capture_output=True).returncode, 0)
                    self.commit()
