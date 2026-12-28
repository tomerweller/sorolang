from contextlib import chdir
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from changes_ci import needs_differential, needs_proofs, select_jobs
from conformance import check_snapshots
from correctness import mutate


class DifferentialSelection(unittest.TestCase):
    def test_build_configuration_and_shared_runner_select_both_jobs(self):
        for path in ["build.rs", ".cargo/config.toml", ".cargo/config", "conformance/suites.py"]:
            self.assertTrue(needs_differential(path), path)
            self.assertTrue(needs_proofs(path), path)

    def test_mutation_sites(self):
        for path, old, new, *_ in mutate.mutants:
            with self.subTest(path=path, site=old):
                source = (mutate.root / "crates/soro-compiler/src" / path).read_text()
                self.assertNotEqual(mutate.mutated(source, old, new), source)

    def test_mutation_preserves_indentation_and_requires_one_site(self):
        site = "    a,\n    b,"
        self.assertEqual(mutate.mutated(site, "a,\nb,", "a,\nc,"), "    a,\n    c,")
        for source in ["    a,\n    x,\n    b,", site + "\n" + site]:
            with self.assertRaises(SystemExit):
                mutate.mutated(source, "a,\nb,", "a,\nc,")

    def test_native_build_caches_separate_runner_environments(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml"
        keys = [line for line in workflow.read_text().splitlines()
                if line.strip().startswith(("key: cargo-", "key: certora-"))]
        self.assertTrue(keys)
        for key in keys:
            self.assertIn("${{ runner.environment }}-${{ runner.os }}", key)

    def test_upstream_cache_keys_include_revision_pins(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml"
        keys = [line for line in workflow.read_text().splitlines()
                if "key:" in line and "'conformance/upstream.py'" in line]
        self.assertTrue(keys)
        for key in keys:
            self.assertIn("'conformance/pins.json'", key)
            if "key: ref-" in key:
                self.assertIn("'conformance/scratch.py'", key)
                self.assertIn("${{ env.RUSTUP_TOOLCHAIN }}", key)
                self.assertIn("'.github/actions/install-stellar-tools/action.yml'", key)

    def test_replay_cargo_cache_tracks_dependencies_separately_from_reference_builds(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/ci.yml"
        lines = workflow.read_text().splitlines()
        keys = [line for line in lines if "key: cargo-replay-" in line]
        self.assertTrue(keys)
        for key in keys:
            for deps in ("Cargo.lock", "conformance/pins.json", "conformance/adapters/locks/"):
                self.assertIn(deps, key)
            self.assertNotIn(".py'", key)
        self.assertIn("'conformance/paired_artifacts.py'", next(line for line in lines if "key: ref-protocols-" in line))
        self.assertIn("'conformance/votes.*'", next(line for line in lines if "key: ref-matched-" in line))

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
