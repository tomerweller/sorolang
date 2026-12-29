"""Scratch reuse regressions, including killed runs and surviving children."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import time
import unittest

from scratch import build_dirs, fresh, scratch

RUN = """
import subprocess, sys
from pathlib import Path
from scratch import scratch
from suites import attempt
with attempt([], "suite"), scratch("build", Path(sys.argv[1])) as tree, attempt([], "binary"):
    (tree / "output").write_text("partial")
    child = subprocess.Popen(["sleep", "60"])
    print(tree.name, child.pid, flush=True)
    child.wait()
"""


class Scratch(unittest.TestCase):
    def setUp(self):
        self.parent = Path(self.enterContext(TemporaryDirectory()))

    def trees(self):
        return sorted(p.name for p in self.parent.iterdir() if p.is_dir())

    def start(self):
        run = subprocess.Popen([sys.executable, "-c", RUN, self.parent], stdout=subprocess.PIPE,
                               text=True, env=dict(os.environ, PYTHONPATH=str(Path(__file__).parent)))
        self.addCleanup(run.stdout.close)
        name, child = run.stdout.readline().split()
        return run, name, int(child)

    def test_success_and_failure_remove_the_tree(self):
        with scratch("build", self.parent) as tree:
            (tree / "output").touch()
        self.assertEqual(self.trees(), [])
        with self.assertRaises(ValueError), scratch("build", self.parent) as again:
            self.assertEqual(again, tree)
            raise ValueError
        self.assertEqual(self.trees(), [])

    def test_concurrent_and_nested_runs_use_separate_trees(self):
        with scratch("build", self.parent) as a, scratch("build", self.parent) as b:
            self.assertEqual([a.name, b.name], ["build-0", "build-1"])
            self.assertEqual(subprocess.check_output(["cat"]), b"")

    def test_termination_removes_the_tree(self):
        run, _, child = self.start()
        self.addCleanup(os.kill, child, signal.SIGKILL)
        run.terminate()
        self.assertEqual(run.wait(10), 128 + signal.SIGTERM)
        self.assertEqual(self.trees(), [])

    def test_killed_run_is_reclaimed_once_its_children_exit(self):
        run, name, child = self.start()
        run.kill()
        run.wait(10)
        self.assertEqual(self.trees(), [name])
        # The surviving build may still write to its tree.
        with scratch("build", self.parent) as tree:
            self.assertEqual(tree.name, "build-1")
        self.assertEqual((self.parent / name / "output").read_text(), "partial")
        os.kill(child, signal.SIGKILL)
        deadline = time.monotonic() + 10
        while True:
            with scratch("build", self.parent) as tree:
                if tree.name == name:
                    self.assertEqual(list(tree.iterdir()), [])
                    break
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.01)
        self.assertEqual(self.trees(), [])

    def test_reused_tree_rebuilds_an_older_archive(self):
        """Archived sources predate the last build but must still replace it."""
        def archive(value):
            source = self.parent / "source"
            (source / "src").mkdir(parents=True, exist_ok=True)
            (source / "Cargo.toml").write_text('[package]\nname = "answer"\nversion = "0.1.0"\nedition = "2021"\n')
            (source / "src/main.rs").write_text(f'fn main() {{ println!("{value}") }}\n')
            path = self.parent / "source.tar"
            with tarfile.open(path, "w") as tar:
                for name in ("Cargo.toml", "src/main.rs"):
                    os.utime(source / name, (1, 1))
                    tar.add(source / name, name)
            return path

        # Pretend the machine keeps a separate build directory per workspace.
        orphans = self.parent / "orphans"
        env = dict(os.environ, CARGO_BUILD_BUILD_DIR=str(orphans / "{workspace-path-hash}"))
        env.update(build_dirs(self.parent / "shared"))
        artifacts = []
        for value in ("first", "second"):
            with scratch("build", self.parent) as tree:
                with tarfile.open(archive(value)) as tar:
                    tar.extractall(tree, filter=fresh)
                output = subprocess.check_output(["cargo", "run", "-q", "--offline"], cwd=tree, env=env, text=True)
                self.assertEqual(output, value + "\n")
            artifacts.append(sum(p.is_file() and os.access(p, os.X_OK)
                                 for p in (self.parent / "shared").rglob("answer*")))
        self.assertFalse(orphans.exists())
        self.assertEqual(*artifacts)


if __name__ == "__main__":
    unittest.main()
