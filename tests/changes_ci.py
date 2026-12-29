"""Select differential and proof jobs for the CI workflow."""
import os
from pathlib import PurePosixPath
import subprocess

from verify_ci import EXPECTED_COVERAGE


LOCKED_DIRS = {PurePosixPath(source).parent for source in EXPECTED_COVERAGE}


def shared_input(path):
    return (path in {"Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.rs",
                     ".github/workflows/ci.yml", "tests/changes_ci.py", "tests/test_changes_ci.py",
                     "conformance/suites.py", "conformance/upstream.py", "conformance/scratch.py",
                     "conformance/pins.json"}
            or path.startswith((".github/actions/", ".cargo/", "src/", "stdlib/", "crates/")))


def needs_proofs(path):
    if shared_input(path) or path.startswith("tests/certora/"):
        return True
    if path in {"tests/certora.rs", "tests/support/scratch.rs", "tests/verify_ci.py", "tests/proof_ci.py",
                "tests/test_proof_ci.py"}:
        return True
    p = PurePosixPath(path)
    if p.parts[0] not in {"examples", "packages"}:
        return False
    # Additions and deletions change the inventory even outside known roots.
    if path.endswith(".spec.lock") or p.name == "soro.build.json":
        return True
    if p.parts[0] == "examples":
        return any(directory in p.parents for directory in LOCKED_DIRS)
    # Include the package root itself and whole families used by the proofs.
    return len(p.parts) <= 2 or p.parts[1] in {"openzeppelin", "exchange", "stellar"}


def generated_section_changed(path, marker):
    # Only exempt prose when both revisions have an unambiguous generated block.
    start, end = f"<!-- {marker} -->".encode(), f"<!-- /{marker} -->".encode()
    blocks = []
    for rev in ("HEAD^1", "HEAD"):
        result = subprocess.run(["git", "show", f"{rev}:{path}"], capture_output=True)
        text = result.stdout
        if result.returncode or text.count(start) != 1 or text.count(end) != 1:
            return True
        left, right = text.index(start), text.index(end)
        if left > right:
            return True
        blocks.append(text[left:right])
    return blocks[0] != blocks[1]


def needs_differential(path):
    if path == "README.md":
        return generated_section_changed(path, "benchmarks")
    if path == "conformance/README.md":
        return generated_section_changed(path, "build-times")
    p = PurePosixPath(path)
    if p.parts[0] == "conformance":
        # New files, including Markdown reports, may be evidence or fixtures.
        return path not in {"conformance/PARITY.md", "conformance/oz-fixtures/README.md"}
    if p.suffix == ".md":
        return False
    if shared_input(path) or path == "docs/public/soroban-examples-LICENSE.txt":
        return True
    if p.parts[0] in {"examples", "packages"}:
        return p.suffix == ".soro" or p.name == "soro.build.json"
    if p.parts[0] == "tests":
        return path in {
            "tests/conformance.rs", "tests/correctness.rs",
            "tests/verification.rs", "tests/language.rs", "tests/calls.rs",
        } or path.startswith(("tests/correctness/", "tests/fixtures/", "tests/support/"))
    return p.parts[0] == "correctness" and p.suffix == ".py"


def select_jobs(event):
    if event != "pull_request":
        return True, True
    # Compare the PR merge commit with its base, keeping both sides of renames.
    diff = subprocess.run(
        ["git", "diff", "--name-only", "--no-renames", "-z", "HEAD^1", "HEAD", "--"],
        capture_output=True,
    )
    if diff.returncode:
        print("Cannot compare HEAD with its first parent; running all checks")
        return True, True
    files = [os.fsdecode(path) for path in diff.stdout.split(b"\0") if path]
    return any(map(needs_differential, files)), any(map(needs_proofs, files))


if __name__ == "__main__":
    differential, proofs = select_jobs(os.environ["GITHUB_EVENT_NAME"])
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"differential={str(differential).lower()}", file=out)
        print(f"proofs={str(proofs).lower()}", file=out)
