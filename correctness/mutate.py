"""Compile isolated mutants; only the intended behavioral failure earns credit."""
from pathlib import Path
import os
import shutil
import subprocess

mutants = [
    ("backend.rs", "I::I64Const(u32::MAX as i64)", "I::I64Const(-1)", "critical", "critical overflow"),
    ("backend/calls.rs", "I::I64ShrS,", "I::I64ShrU,", "critical", "critical sign"),
    ("backend/data.rs", '">=" => I::I64GeU', '">=" => I::I64GtU', "critical", "critical branch"),
    ("backend.rs", 'self.host("require_auth")', '', "authorization_is_scoped_and_state_is_per_address", 'call("increment"'),
    ("backend.rs", "for a in &s.args[1..]", "for a in s.args[1..].iter().rev()", "signed_swaps", "left == right"),
    ("backend/data.rs", "for topic in topics", "for topic in topics.iter().rev()", "trace_examples", "events events"),
    ("backend/data.rs", 'self.host(host);', 'self.push(I::Drop); self.push(I::I64Const((4000i64<<32)|4)); self.host(host);', "trace_examples", "ttl ledger"),
    ("backend.rs", "self.push(I::I64Const(st.class));", "self.push(I::I64Const(if st.class==1 {0} else {st.class}));", "trace_examples", "ttl ledger"),
    ("backend/calls.rs", '"DecodeError"', '"Ok"', "recoverable_call_outcomes", "left == right"),
]


def suite_for(test):
    return {"authorization_is_scoped_and_state_is_per_address": "language",
            "recoverable_call_outcomes": "calls"}.get(test, "correctness")


def run(suite, tests, expected=None):
    # Isolated copies inherit old mtimes. Force a fresh compiler even if the
    # shared dependency cache still contains a mutant from a previous run.
    (work / "src/lib.rs").touch()
    cmd = ["cargo", "test", "--locked", "--test", suite,
           "--", "--include-ignored", "--exact", *tests]
    result = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
    if expected is None:
        ok = result.returncode == 0 and f"{len(tests)} passed" in result.stdout
    else:
        ok = (result.returncode != 0 and "1 failed" in result.stdout
              and f"thread '{tests[0]}'" in result.stdout and expected in result.stdout)
    if not ok:
        raise SystemExit(result.stderr[-800:] + result.stdout[:800])


# Reuse compiled third-party dependencies from the main target directory while
# compiling the mutated copy from its own manifest path (distinct crate hash).
os.environ.setdefault("CARGO_TARGET_DIR", str(Path("target").resolve()))
work = Path("target/mutations/work").resolve()
shutil.rmtree(work, ignore_errors=True)
work.mkdir(parents=True)
try:
    for item in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(item, work)
    for item in ["src", "examples", "tests", "lean", "stdlib", "packages"]:
        shutil.copytree(item, work / item)
    (work / "target").mkdir()
    (work / "target/reference").symlink_to(Path("target/reference").resolve())
    by_suite = {}
    for test in sorted({m[3] for m in mutants}):
        by_suite.setdefault(suite_for(test), []).append(test)
    for suite, tests in by_suite.items():
        run(suite, tests)
    for path, old, new, test, expected in mutants:
        file = work / "src" / path
        original = file.read_text()
        if old not in original:
            raise SystemExit(f"missing mutation site: {old}")
        file.write_text(original.replace(old, new, 1))
        run(suite_for(test), [test], expected)
        print("detected", old, flush=True)
        file.write_text(original)
finally:
    shutil.rmtree(work, ignore_errors=True)
