"""Compile isolated mutants; only the intended behavioral failure earns credit."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

mutants = [
    ("backend.rs", "I::I64Const(u32::MAX as i64)", "I::I64Const(-1)", "critical", "critical overflow"),
    ("backend/calls.rs", "I::I64ShrS,", "I::I64ShrU,", "critical", "critical sign"),
    ("backend/data.rs", '">=" => I::I64GeU', '">=" => I::I64GtU', "critical", "critical branch"),
    ("backend.rs", 'self.host("require_auth")', '', "authorization_is_scoped_and_state_is_per_address", 'call("increment"'),
    ("backend.rs", "for a in &s.args[1..]", "for a in s.args[1..].iter().rev()", "signed_swaps", "left == right"),
    ("backend/data.rs", "for topic in topics", "for topic in topics.iter().rev()", "trace_examples", "events events"),
    ("backend/data.rs", 'self.host(host);', 'self.push(I::Drop); self.push(I::I64Const((4000i64<<32)|4)); self.host(host);', "trace_examples", "ttl ledger"),
    ("backend.rs", "self.push(I::I64Const(st.class));", "self.push(I::I64Const(if st.class==1 {0} else {st.class}));", "trace_examples", "ttl ledger"),
    ("backend/calls.rs", 'self.symbol("DecodeError",', 'self.symbol("Ok",', "recoverable_call_outcomes", "left == right"),
]


def run(test, expected=None):
    # Temporary copies inherit old mtimes. Force a fresh compiler even if the
    # shared dependency cache still contains a mutant from a previous run.
    (work / "src/lib.rs").touch()
    suite = {"authorization_is_scoped_and_state_is_per_address": "language",
             "recoverable_call_outcomes": "calls"}.get(test, "correctness")
    cmd = ["cargo", "test", "--locked", "--release", "--test", suite,
           "--", "--include-ignored", "--exact", test]
    result = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
    if expected is None:
        ok = result.returncode == 0 and "1 passed" in result.stdout
    else:
        ok = (result.returncode != 0 and "1 failed" in result.stdout
              and f"thread '{test}'" in result.stdout and expected in result.stdout)
    if not ok:
        raise SystemExit(result.stderr[-800:] + result.stdout[:800])


os.environ["CARGO_TARGET_DIR"] = str(Path("target/mutations").resolve())
with tempfile.TemporaryDirectory(dir="target") as tmp:
    work = Path(tmp)
    for item in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(item, work)
    for item in ["src", "examples", "tests", "lean", "stdlib"]:
        shutil.copytree(item, work / item)
    (work / "target").mkdir()
    (work / "target/reference").symlink_to(Path("target/reference").resolve())
    for test in sorted({m[3] for m in mutants}):
        run(test)
    for path, old, new, test, expected in mutants:
        file = work / "src" / path
        original = file.read_text()
        if old not in original:
            raise SystemExit(f"missing mutation site: {old}")
        file.write_text(original.replace(old, new, 1))
        run(test, expected)
        print("detected", old, flush=True)
        file.write_text(original)
