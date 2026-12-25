"""Compile isolated mutants; only the intended behavioral failure earns credit."""
from pathlib import Path
import os
import shutil
import subprocess

root = Path(__file__).resolve().parents[1]
work = root / "target/mutations/work"
sign = """I::LocalTee(high),
                I::I64Const(63),
                I::I64ShrS,"""
limb_sign = """I::LocalTee(p.lo),
            I::I64Const(63),
            I::I64ShrS,"""
sqrt_bit = """I::LocalGet(root),
            I::I64Add,
            I::I64GeU,"""

branch = "Comparison::Ge => I::I64GeU"

mutants = [
    ("backend.rs", "(I::I64Add, I::I64LtU)", "(I::I64Add, I::I64GtU)", "critical", "critical overflow"),
    ("backend.rs", "I::I64Const(u32::MAX as i64)", "I::I64Const(-1)", "critical", "critical product overflow"),
    ("backend/calls.rs", sign, sign.replace("ShrS", "ShrU"), "critical", "critical sign"),
    ("backend/native.rs", limb_sign, limb_sign.replace("ShrS", "ShrU"), "critical", "critical limb sign"),
    ("backend/native.rs", sqrt_bit, sqrt_bit.replace("GeU", "GtU"), "square_root_covers_small_and_object_boundaries", "sqrt("),
    ("backend/data.rs", branch, branch.replace("GeU", "GtU"), "critical", "critical branch"),
    ("backend.rs", 'self.host("require_auth")', '', "authorization_is_scoped_and_state_is_per_address", 'call("increment"'),
    ("backend.rs", "self.vector_of(args)?", "self.vector_of(&args.iter().rev().cloned().collect::<Vec<_>>())?", "signed_swaps", "left == right"),
    ("backend.rs", "self.vector_of(topics)?", "self.vector_of(&topics.iter().rev().cloned().collect::<Vec<_>>())?", "trace_examples", "events events"),
    ("backend/data.rs", 'self.host(host);', 'self.push(I::Drop); self.push(I::I64Const((4000i64<<32)|4)); self.host(host);', "trace_examples", "ttl ledger"),
    ("backend.rs", "self.push(I::I64Const(st.class as i64));",
     "self.push(I::I64Const(match st.class { StorageClass::Persistent => StorageClass::Temporary, other => other } as i64));",
     "trace_examples", "ttl ledger"),
    ("backend/calls.rs", '"DecodeError"', '"Ok"', "recoverable_call_outcomes", "left == right"),
]


def suite_for(test):
    return {"authorization_is_scoped_and_state_is_per_address": "language",
            "square_root_covers_small_and_object_boundaries": "calls",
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


def mutated(source, old, new):
    count = source.count(old)
    if count != 1:
        raise SystemExit(f"expected one mutation site, found {count}: {old}")
    return source.replace(old, new)


def detection(site):
    # Preserve the published detection label across compiler refactors.
    if site == branch:
        site = '">=" => I::I64GeU'
    return "detected " + " ".join(site.split())


def main():
    # Reuse dependencies while compiling mutants from a distinct manifest.
    os.environ.setdefault("CARGO_TARGET_DIR", str(root / "target"))
    for item in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(root / item, work)
    for item in ["src", "examples", "tests", "stdlib", "packages"]:
        shutil.copytree(root / item, work / item)
    (work / "target").mkdir()
    (work / "target/reference").symlink_to(root / "target/reference")
    by_suite = {}
    for test in sorted({m[3] for m in mutants}):
        by_suite.setdefault(suite_for(test), []).append(test)
    for suite, tests in by_suite.items():
        run(suite, tests)
    for path, old, new, test, expected in mutants:
        file = work / "src" / path
        original = file.read_text()
        file.write_text(mutated(original, old, new))
        run(suite_for(test), [test], expected)
        print(detection(old), flush=True)
        file.write_text(original)


if __name__ == "__main__":
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    try:
        main()
    finally:
        shutil.rmtree(work, ignore_errors=True)
