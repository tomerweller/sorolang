"""Compile isolated mutants; only the intended behavioral failure earns credit."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "conformance"))
from scratch import build_dirs, scratch
from suites import attempt, run_tests

sign = """I::LocalTee(high),
I::I64Const(63),
I::I64ShrS,"""
limb_sign = """I::LocalTee(p.lo),
I::I64Const(63),
I::I64ShrS,"""
sqrt_bit = """I::LocalGet(root),
I::I64Add,
I::I64GeU,"""

mutants = [
    ("backend.rs", "(I::I64Add, I::I64LtU)", "(I::I64Add, I::I64GtU)", "critical", "critical overflow"),
    ("backend.rs", "I::I64Const(u32::MAX as i64)", "I::I64Const(-1)", "critical", "critical product overflow"),
    ("backend/calls.rs", sign, sign.replace("ShrS", "ShrU"), "critical", "critical sign"),
    ("backend/native.rs", limb_sign, limb_sign.replace("ShrS", "ShrU"), "critical", "critical limb sign"),
    ("backend/native.rs", sqrt_bit, sqrt_bit.replace("GeU", "GtU"), "square_root_covers_small_and_object_boundaries", "sqrt("),
    ("backend/data.rs", "Comparison::Ge => I::I64GeU", "Comparison::Ge => I::I64GtU", "critical", "critical branch"),
    ("backend.rs", 'self.host("require_auth")', '', "authorization_is_scoped_and_state_is_per_address", 'call("increment"'),
    ("backend.rs", "self.vector_of(args)?", "self.vector_of(&args.iter().rev().cloned().collect::<Vec<_>>())?", "signed_swaps", "swap authorization trees differ"),
    ("backend.rs", "self.vector_of(topics)?", "self.vector_of(&topics.iter().rev().cloned().collect::<Vec<_>>())?", "trace_examples", "events events"),
    ("backend/data.rs", 'self.host(host);', 'self.push(I::Drop); self.push(I::I64Const((4000i64<<32)|4)); self.host(host);', "trace_examples", "ttl ledger"),
    ("backend.rs", "self.push(I::I64Const(st.class as i64));",
     "self.push(I::I64Const(match st.class { StorageClass::Persistent => StorageClass::Temporary, other => other } as i64));",
     "trace_examples", "ttl ledger"),
    ("backend/calls.rs", '"DecodeError"', '"Ok"', "recoverable_call_outcomes", "wrong recoverable call outcome 3:"),
]


def suite_for(test):
    return {"authorization_is_scoped_and_state_is_per_address": "language",
            "square_root_covers_small_and_object_boundaries": "calls",
            "recoverable_call_outcomes": "calls"}.get(test, "correctness")


def detected(result, test, expected):
    # Require the assertion from this test, not a diagnostic printed elsewhere.
    return (result.returncode != 0
            and f"test {test} ... FAILED" in result.stdout.splitlines()
            and "test result: FAILED. 0 passed; 1 failed; 0 ignored;" in result.stdout
            and re.search(rf"^thread '{re.escape(test)}'(?: \(\d+\))? panicked at tests/.*:\n"
                          rf".*{re.escape(expected)}", result.stdout, re.MULTILINE) is not None)


def mutated(source, old, new):
    # Match consecutive instructions exactly, independent of block nesting.
    pattern = r"(\n[ \t]*)".join(map(re.escape, old.split("\n")))
    first, *rest = new.split("\n")

    def replace(match):
        return first + "".join(gap + line for gap, line in zip(match.groups(), rest, strict=True))

    result, count = re.subn(pattern, replace, source)
    if count != 1:
        raise SystemExit(f"expected one mutation site, found {count}: {old}")
    return result


def detection(site):
    return "detected " + " ".join(site.split())


def check(sites=mutants):
    # Integration tests also build the CLI. Never replace the compiler used
    # by a concurrent replay, even when the caller sets CARGO_TARGET_DIR.
    with scratch("mutations", root / "target") as work:
        return check_in(work, sites)


def check_in(work, sites):
    env = dict(os.environ, **build_dirs(work / "target"))
    for item in ["Cargo.toml", "Cargo.lock"]:
        shutil.copy(root / item, work)
    for item in ["src", "crates", "conformance", "examples", "tests", "stdlib", "packages"]:
        shutil.copytree(root / item, work / item)
    (work / "target").mkdir()
    (work / "target/reference").symlink_to(root / "target/reference")
    args = ("--", "--include-ignored", "--exact")
    failures, results = [], []
    passed = set()
    for test in sorted({m[3] for m in sites}):
        with attempt(failures, f"baseline: {test}"):
            run_tests([test], "--test", suite_for(test), *args, test, cwd=work, env=env)
            passed.add(test)
    for path, old, new, test, expected in sites:
        if test not in passed:
            continue
        file = work / "crates/soro-compiler/src" / path
        original = None
        try:
            with attempt(failures, f"{test}: {old}"):
                original = file.read_text()
                file.write_text(mutated(original, old, new))
                # Rebuild after both the edit and the previous restoration.
                (work / "crates/soro-compiler/src/lib.rs").touch()
                (work / "src/lib.rs").touch()
                cmd = ["cargo", "test", "--locked", "--test", suite_for(test), *args, test]
                result = subprocess.run(cmd, cwd=work, env=env, text=True, capture_output=True)
                if not detected(result, test, expected):
                    raise ValueError(result.stderr[-800:] + result.stdout[:1200])
                results.append(detection(old))
                print(results[-1], flush=True)
        finally:
            if original is not None:
                file.write_text(original)
    if failures:
        raise ExceptionGroup("failed compiler mutations", failures)
    return results


if __name__ == "__main__":
    check()
