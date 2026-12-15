"""Probe Certora's local Soroban verifier with a Soro WASM and negative controls."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def wasm(*args, data=None):
    return subprocess.check_output(["wasm-tools", *args], input=data)


IMPORTS = """  (import "env" "CERTORA_assert_c" (func $assert (param i32)))
  (import "env" "CERTORA_SOROBAN_is_auth" (func $auth (param i64) (result i64)))
"""

RULE = """
  (func (export "check_increment") (param $user i64) (param $amount i32)
    (local $old i64) (local $result i64)
    (local.set $old (call $#func4))
    (local.set $result (call $#func5 (local.get $user)
      (i64.or (i64.shl (i64.extend_i32_u (local.get $amount)) (i64.const 32)) (i64.const 4))))
    (call $assert (i64.eq
      (i64.shr_u (local.get $result) (i64.const 32))
      (i64.add (i64.shr_u (local.get $old) (i64.const 32))
               (i64.extend_i32_u (local.get $amount)))))
    (call $assert (i64.eq (call $#func4) (local.get $result)))
    (call $assert (i32.wrap_i64 (call $auth (local.get $user))))
  )
"""


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one {old!r}")
    return text.replace(old, new)


def check_bodies(wat, path):
    """Only the call to total may change index in the original two bodies."""
    stripped = wasm("strip", "-d", "^name$", path)
    actual = wasm("print", "--name-unnamed", data=stripped).decode()
    bodies = r"^  \(func .*?^  \)"
    before = re.findall(bodies, wat, re.M | re.S)
    after = re.findall(bodies, actual, re.M | re.S)
    if len(before) != 2 or len(after) != 3:
        raise ValueError("unexpected function count")
    for i, export in enumerate(("total", "increment")):
        index = int(re.search(rf'\(export "{export}" \(func \$#func(\d+)\)\)', wat)[1])
        if f'(export "{export}" (func $#func{index + 2}))' not in actual:
            raise ValueError(f"unexpected relocation: {export}")
        body = before[i].replace(f"$#func{index} (;{index};)", f"$#func{index+2} (;{index+2};)")
        if i == 1:
            body = replace_once(body, f"call $#func{index-1}", f"call $#func{index+1}")
        if body != after[i]:
            raise ValueError(f"instrumentation changed {export}")


def prove(jar, out, name, wat, rule, expected):
    work = out / name
    work.mkdir()
    # Use named references so the assembler relocates direct calls and exports
    # when the two verification-only imports shift defined function indices.
    marker = '  (export "total"'
    instrumented = replace_once(wat, marker, IMPORTS + marker)
    module = instrumented.rstrip()[:-1] + rule + ")\n"
    path = work / "check.wasm"
    wasm("parse", "-o", path, data=module.encode())
    wasm("validate", path)
    if name == "original":
        check_bodies(wat, path)
    result = subprocess.run(
        ["java", "-jar", jar, path, "-rule", "check_increment"],
        cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        timeout=120,
    )
    (work / "prover.log").write_text(result.stdout)
    reports = list(work.glob("emv-*/Reports/output.json"))
    verdict = "Verified" if expected == "SUCCESS" else "Violated"
    if (result.returncode != (0 if expected == "SUCCESS" else 100)
            or len(reports) != 1
            or json.loads(reports[0].read_text())["rules"] != {"check_increment": expected}
            or f"{verdict}: check_increment-Assertions" not in result.stdout):
        raise RuntimeError(f"{name}: expected {expected}\n{result.stdout}")
    print(f"{name}: {verdict} (exit {result.returncode})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jar", type=Path)
    parser.add_argument("--tallies", action="store_true", help="probe the full Tallies example")
    args = parser.parse_args()
    jar = args.jar.resolve(strict=True)
    root = Path("target/sunbeam").resolve()
    root.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=root))
    source = "examples/tallies/tallies.soro" if args.tallies else "correctness/sunbeam/counter.soro"
    release = out / "release.wasm"
    subprocess.run(["target/debug/soro", "build", source, "--out", release], check=True)
    raw = release.read_bytes()
    print("Release SHA-256:", hashlib.sha256(raw).hexdigest(), flush=True)
    wat = wasm("print", "--name-unnamed", release).decode()
    rebuilt = wasm("parse", data=wat.encode())
    if wasm("strip", "-d", "^name$", data=rebuilt) != raw:
        raise ValueError("WAT round trip changed the uninstrumented release")
    getter = 6 if args.tallies else 4
    for name, index in [("total", getter), ("increment", getter + 1)]:
        if f'(export "{name}" (func $#func{index}))' not in wat:
            raise ValueError(f"unexpected export: {name}")
    rule = RULE
    if args.tallies:
        rule = rule.replace("(call $#func4)", "(call $#func6 (local.get $user))")
        rule = rule.replace("$#func5", "$#func7")
    prove(jar, out, "original", wat, rule, "SUCCESS")
    # An assertion that must fail if any execution reaches the end of the rule.
    witness = rule.rstrip()[:-1] + "(call $assert (i32.const 0)))"
    prove(jar, out, "reachable", wat, witness, "FAIL")
    for name, old, new in [
        ("subtract", "i64.add", "i64.sub"),
        ("skip-auth", f"call $#func{getter - 2}\n    drop", "drop"),
        ("skip-write", f"call $#func{getter - 1}\n    drop", "drop drop drop"),
    ]:
        prove(jar, out, name, replace_once(wat, old, new), rule, "FAIL")


if __name__ == "__main__":
    main()
