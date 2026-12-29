"""Probe Certora's local Soroban verifier with unmodified Soro WASM contracts."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "conformance"))
from upstream import compile_module


def wasm(*args, data=None):
    return subprocess.check_output(["wasm-tools", *args], input=data)


IMPORTS = """  (import "env" "CERTORA_assert_c" (func $assert (param i32)))
  (import "env" "CERTORA_assume_c" (func $assume (param i32)))
  (import "env" "CERTORA_SOROBAN_is_auth" (func $auth (param i64) (result i64)))
  (import "x" "0" (func $compare (param i64 i64) (result i64)))
"""
ADDED_IMPORTS = IMPORTS.count("(import ")


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one {old!r}")
    return text.replace(old, new)


def find_import(wat, module, field):
    match = re.search(
        rf'\(import "{re.escape(module)}" "{re.escape(field)}" \(func (\$#func\d+)\b',
        wat,
    )
    if not match:
        raise ValueError(f"missing import {module}.{field}")
    return match[1]


def find_export(wat, name):
    match = re.search(rf'\(export "{re.escape(name)}" \(func (\$#func\d+)\)\)', wat)
    if not match:
        raise ValueError(f"missing export {name}")
    return match[1]


def func_body(wat, func_id):
    match = re.search(
        rf"^  \(func {re.escape(func_id)} .*?^  \)", wat, re.M | re.S
    )
    if not match:
        raise ValueError(f"missing function body {func_id}")
    return match[0]


def mutate_func(wat, func_id, old, new):
    body = func_body(wat, func_id)
    # Match whole instructions, independent of nesting and function index width.
    changed, count = re.subn(rf"(?m)^(\s*){re.escape(old)}$", rf"\g<1>{new}", body)
    if count != 1:
        raise ValueError(f"expected one {old!r} in {func_id}, found {count}")
    return replace_once(wat, body, changed)


def skip_host(wat, caller, host, arity):
    # Both require_auth and put_contract_data return Void (Val 2).
    return mutate_func(wat, caller, f"call {host}", "drop " * arity + "i64.const 2")


def writers(wat, entry, put):
    """Follow local calls from one export, including outlined writes."""
    bodies = {name: body for body, name in re.findall(r"(^  \(func (\$#func\d+) .*?^  \))", wat, re.M | re.S)}
    pending, visited, result = [entry], set(), set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        calls = set(re.findall(r"call (\$#func\d+)\b", bodies[name]))
        if put in calls:
            result.add(name)
        pending.extend(calls & bodies.keys())
    return result


def symbol_small(text):
    """Encode a <=9-character Soroban SymbolSmall independently of compiled WASM."""
    if not text or len(text) > 9:
        raise ValueError(f"invalid SymbolSmall: {text!r}")
    acc = 0
    for ch in text:
        if ch == "_":
            code = 1
        elif "0" <= ch <= "9":
            code = 2 + ord(ch) - ord("0")
        elif "A" <= ch <= "Z":
            code = 12 + ord(ch) - ord("A")
        elif "a" <= ch <= "z":
            code = 38 + ord(ch) - ord("a")
        else:
            raise ValueError(f"invalid SymbolSmall character: {ch!r}")
        acc = (acc << 6) | code
    return (acc << 8) | 14


def check_bodies(wat, path):
    """Every original import, export and defined body must match after relocation."""
    stripped = wasm("strip", "-d", "^name$", path)
    actual = wasm("print", "--name-unnamed", data=stripped).decode()
    before_imports = re.findall(r"^  \(import .*$", wat, re.M)
    after_imports = re.findall(r"^  \(import .*$", actual, re.M)
    if (
        len(after_imports) != len(before_imports) + ADDED_IMPORTS
        or after_imports[: len(before_imports)] != before_imports
    ):
        raise ValueError("instrumentation changed original imports")
    import_count = len(before_imports)
    bodies = r"^  \(func .*?^  \)"
    before = re.findall(bodies, wat, re.M | re.S)
    after = re.findall(bodies, actual, re.M | re.S)
    if len(after) != len(before) + 1:
        raise ValueError("unexpected function count")

    def relocate(match):
        n = int(match[1])
        return match[0] if n < import_count else f"$#func{n + ADDED_IMPORTS}"

    def relocate_comment(match):
        n = int(match[1])
        return match[0] if n < import_count else f"(;{n + ADDED_IMPORTS};)"

    for export, idx in re.findall(r'\(export "([^"]+)" \(func \$#func(\d+)\)\)', wat):
        shifted = int(idx) + ADDED_IMPORTS
        if f'(export "{export}" (func $#func{shifted}))' not in actual:
            raise ValueError(f"unexpected relocation: {export}")
    for old_body, new_body in zip(before, after[:-1]):
        expected = re.sub(r"\$#func(\d+)\b", relocate, old_body)
        expected = re.sub(r"\(;(\d+);\)", relocate_comment, expected)
        if expected != new_body:
            raise ValueError("instrumentation changed an original function body")


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate prover report field: {key}")
        result[key] = value
    return result


def prove(jar, out, name, wat, rule_name, rule, expected, check_unmodified=False):
    work = out / name
    work.mkdir()
    # Use named references so the assembler relocates direct calls and exports
    # when the verification-only imports shift defined function indices.
    marker = "  (memory" if "  (memory" in wat else "  (export"
    pos = wat.index(marker)
    instrumented = wat[:pos] + IMPORTS + wat[pos:]
    module = instrumented.rstrip()[:-1] + rule + ")\n"
    path = work / "check.wasm"
    wasm("parse", "-o", path, data=module.encode())
    wasm("validate", path)
    if check_unmodified:
        check_bodies(wat, path)
    result = subprocess.run(
        ["java", "-jar", jar, path, "-rule", rule_name],
        cwd=work,
        # Match the native runner: the JVM reporter misparses IPv6 loopback.
        env={k: v for k, v in os.environ.items() if k.lower() != "no_proxy"},
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=120,
    )
    (work / "prover.log").write_text(result.stdout)
    reports = list(work.glob("emv-*/Reports/output.json"))
    verdict = "Verified" if expected == "SUCCESS" else "Violated"
    if (
        result.returncode != (0 if expected == "SUCCESS" else 100)
        or len(reports) != 1
        or json.loads(reports[0].read_text(), object_pairs_hook=unique_fields)["rules"]
        != {rule_name: expected}
        or f"{verdict}: {rule_name}-Assertions" not in result.stdout
    ):
        raise RuntimeError(f"{name}: expected {expected}\n{result.stdout}")
    print(f"{name}: {verdict} (exit {result.returncode})", flush=True)


def reachable_rule(rule):
    return rule.rstrip()[:-1] + "    (call $assert (i32.const 0))\n  )\n"


def compile_wat(out, tag, source):
    release = compile_module(source, out / f"{tag}.wasm")
    raw = release.read_bytes()
    print(f"{tag} SHA-256: {hashlib.sha256(raw).hexdigest()}", flush=True)
    wat = wasm("print", "--name-unnamed", release).decode()
    rebuilt = wasm("parse", data=wat.encode())
    if wasm("strip", "-d", "^name$", data=rebuilt) != raw:
        raise ValueError(f"WAT round trip changed {source}")
    return wat


def run_counter_suite(jar, out, tag, source, keyed):
    wat = compile_wat(out, tag, source)
    total = find_export(wat, "total")
    increment = find_export(wat, "increment")
    auth = find_import(wat, "a", "0")
    put = find_import(wat, "l", "_")
    call_total = f"(call {total} (local.get $user))" if keyed else f"(call {total})"
    rule = f"""
  (func (export "check_increment") (param $user i64) (param $amount i32)
    (local $old i64) (local $result i64)
    (local.set $old {call_total})
    (local.set $result (call {increment} (local.get $user)
      (i64.or (i64.shl (i64.extend_i32_u (local.get $amount)) (i64.const 32)) (i64.const 4))))
    (call $assert (i64.eq
      (i64.shr_u (local.get $result) (i64.const 32))
      (i64.add (i64.shr_u (local.get $old) (i64.const 32))
               (i64.extend_i32_u (local.get $amount)))))
    (call $assert (i64.eq {call_total} (local.get $result)))
    (call $assert (i32.wrap_i64 (call $auth (local.get $user))))
  )
"""
    prove(jar, out, f"{tag}-original", wat, "check_increment", rule, "SUCCESS", True)
    prove(jar, out, f"{tag}-reachable", wat, "check_increment", reachable_rule(rule), "FAIL")
    for name, mutated in [
        ("subtract", mutate_func(wat, increment, "i64.add", "i64.sub")),
        ("skip-auth", skip_host(wat, increment, auth, 1)),
        ("skip-write", skip_host(wat, increment, put, 3)),
    ]:
        prove(jar, out, f"{tag}-{name}", mutated, "check_increment", rule, "FAIL")


def run_token_suite(jar, out):
    wat = compile_wat(out, "token", "examples/token/token.soro")
    auth = find_import(wat, "a", "0")
    put = find_import(wat, "l", "_")
    has_data = find_import(wat, "l", "0")
    get_data = find_import(wat, "l", "1")

    supply = find_export(wat, "total_supply")
    balance = find_export(wat, "balance")
    transfer = find_export(wat, "transfer")
    burn = find_export(wat, "burn")
    mint = find_export(wat, "mint")

    # Transfer shares the credit with mint and the debit with burn.
    # The remaining writes in mint and burn update the instance supply.
    moves = writers(wat, transfer, put)
    issues = writers(wat, mint, put)
    burns = writers(wat, burn, put)
    credit, = moves & issues
    debit, = moves & burns
    if credit == debit or moves != {credit, debit}:
        raise ValueError("expected distinct credit and debit helpers")
    issue, = issues - moves
    destroy, = burns - moves
    for writer in (issue, destroy):
        if f"i64.const {symbol_small('supply')}\n" not in func_body(wat, writer):
            raise ValueError(f"missing supply key in {writer}")
    # Bind the instance owner key independently from the declared storage field,
    # rather than reading it back from the compiled mint body.
    token_source = Path("examples/token/token.soro").read_text()
    if "instance owner: Address\n" not in token_source:
        raise ValueError("expected default instance owner: Address declaration")
    owner_key = symbol_small("owner")
    alt_key = symbol_small("alt")

    # Small non-negative i128 values fit in tag 11 with payload <= 2^32 - 1
    # (1099511627531 = ((2^32 - 1) << 8) | 11), keeping sums within small i128.
    transfer_rule = f"""
  (func (export "check_transfer") (param $from i64) (param $to i64) (param $other i64) (param $n i32)
    (local $a i64) (local $b i64) (local $c i64) (local $s i64) (local $delta i64)
    (call $assume (i64.eq (i64.and (local.get $from) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.eq (i64.and (local.get $to) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.eq (i64.and (local.get $other) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.ne (call $compare (local.get $from) (local.get $to)) (i64.const 0)))
    (call $assume (i64.ne (call $compare (local.get $from) (local.get $other)) (i64.const 0)))
    (call $assume (i64.ne (call $compare (local.get $to) (local.get $other)) (i64.const 0)))
    (local.set $a (call {balance} (local.get $from)))
    (local.set $b (call {balance} (local.get $to)))
    (local.set $c (call {balance} (local.get $other)))
    (local.set $s (call {supply}))
    (call $assume (i64.eq (i64.and (local.get $a) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.eq (i64.and (local.get $b) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.le_u (local.get $a) (i64.const 1099511627531)))
    (call $assume (i64.le_u (local.get $b) (i64.const 1099511627531)))
    (local.set $delta (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 8)))
    (call $assume (i64.gt_u (local.get $delta) (i64.const 0)))
    (call $assume (i64.ge_u (local.get $a) (local.get $delta)))
    (drop (call {transfer} (local.get $from) (local.get $to)
      (i64.or (local.get $delta) (i64.const 11))))
    (call $assert (i32.wrap_i64 (call $auth (local.get $from))))
    (call $assert (i64.eq (call {balance} (local.get $from)) (i64.sub (local.get $a) (local.get $delta))))
    (call $assert (i64.eq (call {balance} (local.get $to)) (i64.add (local.get $b) (local.get $delta))))
    (call $assert (i64.eq (call {balance} (local.get $other)) (local.get $c)))
    (call $assert (i64.eq (call {supply}) (local.get $s)))
  )
"""
    prove(jar, out, "token-transfer-original", wat, "check_transfer", transfer_rule, "SUCCESS", True)
    prove(jar, out, "token-transfer-reachable", wat, "check_transfer", reachable_rule(transfer_rule), "FAIL")
    prove(
        jar, out, "token-transfer-skip-auth",
        skip_host(wat, transfer, auth, 1),
        "check_transfer", transfer_rule, "FAIL",
    )
    prove(
        jar, out, "token-transfer-skip-credit",
        skip_host(wat, credit, put, 3),
        "check_transfer", transfer_rule, "FAIL",
    )

    self_rule = f"""
  (func (export "check_self_transfer") (param $user i64) (param $n i32)
    (local $a i64) (local $s i64) (local $delta i64)
    (call $assume (i64.eq (i64.and (local.get $user) (i64.const 255)) (i64.const 77)))
    (local.set $a (call {balance} (local.get $user)))
    (local.set $s (call {supply}))
    (call $assume (i64.eq (i64.and (local.get $a) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.le_u (local.get $a) (i64.const 1099511627531)))
    (local.set $delta (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 8)))
    (call $assume (i64.gt_u (local.get $delta) (i64.const 0)))
    (call $assume (i64.ge_u (local.get $a) (local.get $delta)))
    (drop (call {transfer} (local.get $user) (local.get $user)
      (i64.or (local.get $delta) (i64.const 11))))
    (call $assert (i32.wrap_i64 (call $auth (local.get $user))))
    (call $assert (i64.eq (call {balance} (local.get $user)) (local.get $a)))
    (call $assert (i64.eq (call {supply}) (local.get $s)))
  )
"""
    prove(jar, out, "token-self-transfer-original", wat, "check_self_transfer", self_rule, "SUCCESS", True)
    prove(jar, out, "token-self-transfer-reachable", wat, "check_self_transfer", reachable_rule(self_rule), "FAIL")

    burn_rule = f"""
  (func (export "check_burn") (param $from i64) (param $other i64) (param $n i32)
    (local $a i64) (local $b i64) (local $s i64) (local $delta i64)
    (call $assume (i64.eq (i64.and (local.get $from) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.eq (i64.and (local.get $other) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.ne (call $compare (local.get $from) (local.get $other)) (i64.const 0)))
    (local.set $a (call {balance} (local.get $from)))
    (local.set $b (call {balance} (local.get $other)))
    (local.set $s (call {supply}))
    (call $assume (i64.eq (i64.and (local.get $a) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.eq (i64.and (local.get $s) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.le_u (local.get $a) (i64.const 1099511627531)))
    (call $assume (i64.le_u (local.get $s) (i64.const 1099511627531)))
    (local.set $delta (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 8)))
    (call $assume (i64.gt_u (local.get $delta) (i64.const 0)))
    (call $assume (i64.ge_u (local.get $a) (local.get $delta)))
    (call $assume (i64.ge_u (local.get $s) (local.get $delta)))
    (drop (call {burn} (local.get $from) (i64.or (local.get $delta) (i64.const 11))))
    (call $assert (i32.wrap_i64 (call $auth (local.get $from))))
    (call $assert (i64.eq (call {balance} (local.get $from)) (i64.sub (local.get $a) (local.get $delta))))
    (call $assert (i64.eq (call {balance} (local.get $other)) (local.get $b)))
    (call $assert (i64.eq (call {supply}) (i64.sub (local.get $s) (local.get $delta))))
  )
"""
    prove(jar, out, "token-burn-original", wat, "check_burn", burn_rule, "SUCCESS", True)
    prove(jar, out, "token-burn-reachable", wat, "check_burn", reachable_rule(burn_rule), "FAIL")
    prove(
        jar, out, "token-burn-skip-auth",
        skip_host(wat, burn, auth, 1),
        "check_burn", burn_rule, "FAIL",
    )
    prove(
        jar, out, "token-burn-skip-supply",
        skip_host(wat, destroy, put, 3),
        "check_burn", burn_rule, "FAIL",
    )

    def build_mint_rule(extra_locals="", extra_assumes="", check_props=True):
        props = (
            f"""    (call $assert (i32.wrap_i64 (call $auth (local.get $admin))))
    (call $assert (i64.eq (call {balance} (local.get $to)) (i64.add (local.get $a) (local.get $delta))))
    (call $assert (i64.eq (call {balance} (local.get $other)) (local.get $b)))
    (call $assert (i64.eq (call {supply}) (i64.add (local.get $s) (local.get $delta))))
"""
            if check_props
            else "    (call $assert (i32.const 0))\n"
        )
        return f"""
  (func (export "check_mint") (param $to i64) (param $other i64) (param $n i32)
    (local $admin i64) (local $a i64) (local $b i64) (local $s i64) (local $delta i64){extra_locals}
    (call $assume (i64.eq (i64.and (local.get $to) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.eq (i64.and (local.get $other) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.ne (call $compare (local.get $to) (local.get $other)) (i64.const 0)))
    (call $assume (i32.wrap_i64 (call {has_data} (i64.const {owner_key}) (i64.const 2))))
    (local.set $admin (call {get_data} (i64.const {owner_key}) (i64.const 2)))
    (call $assume (i64.eq (i64.and (local.get $admin) (i64.const 255)) (i64.const 77)))
{extra_assumes}    (local.set $a (call {balance} (local.get $to)))
    (local.set $b (call {balance} (local.get $other)))
    (local.set $s (call {supply}))
    (call $assume (i64.eq (i64.and (local.get $a) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.eq (i64.and (local.get $s) (i64.const 255)) (i64.const 11)))
    (call $assume (i64.le_u (local.get $a) (i64.const 1099511627531)))
    (call $assume (i64.le_u (local.get $s) (i64.const 1099511627531)))
    (local.set $delta (i64.shl (i64.extend_i32_u (local.get $n)) (i64.const 8)))
    (call $assume (i64.gt_u (local.get $delta) (i64.const 0)))
    (drop (call {mint} (local.get $to) (i64.or (local.get $delta) (i64.const 11))))
{props}  )
"""

    mint_rule = build_mint_rule()
    mint_no_alt = build_mint_rule(
        extra_assumes=f"    (call $assume (i32.eqz (i32.wrap_i64 (call {has_data} (i64.const {alt_key}) (i64.const 2)))))\n",
    )
    alt_assumes = f"""    (call $assume (i32.wrap_i64 (call {has_data} (i64.const {alt_key}) (i64.const 2))))
    (local.set $impostor (call {get_data} (i64.const {alt_key}) (i64.const 2)))
    (call $assume (i64.eq (i64.and (local.get $impostor) (i64.const 255)) (i64.const 77)))
    (call $assume (i64.ne (call $compare (local.get $admin) (local.get $impostor)) (i64.const 0)))
"""
    mint_wrong_key_rule = build_mint_rule(" (local $impostor i64)", alt_assumes, True)
    mint_wrong_key_reachable = build_mint_rule(" (local $impostor i64)", alt_assumes, False)

    prove(jar, out, "token-mint-original", wat, "check_mint", mint_rule, "SUCCESS", True)
    prove(jar, out, "token-mint-reachable", wat, "check_mint", reachable_rule(mint_rule), "FAIL")
    prove(jar, out, "token-mint-reachable-no-alt", wat, "check_mint", reachable_rule(mint_no_alt), "FAIL")
    prove(
        jar, out, "token-mint-skip-auth",
        skip_host(wat, mint, auth, 1),
        "check_mint", mint_rule, "FAIL",
    )
    prove(
        jar, out, "token-mint-skip-supply",
        skip_host(wat, issue, put, 3),
        "check_mint", mint_rule, "FAIL",
    )
    wrong_key = mutate_func(wat, mint, f"i64.const {owner_key}", f"i64.const {alt_key}")
    prove(jar, out, "token-mint-wrong-key", wrong_key, "check_mint", mint_wrong_key_rule, "FAIL")
    prove(
        jar, out, "token-mint-wrong-key-reachable",
        wrong_key, "check_mint", mint_wrong_key_reachable, "FAIL",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jar", type=Path)
    parser.add_argument(
        "--suite",
        choices=("all", "counter", "tallies", "token"),
        default="all",
        help="contract suite to check (default: all)",
    )
    args = parser.parse_args()
    jar = args.jar.resolve(strict=True)
    digest = hashlib.sha256(jar.read_bytes()).hexdigest()
    if digest != "8eaaaf21017e9a58697d55d7a4c3a470736771a85325a21988d568ff67e9091c":
        raise ValueError(f"expected Certora Prover 8.22.0, got SHA-256 {digest}")
    root = Path("target/sunbeam").resolve()
    root.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=root))
    if args.suite in ("all", "counter"):
        run_counter_suite(jar, out, "counter", "correctness/sunbeam/counter.soro", False)
    if args.suite in ("all", "tallies"):
        run_counter_suite(jar, out, "tallies", "examples/tallies/tallies.soro", True)
    if args.suite in ("all", "token"):
        run_token_suite(jar, out)


if __name__ == "__main__":
    main()
