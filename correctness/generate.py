"""Generate paired entry programs outside the compiler and build the SDK side."""
from hashlib import sha256
import os
from pathlib import Path
import random
import subprocess
import shutil
import sys

os.chdir(Path(__file__).resolve().parents[1])
sys.path.insert(0, str(Path("conformance").resolve()))
from scratch import build_dirs, scratch
from upstream import artifact_stamp, cache_matches, tool_stamp

root = Path("target/generated")
root.mkdir(parents=True, exist_ok=True)
expected = ["primitives", *(f"batch{batch}" for batch in range(100))]
stamp_path = root / ".stamp"
stamp = tool_stamp(sha256(Path(__file__).read_bytes()).hexdigest(), sha256(Path("Cargo.lock").read_bytes()).hexdigest())
outputs = [path for name in expected for path in (root / "wasm" / f"{name}.wasm", root / name / "pair.soro")]
if "--force" not in sys.argv[1:] and cache_matches(stamp_path, stamp, outputs):
    sys.exit(0)

stamp_path.unlink(missing_ok=True)
members = []
ops = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}
# Keep the host's u32 ABI. The 256-bit cases use at most two operations on
# u32-sized operands, so even a triple product fits the native Rust oracle.
conversions = {
    "u32": ("{}", "{}"),
    "i32": ("{} as i32", "{} as u32"),
    "u64": ("{} as u64", "{} as u32"),
    "i64": ("{} as i64", "{} as u32"),
    "u128": ("{} as u128", "{} as i128 as u32"),
    "i128": ("{} as i128", "{} as u32"),
    "u256": ("{} as u256", "{} as u128 as i128 as u32"),
    "i256": ("{} as i256", "{} as i128 as u32"),
}


def program(seed, seen):
    rng = random.Random(seed)
    # Four sets of typed probes per module; the rest exercise the u32 ABI directly.
    slot = seed % 25
    ty = tuple(conversions)[slot] if slot < len(conversions) else "u32"
    widen, narrow = conversions[ty]
    native = ty.replace("256", "128")
    while True:
        first = rng.choice("ab")
        expr = widen.format(first)
        reference = first if ty == "u32" else f"{native}::try_from({first}).unwrap()"
        depth = 2 if ty.endswith("256") else rng.randrange(2, 5)
        for _ in range(depth):
            op = rng.choice(list(ops))
            rhs = rng.choice(["a", "b", str(rng.randrange(1, 101))])
            operand = widen.format(rhs) if rhs.isalpha() else rhs + ty
            arg = f"{native}::try_from({rhs}).unwrap()" if rhs.isalpha() and ty != "u32" else rhs
            expr = f"({expr} {op} {operand})"
            reference = f"{reference}.checked_{ops[op]}({arg}).unwrap()"
        if expr not in seen:
            seen.add(expr)
            break
    expr = narrow.format(expr)
    if ty != "u32":
        reference = f"u32::try_from({reference}).unwrap()"
    if seed % 10 == 0:
        expr = f"repeat(a % 5, {expr}, step)"
        reference = f"{{ let mut n = {reference}; for i in 0..a % 5 {{ n = n.checked_add(i).unwrap(); }} n }}"
    return (f"p{seed % 100}", "u32",
            f"if a < b {{ {expr} }} else {{ {seed} }}",
            f"if a < b {{ {reference} }} else {{ {seed} }}")


def package(name, programs):
    members.append(name)
    path = root / name
    path.mkdir(exist_ok=True)
    (path / "Cargo.toml").write_text(f"""[package]
name = "{name}"
version = "0.0.0"
edition = "2021"
[lib]
path = "lib.rs"
crate-type = ["cdylib"]
[dependencies]
soroban-sdk = "=30.0.0"
""")
    rust = "#![no_std]\n#[soroban_sdk::contract] pub struct Pair;\n#[soroban_sdk::contractimpl] impl Pair {\n"
    soro = "contract Pair {\n"
    if name != "primitives":
        soro += "view fn step(n: u32, i: u32) -> u32 { return n + i }\n"
    for fn, ty, expr, reference in programs:
        signature = f"{fn}(a: {ty}, b: {ty}) -> {ty}"
        rust += f"pub fn {signature} {{ {reference} }}\n"
        soro += f"pub fn {signature} {{ return {expr} }}\n"
    (path / "lib.rs").write_text(rust + "}\n")
    (path / "pair.soro").write_text(soro + "}\n")


package("primitives", [
    (method + ty, ty, f"a {op} b", f"a.checked_{method}(b).unwrap()")
    for ty in ("u32", "i128") for op, method in ops.items() if op != "%"
])
seen = set()
for batch in range(100):
    package(f"batch{batch}", [program(batch * 100 + i, seen) for i in range(100)])

(root / "Cargo.toml").write_text(f"""[workspace]
resolver = "2"
members = {members!r}
[profile.release]
opt-level = "s"
strip = "symbols"
overflow-checks = true
panic = "abort"
""")
shutil.copy("Cargo.lock", root / "Cargo.lock")
with scratch("build-generated", root.parent.resolve()) as work:
    subprocess.run(["stellar", "contract", "build", "--out-dir", "wasm", "-q"],
                   cwd=root, env=dict(os.environ, **build_dirs(work)), check=True)
stamp_path.write_text(artifact_stamp(stamp, outputs))
