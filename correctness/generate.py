"""Generate paired entry programs outside the compiler and build the SDK side."""
from hashlib import sha256
from pathlib import Path
import random
import subprocess
import shutil
import sys

root = Path("target/generated")
root.mkdir(parents=True, exist_ok=True)
expected = ["primitives", *(f"batch{batch}" for batch in range(100))]
stamp_path = root / ".stamp"
stamp = "\n".join([
    subprocess.check_output(["rustc", "--version"], text=True).strip(),
    subprocess.check_output(["stellar", "--version"], text=True).strip(),
    sha256(Path(__file__).read_bytes()).hexdigest(),
    sha256(Path("Cargo.lock").read_bytes()).hexdigest(),
]) + "\n"
if (
    "--force" not in sys.argv[1:]
    and stamp_path.exists()
    and stamp_path.read_text() == stamp
    and all((root / "wasm" / f"{name}.wasm").exists() and (root / name / "pair.soro").exists() for name in expected)
):
    sys.exit(0)

members = []
ops = {"+": "add", "-": "sub", "*": "mul", "/": "div"}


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
    for fn, ty, expr, reference in programs:
        signature = f"pub fn {fn}(a: {ty}, b: {ty}) -> {ty}"
        rust += f"{signature} {{ {reference} }}\n"
        soro += f"{signature} {{ return {expr} }}\n"
    (path / "lib.rs").write_text(rust + "}\n")
    (path / "pair.soro").write_text(soro + "}\n")


package("primitives", [
    (method + ty, ty, f"a {op} b", f"a.checked_{method}(b).unwrap()")
    for ty in ("u32", "i128") for op, method in ops.items()
])
for batch in range(100):
    programs = []
    for i in range(100):
        seed = batch * 100 + i
        rng = random.Random(seed)
        expr = reference = rng.choice(["a", "b"])
        for _ in range(rng.randrange(1, 5)):
            op = rng.choice(list(ops))
            rhs = rng.choice(["a", "b", str(rng.randrange(1, 101))])
            expr = f"({expr} {op} {rhs})"
            reference = f"{reference}.checked_{ops[op]}({rhs}).unwrap()"
        programs.append((f"p{i}", "u32",
                         f"if a < b {{ {expr} }} else {{ {seed} }}",
                         f"if a < b {{ {reference} }} else {{ {seed} }}"))
    package(f"batch{batch}", programs)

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
subprocess.run(["stellar", "contract", "build", "--out-dir", "wasm", "-q"],
               cwd=root, check=True)
stamp_path.write_text(stamp)
