"""Build protocol references, including all three upstream Votes profiles."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

PINS = {
    "reflector": ("reflector-network/reflector-contract", "b006d297ac1a11dbf97de5f74b9e45dac1acb14a"),
    "governor": ("script3/soroban-governor", "a2ac6de81055be5bd13e31f922c9546309bfdb8a"),
}
ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "target/reference"
ROWS = [line.split() for line in (ROOT / "conformance/protocol-tests.txt").read_text().splitlines()]


def source(suite):
    repo, rev = PINS[suite]
    tree = REF / f"{suite}-{rev}"
    if not (tree / "Cargo.toml").exists():
        tree.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q"], cwd=tree, check=True)
        subprocess.run(["git", "fetch", "--depth=1", f"https://github.com/{repo}.git", rev], cwd=tree, check=True)
        subprocess.run(["git", "checkout", "--detach", rev], cwd=tree, check=True)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=tree, text=True).strip() != rev:
        raise RuntimeError(f"{tree}: unexpected source revision")
    subprocess.run(["git", "diff", "--quiet", "HEAD"], cwd=tree, check=True)
    return tree


def build(suite):
    rows = [(case, artifact, REF / "matched" / case / "reference.wasm")
            for case, _, artifact in ROWS if case.startswith(suite + "_")]
    revision = hashlib.sha256(Path(__file__).read_bytes() + repr(ROWS).encode()).hexdigest()
    if all(out.exists() and out.with_suffix(".revision").exists()
           and out.with_suffix(".revision").read_text() == revision for _, _, out in rows):
        return
    tree = source(suite)
    release = tree / "target/wasm32v1-none/release"
    if suite == "reflector":
        subprocess.run(["stellar", "contract", "build", "--locked"], cwd=tree, check=True)
    else:
        # Governor imports the bonding client at compile time.
        rows.sort(key=lambda row: row[0] == "governor_core")
    for case, artifact, out in rows:
        wasm = release / f"{artifact}.wasm"
        if suite == "governor":
            package = {"governor_core": "soroban-governor", "governor_subcall": "mock-subcall"}.get(case, "soroban-votes")
            features = {"governor_admin": "clawback", "governor_token": "sep-0041"}.get(case)
            args = ["--no-default-features", "--features", features] if features else []
            subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none",
                            "-p", package, *args], cwd=tree, check=True)
            wasm = release / (package.replace("-", "_") + ".wasm")
            if case == "governor_bonding":
                imports = tree / "target/wasm32-unknown-unknown/release"
                imports.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(wasm, imports / wasm.name)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, out)
        out.with_suffix(".revision").write_text(revision)


if __name__ == "__main__":
    for name in sys.argv[1:] or PINS:
        build(name)
