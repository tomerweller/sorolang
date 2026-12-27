"""Build and authenticate the upstream UltraKeccak wrapper and proof fixtures."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen

from upstream import PINS, ROOT, SHA256

TARGET = ROOT / "target"
REPO = f"https://github.com/{PINS['nethermind'][0]}.git"
NAME = "ultrahonk_soroban_verifier"
VERSION = "0.1.1"
TAG = f"{NAME}-v{VERSION}"
REV = PINS["nethermind"][1]
CRATE = SHA256["ultrahonk_crate_0_1_1"]
WASM = SHA256["ultrahonk_reference"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def authenticate(repo):
    with urlopen(f"https://index.crates.io/ul/tr/{NAME}", timeout=60) as index:
        rows = [json.loads(line) for line in index]
    stable = max((r for r in rows if not r["yanked"] and "-" not in r["vers"]),
                 key=lambda r: tuple(map(int, r["vers"].split("."))))
    print("latest stable:", stable["vers"], stable["cksum"])
    require(any(r["vers"] == VERSION and not r["yanked"] and r["cksum"] == CRATE
                for r in rows), "missing or changed sparse-index pin")
    with urlopen(f"https://static.crates.io/crates/{NAME}/{NAME}-{VERSION}.crate",
                 timeout=60) as response:
        blob = response.read()
    require(hashlib.sha256(blob).hexdigest() == CRATE, "crate digest mismatch")
    prefix = f"{NAME}-{VERSION}/"
    with tarfile.open(fileobj=io.BytesIO(blob)) as archive:
        def read(path):
            return archive.extractfile(prefix + path).read()
        vcs = json.loads(read(".cargo_vcs_info.json"))
        require(vcs == {"git": {"sha1": REV}, "path_in_vcs": "crates/ultrahonk-soroban-verifier"},
                "crate source revision mismatch")
        src = repo / vcs["path_in_vcs"]
        files = {p.relative_to(src).as_posix() for p in (src / "src").rglob("*") if p.is_file()}
        require(files == {p[len(prefix):] for p in archive.getnames() if p.startswith(prefix + "src/")},
                "source inventory mismatch")
        for path in files | {"LICENSE-MIT", "VERIFIER_PROVENANCE.md", "Cargo.toml"}:
            published = "Cargo.toml.orig" if path == "Cargo.toml" else path
            require(read(published) == (src / path).read_bytes(), f"crate differs: {path}")


def build_sdk30(repo, out):
    """Build the same release profile from an isolated archive, retaining the SDK 28 WASM."""
    lock = (ROOT / "conformance/adapters/locks/nethermind.lock").read_bytes()
    require(hashlib.sha256(lock).hexdigest() == SHA256["ultrahonk_sdk30_lock"],
            "SDK 30 lock mismatch")
    with tempfile.TemporaryDirectory(dir=TARGET) as tmp:
        tree = Path(tmp)
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "--no-replace-objects", "-C", repo, "archive", REV],
                           stdout=archive, check=True)
            archive.seek(0)
            with tarfile.open(fileobj=archive) as tar:
                tar.extractall(tree, filter="data")
        manifest = tree / "Cargo.toml"
        old = 'soroban-sdk = { version = "28.0.0", default-features = false }'
        original = manifest.read_text()
        require(original.count(old) == 1, "unexpected Nethermind SDK declaration")
        manifest.write_text(original.replace(old, old.replace("28.0.0", "=30.0.0")))
        (tree / "Cargo.lock").write_bytes(lock)
        subprocess.run(["stellar", "contract", "build", "--locked", "--manifest-path",
                        tree / "contracts/rs-soroban-ultrahonk/Cargo.toml", "--out-dir", tree / "wasm"],
                       env=dict(os.environ, CARGO_BUILD_JOBS="2",
                                CARGO_TARGET_DIR=str(TARGET / "nethermind-build-sdk30")), check=True)
        wasm = tree / "wasm/rs_soroban_ultrahonk.wasm"
        require(hashlib.sha256(wasm.read_bytes()).hexdigest() == SHA256["ultrahonk_sdk30"]
                and (tree / "Cargo.lock").read_bytes() == lock, "SDK 30 reference drift")
        wasm.replace(out / "sdk30.wasm")


def main():
    TARGET.mkdir(exist_ok=True)
    repo = TARGET / "nethermind"
    if not repo.exists():
        subprocess.run(["git", "clone", "--depth=1", "--branch", TAG, REPO, repo], check=True)
    require(run("git", "ls-remote", REPO, f"refs/tags/{TAG}^{{}}").split()[0] == REV,
            "upstream tag moved")
    require(run("git", "rev-parse", "HEAD", cwd=repo) == REV and
            not run("git", "status", "--porcelain", cwd=repo), "unexpected checkout")
    authenticate(repo)
    require(run("rustc", "--version").startswith("rustc 1.95.0 "), "use Rust 1.95.0")
    require("30.0.1" in run("stellar", "--version").splitlines()[0], "use Stellar CLI 30.0.1")
    out = TARGET / "nethermind-reference"
    subprocess.run(["stellar", "contract", "build", "--locked", "--manifest-path",
                    repo / "contracts/rs-soroban-ultrahonk/Cargo.toml", "--out-dir", out],
                   env=dict(os.environ, CARGO_BUILD_JOBS="2",
                            CARGO_TARGET_DIR=str(TARGET / "nethermind-build")), check=True)
    require(hashlib.sha256((out / "rs_soroban_ultrahonk.wasm").read_bytes()).hexdigest() == WASM,
            "reference WASM digest mismatch")
    build_sdk30(repo, out)


if __name__ == "__main__":
    main()
