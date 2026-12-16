"""Build and authenticate the upstream UltraKeccak wrapper and proof fixtures."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "target"
REPO = "https://github.com/NethermindEth/rs-soroban-ultrahonk.git"
NAME = "ultrahonk_soroban_verifier"
VERSION = "0.1.1"
TAG = f"{NAME}-v{VERSION}"
REV = "f512c202db5cadf564e79cb07319aea43f3aac8b"
CRATE = "eb5b0a7f232fb1c91704ef94834fa795b46422cf543fed3392c46011eb7cda13"
WASM = "6bd583d3e403b43bafd0194247bd1dab8ce7311622a5b8cc02c0e762131502c4"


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


if __name__ == "__main__":
    main()
