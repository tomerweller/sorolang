"""Build the canonical and historical verifier from isolated, pinned archives."""
from contextlib import ExitStack
import difflib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import tomllib
from urllib.request import urlopen

from adapters.sdk30 import cached_crate
from scratch import build_dirs, scratch
import ultrahonk
from upstream import PINS, SHA256, ensure_source

OZ = PINS["oz"][1]
TAG = PINS["nethermind"][1]
CRATE = "ultrahonk_soroban_verifier"
OLD = "63ad166fd0d4fcecdddd094a92e496eb2d815bc1694d5f22a7aac63fc5de95d8"
NEW = SHA256["ultrahonk_crate_0_1_1"]
OUT = Path(os.environ.get("OZ_OUT", "target/oz-upgrade")).resolve()
CASE = "examples/confidential/verifier"
REGISTRY = (CASE, "openzeppelin/confidential/verifier", "ConfidentialVerifierContract",
            "confidential_verifier_example.wasm")
PROVENANCE_SHA256 = SHA256["oz_verifier_provenance"]
CANONICAL = "0.1.1"
HISTORICAL = "0.1.0"
WASM = {
    HISTORICAL: SHA256["oz_verifier_0_1_0"],
    CANONICAL: SHA256["oz_verifier_0_1_1"],
}
PATCH = "c26ce8869a90c054bf6c429d9afb2fb6b9eaa14896e727cc642a20a646ba52e4"
MATCHED = Path(__file__).resolve().parents[1] / "target/reference/matched" / CASE
LOCKS = {
    "0.1.0": "1d822b9d1428662a487ae47c1a60a11dc43a3b8372e24c04150858ba411e26f6",
    "0.1.1": "a4cd5d62d51521b438738313dbdaf60143250bf45ddbd14ba85e210b887afb92",
}
CHILDREN = {
    "auditor": SHA256["oz_auditor"],
    "compliant-token": SHA256["oz_compliant_token"],
}


def run(*args, **kwargs):
    print(*args, flush=True)
    return subprocess.check_output(args, **kwargs)


def check(condition, message):
    if not condition:
        sys.exit(message)


def digest(path):
    value = hashlib.sha256(path.read_bytes()).hexdigest()
    print(value, path, flush=True)
    return value


def verify_lock(lock, version):
    check(digest(lock) == LOCKS[version], "unexpected lock digest")
    packages = tomllib.loads(lock.read_text())["package"]
    # The wider workspace also locks SDK 26.1.0. Pin each relevant edge.
    for name in [CRATE, "stellar-confidential", "confidential-verifier-example",
                 "confidential-auditor-example", "confidential-compliant-token-example"]:
        package, = [p for p in packages if p["name"] == name]
        sdks = [d for d in package["dependencies"] if d.startswith("soroban-sdk ")]
        check(sdks == ["soroban-sdk 28.0.0"], name)
        if name == CRATE:
            check(package["version"] == version, name)


def verify_crates():
    for version, checksum, commit in [
        ("0.1.0", OLD, "9aae9581eab7bc4c69209c0322e54e119ed3180e"),
        ("0.1.1", NEW, TAG),
    ]:
        path = cached_crate(CRATE, version, checksum)
        with tarfile.open(path) as archive:
            vcs = json.load(archive.extractfile(f"{path.stem}/.cargo_vcs_info.json"))
        check(vcs["git"]["sha1"] == commit, "cached crate commit")


def upgraded(original):
    header = f'name = "{CRATE}"\nversion = "0.1.0"'.encode()
    check(original.count(header) == original.count(OLD.encode()) == 1, "unexpected lock")
    desired = original.replace(header, header[:-2] + b'1"').replace(OLD.encode(), NEW.encode())
    patch = "".join(difflib.unified_diff(
        original.decode().splitlines(True), desired.decode().splitlines(True),
        "a/Cargo.lock", "b/Cargo.lock"))
    check(hashlib.sha256(patch.encode()).hexdigest() == PATCH, "unexpected patch")
    return desired, patch


def build(repo, version, output):
    root = output / version
    root.mkdir()
    archive = root / "oz.tar"
    run("git", "--no-replace-objects", "-C", repo, "archive", OZ, "-o", archive)
    with tarfile.open(archive) as files:
        files.extractall(root, filter="data")
    archive.unlink()
    lock = root / "Cargo.lock"
    original = lock.read_bytes()
    desired = original
    if version == CANONICAL:
        desired, patch = upgraded(original)
        lock.write_bytes(desired)
        (output / "upgrade.patch").write_text(patch)
        print(patch)
    verify_lock(lock, version)
    env = dict(os.environ, CARGO_BUILD_JOBS="2", **build_dirs(root / "build"))
    run("stellar", "contract", "build", "--locked", "--manifest-path",
        root / "examples/confidential/verifier/Cargo.toml", "--out-dir", root / "wasm", env=env)
    if version == "0.1.0":
        for name, pin in CHILDREN.items():
            run("stellar", "contract", "build", "--locked", "--manifest-path",
                root / f"examples/confidential/{name}/Cargo.toml",
                "--out-dir", output / "integration", env=env)
            wasm = f"confidential_{name.replace('-', '_')}_example.wasm"
            check(digest(output / "integration" / wasm) == pin, f"{name} WASM mismatch")
    check(lock.read_bytes() == desired, "unexpected lockfile change")
    check(digest(root / "wasm/confidential_verifier_example.wasm") == WASM[version], "WASM mismatch")
    # Later checks read the source tree and WASM files only.
    shutil.rmtree(root / "build")


def verify_registry(entries):
    # The upstream lock still needs the yanked historical control. Keep
    # checking its archive and require the canonical release to be available.
    releases = sorted((e["vers"], e["cksum"], e["yanked"])
                      for e in entries if "-" not in e["vers"])
    check(releases == [(HISTORICAL, OLD, True), (CANONICAL, NEW, False)],
          "review registry versions, checksums and yank status")


def verify_inputs(output):
    if not Path("target/nethermind").exists():
        run("git", "clone", "--depth=1", "--branch", ultrahonk.TAG,
            ultrahonk.REPO, "target/nethermind")
    check(run("git", "-C", "target/nethermind", "rev-parse",
              f"{CRATE}-v0.1.1^{{commit}}").strip().decode() == TAG, "tag mismatch")
    index = output / "registry.jsonl"
    if index.exists():
        data = index.read_bytes()
    else:
        with urlopen(f"https://index.crates.io/ul/tr/{CRATE}", timeout=60) as response:
            data = response.read()
    verify_registry(json.loads(line) for line in data.splitlines())
    if not index.exists():
        index.write_bytes(data)


def provenance():
    return {
        "case": CASE, "oz_revision": OZ, "canonical": CANONICAL, "historical": HISTORICAL,
        "label": "local upgrade", "crate": CRATE, "tag_commit": TAG,
        "crate_sha256": {HISTORICAL: OLD, CANONICAL: NEW}, "patch_sha256": PATCH,
        "lock_sha256": LOCKS, "wasm_sha256": WASM, "protocol": 28,
        "rust": "1.95.0", "stellar_cli": "30.0.1", "sdk": "28.0.0",
        "build": "stellar contract build --locked --manifest-path examples/confidential/verifier/Cargo.toml",
    }


def destinations():
    return {HISTORICAL: MATCHED / "historical/0.1.0/reference.wasm",
            CANONICAL: MATCHED / "upstream.wasm"}


def provenance_bytes():
    data = (json.dumps(provenance(), indent=2) + "\n").encode()
    check(hashlib.sha256(data).hexdigest() == PROVENANCE_SHA256, "OZ selector pin drift")
    return data


def require_regular(path):
    check(path.is_file() and path.resolve() == path.absolute(), f"missing or linked file: {path}")


def canonical_reference():
    # Compare the same bytes as the Rust harness. JSON equality alone would
    # accept duplicate keys or a different serialization of the provenance.
    metadata = MATCHED / "provenance.json"
    require_regular(metadata)
    check(metadata.read_bytes() == provenance_bytes(), "incorrect OZ verifier provenance")
    for version, path in destinations().items():
        require_regular(path)
        check(digest(path) == WASM[version], f"OZ {version} reference mismatch")
    return destinations()[CANONICAL]


def select_registry(case, name, symbol, artifact, revision):
    """Only the verifier may use this pin; partial matches must never fall back."""
    request = (case, name, symbol, artifact)
    if not any(a == b for a, b in zip(request, REGISTRY, strict=True)):
        return None
    check(request == REGISTRY and revision == OZ, "OZ verifier identity mismatch")
    return check_retained()


def check_retained():
    """Offline check of the installed selector against the independent build outputs."""
    reference = canonical_reference()
    for version in WASM:
        root = OUT / version
        for path, pin in [(root / "Cargo.lock", LOCKS[version]),
                          (root / "wasm" / REGISTRY[3], WASM[version])]:
            require_regular(path)
            check(digest(path) == pin, f"{version}: retained build mismatch")
    lock, patch = upgraded((OUT / HISTORICAL / "Cargo.lock").read_bytes())
    check(lock == (OUT / CANONICAL / "Cargo.lock").read_bytes(), "changed dependency graph")
    require_regular(OUT / "upgrade.patch")
    check(patch.encode() == (OUT / "upgrade.patch").read_bytes(), "wrong patch")
    return reference


def adopt(repo, output):
    verify_crates()
    for name, pin in CHILDREN.items():
        wasm = f"confidential_{name.replace('-', '_')}_example.wasm"
        check(digest(output / "integration" / wasm) == pin, f"{name} WASM mismatch")
    # Compare the entire archived source, not just the workspace manifest.
    source = run("git", "--no-replace-objects", "-C", repo, "archive", OZ)
    with tarfile.open(fileobj=io.BytesIO(source)) as archive:
        files = {m.name: archive.extractfile(m).read() for m in archive if m.isfile()}
    desired, patch = upgraded(files["Cargo.lock"])
    check((output / "upgrade.patch").read_bytes() == patch.encode(), "wrong patch")
    outputs = {}
    for version, dest in destinations().items():
        root = output / version
        actual = {str(p.relative_to(root)) for base in root.iterdir() if base.name not in ("build", "wasm")
                  for p in ([base] if base.is_file() else base.rglob("*")) if p.is_file()}
        check(actual == files.keys(), f"{version}: source inventory drift: {actual ^ files.keys()}")
        for name, original in files.items():
            expected = desired if version == CANONICAL and name == "Cargo.lock" else original
            path = root / name
            check(not path.is_symlink() and path.read_bytes() == expected, f"{version}: drift in {name}")
        verify_lock(root / "Cargo.lock", version)
        data = (root / "wasm" / REGISTRY[3]).read_bytes()
        check(hashlib.sha256(data).hexdigest() == WASM[version], f"{version} WASM mismatch")
        outputs[dest] = data
    outputs[MATCHED / "provenance.json"] = provenance_bytes()
    # A cache restored from an older pin may contain stale or partial files.
    # Validate the whole pair and every destination before replacing any file.
    for dest in outputs:
        check(dest.resolve() == dest.absolute() and (not dest.exists() or dest.is_file()),
              f"linked or non-regular reference: {dest}")
    for dest, data in outputs.items():
        if dest.exists() and dest.read_bytes() == data:
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest.parent) as tmp:
            pending = Path(tmp) / dest.name
            pending.write_bytes(data)
            pending.replace(dest)
    print("canonical local upgrade:", canonical_reference())


def install(output):
    if not OUT.exists():
        output.rename(OUT)
        return
    # Only replace build outputs. OUT can also hold locally installed proof tools.
    # Keep previous entries in the scratch directory until every rename succeeds.
    with ExitStack() as rollback:
        for path in sorted(output.iterdir()):
            dest = OUT / path.name
            if dest.exists() or dest.is_symlink():
                old = dest.rename(output.parent / path.name)
                rollback.callback(old.rename, dest)
            path.rename(dest)
            rollback.callback(dest.rename, path)
        rollback.pop_all()


def prepare(rebuild=False):
    repo = ensure_source("oz")
    if not rebuild and all((OUT / p).exists() for p in (*WASM, "integration", "upgrade.patch")):
        verify_inputs(OUT)
        adopt(repo, OUT)
        return
    check(run("rustc", "-V").startswith(b"rustc 1.95.0 "), "need Rust 1.95.0")
    check(run("stellar", "version").startswith(b"stellar 30.0.1 "), "need CLI 30.0.1")
    with scratch("build-oz-upgrade", OUT.parent) as tmp:
        output = tmp / "next"
        output.mkdir()
        verify_inputs(output)
        for version in WASM:
            build(repo, version, output)
        adopt(repo, output)
        install(output)


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        print("Verified selector:", check_retained())
    else:
        check(len(sys.argv) == 1, "usage: oz_upgrade.py [--check]")
        prepare()
