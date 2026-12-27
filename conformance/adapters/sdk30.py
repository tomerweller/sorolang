"""Temporarily rebind upstream contracts and test clients to the locked SDK 30."""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tomllib

from scratch import fresh


LOCKS = Path(__file__).parent / "locks"
VOTES = "packages/governance/votes"


def pins(suite, role):
    path = LOCKS.parents[1] / f"{suite}-{role}.txt"
    result = {}
    for row in path.read_text().splitlines():
        case, digest = row.split("\t")
        if not case or case in result or not re.fullmatch("[0-9a-f]{64}", digest):
            raise SystemExit(f"{path}: invalid or duplicate pin: {row}")
        result[case] = digest
    return result


def verify(wasm, expected):
    actual = sha256(wasm.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"{wasm}: digest {actual} does not match {expected}")


def build_wasm(manifest, output, env=None):
    subprocess.run(["stellar", "contract", "build", "--locked", "--manifest-path",
                    manifest, "--out-dir", output, "-q"], env=env, check=True)
    package = tomllib.loads(manifest.read_text())["package"]["name"]
    wasm = output / (package.replace("-", "_") + ".wasm")
    subprocess.run(["wasm-tools", "validate", wasm], check=True)
    return wasm


def require_test_host(lock):
    packages = tomllib.loads(lock.read_text())["package"]
    for name, expected in (("soroban-sdk", "30.0.0"), ("soroban-env-host", "30.0.1")):
        versions = [p["version"] for p in packages if p["name"] == name]
        if versions != [expected]:
            raise RuntimeError(f"{lock}: expected {name} {expected}, got {versions}")


def sdk_manifest(text):
    # SDK 30 removed the experimental SDK 26 spec-shaking feature.
    text = text.replace('"experimental_spec_shaking_v2",', '').replace('"experimental_spec_shaking_v2"', '')
    # Handle workspace declarations and Cargo's normalized crate manifests.
    return re.sub(
        r'(?m)^(soroban-sdk = (?:\{ version = )?|\[(?:workspace\.|dev-)?dependencies\.soroban-sdk\]\nversion = )'
        r'"(?:=?26\.1\.0|20\.5\.0|28(?:\.0\.0)?)"', r'\1"=30.0.0"', text)


def test_dependency(tree, dep):
    """Recompile a locked client or helper with the workspace's Env type."""
    package = dep["name"]
    directory = f"{package}-{dep['version']}"
    root = tree / "sdk-deps"
    # Each tree is a fresh archive. The OZ suite shares it across cases.
    if not (root / directory).exists():
        home = Path(os.getenv("CARGO_HOME", Path.home() / ".cargo"))
        cache = home / "registry/cache"
        pattern = f"*/{directory}.crate"
        if not any(cache.glob(pattern)):
            subprocess.run(["cargo", "fetch", "--locked"], cwd=tree, check=True)
        archive, = cache.glob(pattern)
        if sha256(archive.read_bytes()).hexdigest() != dep["checksum"]:
            raise RuntimeError(f"{directory}: source checksum mismatch")
        with tarfile.open(archive) as tar:
            tar.extractall(root, filter=fresh)
        manifest = root / directory / "Cargo.toml"
        manifest.write_text(sdk_manifest(manifest.read_text()))
    return f'\n[patch.crates-io.{package}]\npath = "sdk-deps/{directory}"\n'


def test_manifests(tree, name):
    manifest = tree / "Cargo.toml"
    paths = [manifest]
    if name == "groth16_verifier":
        paths.extend((tree / "contracts").glob("*/Cargo.toml"))
    if name == "oz":
        paths.append(tree / "examples/upgradeable/v1/Cargo.toml")
    changes = {path: sdk_manifest(path.read_text()) for path in paths}
    lock = tree / "Cargo.lock"
    resolved = (LOCKS / f"{name}.lock").read_text()
    packages = tomllib.loads(lock.read_text())["package"]
    # Every registry crate that directly depends on the old SDK must share
    # SDK 30 with the contract, including the pinned v1 token libraries.
    for dep in packages:
        deps = dep.get("dependencies", [])
        if "source" not in dep or not any(d.split()[0] == "soroban-sdk" for d in deps):
            continue
        changes[manifest] += test_dependency(tree, dep)
        if dep["name"] == "ultrahonk_soroban_verifier":
            # The isolated registry replay uses the audited lock-only update.
            header = 'name = "ultrahonk_soroban_verifier"\nversion = '
            version = dep["version"]
            resolved = resolved.replace(header + '"0.1.0"', header + f'"{version}"')
    changes[lock] = resolved
    return changes


@contextmanager
def test_host(tree, name):
    """Restore the upstream graph after each SDK 30 build or test."""
    changes = test_manifests(tree, name)
    originals = {path: path.read_bytes() for path in changes}
    try:
        for path, text in changes.items():
            path.write_text(text)
        require_test_host(tree / "Cargo.lock")
        yield
    finally:
        for path, data in originals.items():
            path.write_bytes(data)
