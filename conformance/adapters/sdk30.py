"""Temporarily rebind upstream contracts and test clients to the locked SDK 30."""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tomllib

from scratch import build_dirs, fresh
from upstream import artifact_stamp, cache_matches


LOCKS = Path(__file__).parent / "locks"


def pin_rows(text, source, *, metadata=0, digests=1):
    """Read a case, optional release metadata, then a fixed number of SHA-256s."""
    result = {}
    for row in text.splitlines():
        if row.startswith("#"):
            continue
        case, *values = row.split("\t")
        if (not case or case in result or len(values) != metadata + digests
                or not all(re.fullmatch("[0-9a-f]{64}", d) for d in values[metadata:])):
            raise SystemExit(f"{source}: invalid or duplicate pin: {row}")
        result[case] = values
    if not result:
        raise SystemExit(f"{source}: empty pin inventory")
    return result


def pins(path, *metadata):
    rows = pin_rows(path.read_text(), path, metadata=len(metadata))
    for case, values in rows.items():
        if tuple(values[:-1]) != metadata:
            raise SystemExit(f"{path}: unexpected revision or SDK for {case}")
    return {case: values[-1] for case, values in rows.items()}


def verify(wasm, expected, source="WASM"):
    actual = sha256(wasm.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"{source}: {wasm}: digest {actual}, expected {expected}")


@contextmanager
def pinned_outputs(source, outputs, expected, revision):
    """Rebuild a whole profile on a miss. Only stamp a fully verified profile."""
    if len(outputs) != len(expected) or {case for case, _ in outputs} != expected.keys():
        raise SystemExit(f"{source}: wrong contract inventory")
    stamps = [(wasm.with_suffix(".revision"), revision + f"{wasm.stem}\n{case}\n", wasm)
              for case, wasm in outputs]
    cached = all(cache_matches(path, key, [wasm]) for path, key, wasm in stamps)
    yield not cached
    for case, wasm in outputs:
        verify(wasm, expected[case], source)
        print(f"{case}/{wasm.name}: SHA-256 {expected[case]}", flush=True)
    if not cached:
        for path, key, wasm in stamps:
            path.write_text(artifact_stamp(key, [wasm]))


def cargo_home():
    return Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo").resolve()


def release_env(target=None, *, remap=(), flags=()):
    """Use only the pinned release flags, including paths embedded in panic locations."""
    env = os.environ.copy()
    if "CARGO_HOME" in env:
        env["CARGO_HOME"] = str(cargo_home())
    for key in ("RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(key, None)
    if target is not None:
        env.update(build_dirs(target))
    if flags or remap:
        paths = [f"--remap-path-prefix={src}={dest}" for src, dest in remap]
        env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join([*flags, *paths])
    return env


def build_wasm(manifest, output, target=None):
    subprocess.run(["stellar", "contract", "build", "--locked", "--manifest-path",
                    manifest, "--out-dir", output, "-q"], env=release_env(target), check=True)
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
        r'"(?:=?26\.1\.0|20\.5\.0|22\.0\.1|28(?:\.0\.0)?)"', r'\1"=30.0.0"', text)


def cached_crate(name, version, checksum, *, tree=None):
    """Select pinned bytes across Cargo's registry indexes and mirrors."""
    cache = cargo_home() / "registry/cache"
    archive = f"{name}-{version}.crate"

    def find():
        return next((p for p in cache.glob(f"*/{archive}")
                     if sha256(p.read_bytes()).hexdigest() == checksum), None)

    path = find()
    if path is None and tree is not None:
        subprocess.run(["cargo", "fetch", "--locked"], cwd=tree, check=True)
        path = find()
    if path is None:
        raise SystemExit(f"Missing or corrupt pinned {archive}")
    return path


def test_dependency(tree, dep):
    """Recompile a locked client or helper with the workspace's Env type."""
    package = dep["name"]
    directory = f"{package}-{dep['version']}"
    root = tree / "sdk-deps"
    # Each tree is a fresh archive. The OZ suite shares it across cases.
    if not (root / directory).exists():
        archive = cached_crate(package, dep["version"], dep["checksum"], tree=tree)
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
