"""Keep the Blend v2.0.0 releases and build the same contracts with SDK 30."""
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib
from urllib.request import urlopen

from adapters.sdk30 import require_test_host
from upstream import PINS, REFERENCE as out, extract_archive

MODULES = {"factory": "pool-factory", "backstop": "backstop", "pool": "pool"}
HERE = Path(__file__).parent


def manifest(file, sdk):
    pins = {}
    for row in (HERE / file).read_text().splitlines():
        if row.startswith("#"):
            continue
        case, revision, version, digest = row.split("\t")
        module = case.removeprefix("blend/")
        if (case != f"blend/{module}" or module in pins or revision != PINS["blend"][1]
                or version != sdk or not re.fullmatch("[0-9a-f]{64}", digest)):
            raise SystemExit(f"invalid Blend pin: {case}")
        pins[module] = digest
    if pins.keys() != MODULES.keys():
        raise SystemExit("unexpected Blend inventory")
    return pins


def matches(path, digest):
    return path.is_file() and sha256(path.read_bytes()).hexdigest() == digest


def fetch(url, path, digest):
    if not matches(path, digest):
        with urlopen(url, timeout=60) as response:
            data = response.read()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"unexpected digest: {url}")
        path.write_bytes(data)


def adapt(tree):
    # The four published crates require SDK 22. Use their exact sources from
    # Blend's lock and change the SDK dependency in the isolated copy only.
    packages = tomllib.loads((tree / "Cargo.lock").read_text())["package"]
    deps = ["soroban-fixed-point-math", "sep-40-oracle", "sep-41-token", "blend-contract-sdk"]
    for name in deps:
        pkg, = [p for p in packages if p["name"] == name]
        stem = f"{name}-{pkg['version']}"
        archive = out / f"{stem}.crate"
        fetch(f"https://static.crates.io/crates/{name}/{archive.name}", archive, pkg["checksum"])
        with tarfile.open(archive) as tar:
            tar.extractall(tree, filter="data")
        (tree / stem).rename(tree / name)
        text = (tree / name / "Cargo.toml.orig").read_text().split("[dev-dependencies]")[0]
        (tree / name / "Cargo.toml").write_text(
            re.sub("soroban-sdk = .*", "soroban-sdk = {workspace=true}", text))

    # This client already inherits the workspace SDK.
    client, = [p for p in packages if p["name"] == "moderc3156"]
    revision = client["source"].split("#")[1]
    repo = out / "blend-xycloans"
    subprocess.run(["git", "init", "-q", repo], check=True)
    if subprocess.run(["git", "cat-file", "-e", revision], cwd=repo).returncode:
        subprocess.run(["git", "fetch", "--depth=1", "https://github.com/xycloo/xycloans",
                        revision], cwd=repo, check=True)
    data = subprocess.check_output(["git", "archive", revision, "moderc3156"], cwd=repo)
    with tarfile.open(fileobj=BytesIO(data)) as tar:
        tar.extractall(tree, filter="data")

    # Retain the complete release profile, including overflow checks.
    workspace = tree / "Cargo.toml"
    text = re.sub(r"members = .*?\]", 'members = ["pool-factory", "backstop", "pool"]',
                  workspace.read_text(), flags=re.S).replace('"22.0.7"', '"=30.0.0"')
    for name in [*deps, "moderc3156"]:
        header = f"[workspace.dependencies.{name}]"
        text = re.sub(re.escape(header) + r"\n[^\[]+", f'{header}\npath = "{name}"\n', text)
    workspace.write_text(text)
    for name in MODULES.values():
        manifest = tree / name / "Cargo.toml"
        manifest.write_text(manifest.read_text().split("[dev-dependencies]")[0])
        for path in (tree / name / "src/dependencies").glob("*.rs"):
            path.write_text(path.read_text().replace("wasm32-unknown-unknown", "wasm32v1-none"))
    shutil.copyfile(HERE / "blend-sdk30.lock", tree / "Cargo.lock")


def build(tree, pins):
    extract_archive("blend", tree)
    adapt(tree)
    # Follow the upstream Makefile: import unoptimized dependencies in order.
    for module, name in MODULES.items():
        subprocess.run(["stellar", "contract", "build", "--locked", "--package", name,
                        "--optimize=false"], cwd=tree, check=True,
                       env=dict(os.environ, CARGO_TARGET_DIR=str(tree / "target")))
        raw = tree / "target/wasm32v1-none/release" / (name.replace("-", "_") + ".wasm")
        wasm = tree / f"blend_{module}.wasm"
        subprocess.run(["stellar", "contract", "optimize", "--wasm", raw, "--wasm-out", wasm],
                       check=True)
        if not matches(wasm, pins[module]):
            raise SystemExit(f"{module}: unexpected SDK 30 digest {sha256(wasm.read_bytes()).hexdigest()}")
    for module in MODULES:
        wasm = tree / f"blend_{module}.wasm"
        wasm.replace(out / wasm.name)


def main():
    require_test_host(HERE / "blend-sdk30.lock")
    out.mkdir(parents=True, exist_ok=True)
    base = f"https://github.com/{PINS['blend'][0]}/releases/download"
    for module, digest in manifest("blend-release.txt", "22.0.7").items():
        name = MODULES[module]
        fetch(f"{base}/v2.0.0_{name}_cli22.0.1/{name}_v2.0.0.wasm",
              out / f"blend_release_{module}.wasm", digest)
    pins = manifest("blend-markers.txt", "30.0.0")
    if not all(matches(out / f"blend_{m}.wasm", d) for m, d in pins.items()):
        with tempfile.TemporaryDirectory(dir=out, prefix="blend-sdk30-") as temp:
            build(Path(temp), pins)


if __name__ == "__main__":
    main()
