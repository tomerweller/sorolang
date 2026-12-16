"""Build every characterized Soroswap release inventory from locked sources."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from upstream import PINS, REFERENCE, ROOT, artifact_stamp, cache_matches, ensure_source, extract_archive, tool_stamp

PROFILES = ("legacy", "first", "second")
WRAPPER = ROOT / "conformance/soroswap_rustc.py"
MANIFEST = ROOT / "conformance/soroswap-markers.txt"


def inputs(source, rows, manifest):
    revision = PINS["soroswap"][1]
    pins = {}
    for line in manifest.splitlines():
        if line.startswith("#"):
            continue
        case, rev, sdk, lock, *digests = line.split("\t")
        if case in pins or rev != revision or len(digests) != len(PROFILES):
            raise SystemExit(f"Invalid Soroswap pin: {case}")
        pins[case] = sdk, lock, dict(zip(PROFILES, digests, strict=True))
    if len(rows) != 5 or len(pins) != 5 or set(pins) != {case for case, _, _ in rows}:
        raise SystemExit("Expected exactly five matching Soroswap cases")
    for case, path, _ in rows:
        sdk, lock, _ = pins[case]
        data = (source / "contracts" / Path(path).stem / "Cargo.lock").read_bytes()
        packages = tomllib.loads(data.decode())["package"]
        versions = [p["version"] for p in packages if p["name"] == "soroban-sdk"]
        expected = "22.0.3" if case == "soroswap_library" else "20.2.0"
        if sha256(data).hexdigest() != lock or versions != [sdk] or sdk != expected:
            raise SystemExit(f"{case}: unexpected Cargo.lock or SDK")
        print(f"{case}: {revision} SDK {sdk} Cargo.lock {lock}")
    return {case: digests for case, (_, _, digests) in pins.items()}


def output(case, profile):
    # Keep the original legacy build at the path used by correctness replay.
    name = "reference" if profile == "legacy" else profile
    return REFERENCE / "matched" / case / f"{name}.wasm"


def verify(path, expected):
    digest = sha256(path.read_bytes()).hexdigest()
    print(f"{path.parent.name}/{path.name}: SHA-256 {digest}", flush=True)
    if digest != expected:
        raise SystemExit(f"{path}: expected {expected}")
    subprocess.run(["wasm-tools", "validate", path], check=True)


def build(rows):
    for program, version in (("rustc", "1.95.0"), ("cargo", "1.95.0"),
                             ("stellar", "30.0.1"), ("wasm-tools", "1.264.0")):
        actual = subprocess.check_output([program, "--version"], text=True).splitlines()[0]
        if actual.split()[:2] != [program, version]:
            raise SystemExit(f"Expected {program} {version}, got {actual}")
        print(actual)
    manifest = MANIFEST.read_text()
    pins = inputs(ensure_source("soroswap"), rows, manifest)
    stamp = tool_stamp(PINS["soroswap"][1], rows, manifest, sha256(WRAPPER.read_bytes()).hexdigest(),
                       sha256(Path(__file__).read_bytes()).hexdigest())
    REFERENCE.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
        for profile in PROFILES:
            paths = [output(case, profile) for case, _, _ in rows]
            key = stamp + profile + "\n"
            if not all(cache_matches(p.with_suffix(".revision"), key + p.parent.name + "\n", [p])
                       for p in paths):
                # Distinct path crates force Cargo to rerun rustc for each
                # inventory while allowing reuse of locked registry dependencies.
                source = Path(tmp) / profile
                extract_archive("soroswap", source)
                compile_contracts(source, Path(tmp) / "target", rows, profile)
            for path in paths:
                case = path.parent.name
                verify(path, pins[case][profile])
                path.with_suffix(".revision").write_text(artifact_stamp(key + case + "\n", [path]))


def compile_contracts(source, target, rows, profile):
    env = {**os.environ, "RUSTFLAGS": "--cap-lints=warn", "RUSTC_WRAPPER": str(WRAPPER),
           "SORO_SWAP_INVENTORY": profile}
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    # Only SDK 22.0.3 embeds the Cargo registry path in this suite. Reproduce
    # the panic location in all three original library artifacts on CI too.
    home = Path(env.get("CARGO_HOME") or Path.home() / ".cargo").resolve()
    remap = f"--remap-path-prefix={home}=/home/weller/.cargo"
    library_env = {**env, "CARGO_ENCODED_RUSTFLAGS": f"--cap-lints=warn\x1f{remap}"}
    for case, path, artifact in rows:
        crate = source / "contracts" / Path(path).stem
        subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none",
                        "--target-dir", target], cwd=crate, check=True,
                       env=library_env if case == "soroswap_library" else env)
        wasm = target / "wasm32v1-none/release" / f"{artifact}.wasm"
        # contractimport! uses fixed paths from the pre-wasm32v1 build.
        imports = crate / "target/wasm32-unknown-unknown/release"
        imports.mkdir(parents=True, exist_ok=True)
        name = "soroswap_factory.optimized.wasm" if case == "soroswap_factory" else wasm.name
        shutil.copyfile(wasm, imports / name)
        dest = output(case, profile)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, dest)
