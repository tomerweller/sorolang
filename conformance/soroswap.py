"""Build every characterized Soroswap release inventory from locked sources."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

from upstream import PINS, REFERENCE, ROOT, artifact_stamp, cache_matches, ensure_source, extract_archive, tool_stamp

PROFILES = ("legacy", "first", "second")
WRAPPER = ROOT / "conformance/soroswap_rustc.py"
MANIFEST = ROOT / "conformance/soroswap-markers.txt"
SDK30 = MANIFEST.with_name("soroswap-sdk30.txt")
LOCK = MANIFEST.with_name("soroswap-sdk30.lock")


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


def output(case, profile, sdk30=True):
    if sdk30:
        name = "reference" if profile == "legacy" else profile
    else:
        name = "upstream" if profile == "legacy" else f"upstream-{profile}"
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
    sdk_manifest = SDK30.read_text()
    sdk_pins = {}
    for line in sdk_manifest.splitlines():
        case, *digests = line.split("\t")
        if (case in sdk_pins or len(digests) != len(PROFILES)
                or not all(re.fullmatch("[0-9a-f]{64}", d) for d in digests)):
            raise SystemExit(f"Invalid Soroswap SDK 30 pin: {case}")
        sdk_pins[case] = dict(zip(PROFILES, digests, strict=True))
    if sdk_pins.keys() != pins.keys():
        raise SystemExit("Expected matching Soroswap SDK 30 cases")
    stamp = tool_stamp(PINS["soroswap"][1], rows, manifest, sha256(WRAPPER.read_bytes()).hexdigest(),
                       sha256(Path(__file__).read_bytes()).hexdigest())
    REFERENCE.mkdir(parents=True, exist_ok=True)
    build_profiles(rows, pins, stamp, False)
    build_profiles(rows, sdk_pins, stamp + sdk_manifest + sha256(LOCK.read_bytes()).hexdigest(), True)


def build_profiles(rows, pins, stamp, sdk30):
    with tempfile.TemporaryDirectory(dir=REFERENCE) as tmp:
        for profile in PROFILES:
            paths = [output(case, profile, sdk30) for case, _, _ in rows]
            key = stamp + profile + "\n"
            if not all(cache_matches(p.with_suffix(".revision"), key + p.parent.name + "\n", [p])
                       for p in paths):
                # Each inventory gets fresh sources and shares registry builds.
                source = Path(tmp) / profile
                extract_archive("soroswap", source)
                compile_contracts(source, Path(tmp) / "target", rows, profile, sdk30)
            for path in paths:
                case = path.parent.name
                verify(path, pins[case][profile])
                path.with_suffix(".revision").write_text(artifact_stamp(key + case + "\n", [path]))


def locked_crate(home, crate, name):
    packages = tomllib.loads((crate / "Cargo.lock").read_text())["package"]
    package, = [p for p in packages if p["name"] == name]
    archive = f"{name}-{package['version']}.crate"

    def cached():
        return next((p for p in home.glob(f"registry/cache/*/{archive}")
                     if sha256(p.read_bytes()).hexdigest() == package["checksum"]), None)

    path = cached()
    if path is None:
        subprocess.run(["cargo", "fetch", "--locked", "--target", "wasm32v1-none"],
                       cwd=crate, check=True)
        path = cached()
    if path is None:
        raise SystemExit(f"Missing or corrupt pinned {archive}")
    return path


def prepare_sdk30(source, home):
    crates = source / "contracts"
    # The router depends on the published 0.3.0, not the checkout's 2.0.0.
    router = crates / "router"
    path = locked_crate(home, router, "soroswap-library")
    with tarfile.open(path) as tar:
        tar.extractall(crates, filter="data")
    (crates / path.stem).rename(crates / "router-library")

    # SDK 30 removed TokenUtils.events(). Compile the exact original event
    # helpers against SDK 30 to retain the topics and payloads of both tokens.
    for file in ("token/src/contract.rs", "pair/src/soroswap_pair_token/contract.rs"):
        path = crates / file
        archive = locked_crate(home, crates / Path(file).parts[0], "soroban-token-sdk")
        with tarfile.open(archive) as tar:
            events = tar.extractfile(f"{archive.stem}/src/event.rs").read()
        path.with_name("token_events.rs").write_bytes(events)
        # The newer trait requires MuxedAddress. Keep the Address ABI.
        text = path.read_text().replace("use soroban_sdk::token::{self, Interface as _};", "")
        text = text.replace("impl token::Interface for ", "impl ").replace("\n    fn ", "\n    pub fn ")
        text = text.replace("use soroban_token_sdk::TokenUtils;", '#[path = "token_events.rs"] mod token_events;')
        path.write_text(re.sub(r"TokenUtils::new\(&e\)\s*\.events\(\)", "token_events::Events::new(&e)", text))

    for manifest in crates.glob("*/Cargo.toml"):
        text = manifest.read_text()
        for version in ("20.2.0", "20.0.0", "22.0.0-rc.2.1"):
            text = text.replace(f'"{version}"', '"=30.0.0"')
        manifest.write_text(text.replace('soroswap-library = "0.3.0"',
                                         'soroswap-library = { path = "../router-library" }'))
    # A shared workspace keeps all five contracts on a single SDK lock.
    # The pinned release profiles differ only in overflow checking.
    release = (crates / "token/Cargo.toml").read_text().split("[profile.release]", 1)[1]
    (crates / "Cargo.toml").write_text(
        '[workspace]\nresolver="2"\nmembers=["token","library","pair","factory","router"]\n'
        'exclude=["router-library"]\n[profile.release]' + release)
    shutil.copyfile(LOCK, crates / "Cargo.lock")
    for file in ("factory/src/pair.rs", "router-library/src/tokens.rs"):
        path = crates / file
        path.write_text(path.read_text().replace("sha256(&salt)", "sha256(&salt).into()"))

    path = router / "src/lib.rs"
    path.write_text(path.read_text().replace("use soroban_sdk::token::Client as TokenClient;", """
#[soroban_sdk::contractclient(name = "TokenClient")]
trait Token {
    fn transfer(e: Env, from: Address, to: Address, amount: i128);
}"""))


def compile_contracts(source, target, rows, profile, sdk30=False):
    env = {**os.environ, "RUSTFLAGS": "--cap-lints=warn", "RUSTC_WRAPPER": str(WRAPPER),
           "SORO_SWAP_INVENTORY": profile}
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    # Only SDK 22.0.3 embeds the Cargo registry path in this suite. Reproduce
    # the panic location in all three original library artifacts on CI too.
    home = Path(env.get("CARGO_HOME") or Path.home() / ".cargo").resolve()
    remap = f"--remap-path-prefix={home}=/home/weller/.cargo"
    library_env = {**env, "CARGO_ENCODED_RUSTFLAGS": f"--cap-lints=warn\x1f{remap}"}
    if sdk30:
        prepare_sdk30(source, home)
        del env["RUSTFLAGS"]
        env.update(CARGO_TARGET_DIR=str(target), CARGO_BUILD_BUILD_DIR=str(target),
                   CARGO_BUILD_RUSTFLAGS="--cap-lints=warn")
        # The router's 0.3.0 dependency also emits soroswap_library.wasm.
        # Cargo can otherwise reuse it as the 2.0.0 contract in the next
        # profile. Rebuild workspace members in our private target directory
        # so rustc also sees each profile's crate identities.
        subprocess.run(["cargo", "clean", "--locked", "--workspace", "--release",
                        "--target", "wasm32v1-none"], cwd=source / "contracts", check=True, env=env)
    for case, path, artifact in rows:
        crate = source / "contracts" / Path(path).stem
        if sdk30:
            original = tomllib.loads((crate / "Cargo.toml").read_text())["profile"]["release"]
            # CLI 30 requires a checked workspace manifest. Restore the
            # pinned Cargo release default for pair and router explicitly.
            env["CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS"] = str(original.get("overflow-checks", False)).lower()
            subprocess.run(["stellar", "contract", "build", "--locked", "--optimize=false"],
                           cwd=crate, check=True, env=env)
        else:
            subprocess.run(["cargo", "build", "--locked", "--release", "--target", "wasm32v1-none",
                            "--target-dir", target], cwd=crate, check=True,
                           env=library_env if case == "soroswap_library" else env)
        wasm = target / "wasm32v1-none/release" / f"{artifact}.wasm"
        # contractimport! uses fixed paths from the pre-wasm32v1 build.
        imports = crate / "target/wasm32-unknown-unknown/release"
        imports.mkdir(parents=True, exist_ok=True)
        name = "soroswap_factory.optimized.wasm" if case == "soroswap_factory" else wasm.name
        shutil.copyfile(wasm, imports / name)
        dest = output(case, profile, sdk30)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm, dest)
