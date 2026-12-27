"""Run the pinned PageBook test bodies with each release WASM on SDK 30."""
import csv
from collections import defaultdict
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "conformance")]
from adapters.sdk30 import require_test_host
from compare import RUST_SHA256, SDK30_SHA256
from paired import decode, digest as sha256_digest, records, require

TARGET = ROOT / "target"
SOURCE = TARGET / "pagebook-rust"
WORK = TARGET / "pagebook-replay"
REV = "557bdd1e2fb4ba24f40bae23e083f2c5acf53da0"
WASM = TARGET / "pagebook-wasm/wasm32v1-none/release/pagebook.wasm"
SDK30 = TARGET / "pagebook-sdk30"
REFERENCE = TARGET / "pagebook-reference.wasm"
SDK30_BUILD = SDK30 / "target/wasm32v1-none/release/pagebook.wasm"
SDK30_CLI_SHA256 = "bd85a513ee90bf74dea0f4d2744ec5de3cbf17ab3a10d2fc0c9ec75d4aaa3f0a"


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, text=True, **kwargs)


def prepare():
    require(run("rustc", "--version", capture_output=True).stdout.split()[1] == "1.95.0",
            "PageBook requires Rust 1.95.0")
    if not SOURCE.exists():
        run("git", "clone", "https://github.com/tomerweller/pagebook", SOURCE)
        run("git", "checkout", "--detach", REV, cwd=SOURCE)
    if run("git", "rev-parse", "HEAD", cwd=SOURCE, capture_output=True).stdout.strip() != REV:
        raise RuntimeError(f"expected {REV} in {SOURCE}")
    if run("git", "status", "--porcelain", cwd=SOURCE, capture_output=True).stdout:
        raise RuntimeError("dirty upstream checkout")
    release(SOURCE, WASM, "27.0.6", RUST_SHA256)
    prepare_reference()
    run("cargo", "test", "--locked", "--manifest-path", SOURCE / "Cargo.toml", "-p", "pagebook", "--lib")
    run("cargo", "run", "--locked", "--", "build", HERE / "pagebook.soro",
        "--out", TARGET / "pagebook.wasm")
    return hashlib.sha256((TARGET / "pagebook.wasm").read_bytes()).hexdigest()


def prepare_reference():
    # Keep the observer and its patched host out of both release workspaces.
    SDK30.mkdir(exist_ok=True)
    for name in ("contracts", "crates"):
        if (SDK30 / name).exists():
            shutil.rmtree(SDK30 / name)
        shutil.copytree(SOURCE / name, SDK30 / name)
    (SDK30 / "Cargo.toml").write_text(sdk30_manifest())
    shutil.copy(HERE / "sdk30.lock", SDK30 / "Cargo.lock")
    # SDK 30 rejects contracttype(export = true). Publish the six public
    # storage types via their own SDK-generated XDR, independent of SDK 27.
    binaries = SDK30 / "crates/pagebook-types/src/bin"
    binaries.mkdir()
    shutil.copy(HERE / "entries.rs", binaries)
    release(SDK30, SDK30_BUILD, "30.0.0", SDK30_CLI_SHA256)
    entries = subprocess.check_output(["cargo", "run", "--locked", "-p", "pagebook-types",
                                       "--bin", "entries"], cwd=SDK30)
    reference = publish_entries(SDK30_BUILD.read_bytes(), entries)
    digest = hashlib.sha256(reference).hexdigest()
    require(digest == SDK30_SHA256, f"unexpected PageBook SDK 30 reference {digest}")
    REFERENCE.write_bytes(reference)


def publish_entries(wasm, storage):
    """Merge the storage declarations into the CLI's single contract spec."""
    def size(n):
        return bytes([n]) if n < 128 else bytes([128 | (n & 127)]) + size(n >> 7)

    spec = b"\x0econtractspecv0"
    sections = []
    cursor = 8
    while cursor < len(wasm):
        start = cursor
        cursor += 1
        length = shift = 0
        while True:
            byte = wasm[cursor]
            cursor += 1
            length |= (byte & 127) << shift
            if byte < 128:
                break
            shift += 7
        end = cursor + length
        require(end <= len(wasm), "truncated PageBook section")
        sections.append((wasm[start:end], wasm[cursor:end] if wasm[start] == 0 else b""))
        cursor = end
    public, = [data for _, data in sections if data.startswith(spec)]
    combined = public + storage
    return wasm[:8] + b"".join(
        b"\0" + size(len(combined)) + combined if data == public else raw
        for raw, data in sections
    )


def sdk30_manifest():
    return (SOURCE / "Cargo.toml").read_text().replace('soroban-sdk = "27.0.6"', 'soroban-sdk = "=30.0.0"')


def release(source, wasm, version, expected):
    target = "wasm32v1-none"
    manifest = ["--manifest-path", source / "Cargo.toml"]
    # Rust embeds the SDK's env.rs panic location in the release data
    # segment. Reproduce #96's exact path, including its length, so both
    # the binary hash and the instantiation/rent costs stay pinned.
    meta = json.loads(run("cargo", "metadata", "--locked", *manifest,
                          "--format-version=1", "--filter-platform", target,
                          capture_output=True).stdout)
    package, = [p for p in meta["packages"] if p["name"] == "soroban-sdk"]
    require(package["version"] == version, f"expected SDK {version}")
    sdk = Path(package["manifest_path"]).parent
    original = f"/home/weller/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/soroban-sdk-{version}"
    flags = f"--remap-path-prefix={sdk}={original}"
    env = dict(os.environ, CARGO_ENCODED_RUSTFLAGS=flags, CARGO_TARGET_DIR=str(wasm.parents[2]))
    if version == "30.0.0":
        # SDK 30 requires the CLI's spec processing. Keep Cargo's release
        # profile without adding a separate wasm-opt pass.
        require(run("stellar", "--version", capture_output=True).stdout.split()[1] == "30.0.1",
                "PageBook requires Stellar CLI 30.0.1")
        run("stellar", "contract", "build", "--locked", "--package", "pagebook",
            "--optimize=false", cwd=source, env=env)
    else:
        run("cargo", "build", "--locked", *manifest, "-p", "pagebook", "--release",
            "--target", target, env=env)
    digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
    require(digest == expected, f"unexpected SDK {version} release WASM {digest}")


def client(lib):
    # Forward to the actual SDK client; intercept only outside the invocation.
    code = (HERE / "observer.rs").read_text()
    methods = re.findall(r"pub fn (\w+)\(\s*env: Env,?(.*?)\)\s*(?:-> ([^{]+))?\{", lib, re.S)
    assert len(methods) == 17
    for name, params, result in methods:
        if name == "__constructor":
            continue
        fields = [p.strip().split(": ", 1) for p in params.split(",") if p.strip()]
        args = ", ".join(n for n, _ in fields)
        signature = "".join(f", {n}: &{ty}" for n, ty in fields)
        result = result.strip() or "()"
        for prefix, ty in (("", result), ("try_", f"Attempt<{result}>")):
            code += f"""
impl Client<'_> {{
    pub fn {prefix}{name}(&self{signature}) -> {ty} {{
        let before = state(&self.0.env);
        let result = self.0.{prefix}{name}({args});
        observe(&self.0.env, "{name}", before, ({args + ',' if args else ''}), &result, { 'result.is_err()' if prefix else 'false' });
        result
    }}
}}
"""
    return code


def harness():
    # Neither release build nor the native suite uses this test workspace.
    WORK.mkdir(exist_ok=True)
    meta = json.loads(run("cargo", "metadata", "--locked", "--format-version=1",
                          capture_output=True).stdout)
    host, = [Path(p["manifest_path"]).parent for p in meta["packages"]
             if p["name"] == "soroban-env-host"]
    for name, src in (("contracts", SOURCE / "contracts"), ("crates", SOURCE / "crates"),
                      ("host", host)):
        dst = WORK / name
        if dst.exists():
            shutil.rmtree(dst)
        shutil.copytree(src, dst)
    # The native store::trace is compiled out in release builds. Expose the
    # host's real recorded keys read-only, after the meter has finished.
    with (WORK / "host/src/host/data_helper.rs").open("a") as f:
        f.write("""
impl Host {
    pub fn recorded_keys(&self) -> Result<Vec<Rc<LedgerKey>>, HostError> {
        Ok(self.try_borrow_storage()?.footprint.0.iter(self.budget_ref())?
            .map(|(key, _)| key.clone()).collect())
    }
}
""")
    manifest = sdk30_manifest()
    (WORK / "Cargo.toml").write_text(manifest + '\n[patch.crates-io]\nsoroban-env-host = { path = "host" }\n')
    pkg = WORK / "contracts/pagebook"
    manifest = pkg / "Cargo.toml"
    manifest.write_text(manifest.read_text().replace('proptest = "1"', 'proptest = "=1.11.0"'))
    with (pkg / "Cargo.toml").open("a") as f:
        f.write('\nsha2 = "0.10"\nserde_json = "1"\n')
    lib = pkg / "src/lib.rs"
    (pkg / "src/observer.rs").write_text(client(lib.read_text()))
    with lib.open("a") as f:
        f.write("\n#[cfg(test)] mod observer;\n")
    for path in (pkg / "src/tests").glob("*.rs"):
        text = path.read_text()
        text = text.replace("PageBook, PageBookClient", "observer::Client")
        text = text.replace("crate::PageBookClient", "crate::observer::Client").replace("PageBookClient", "Client")
        text = text.replace("env.register(PageBook, ", "crate::observer::register(&env, ")
        text = text.replace("    crate::store::trace::stop()", """    crate::observer::record_keys(&_h.env, &_h.id);
    crate::store::trace::stop()""")
        path.write_text(text)
    lock = HERE / "replay.lock"
    require_test_host(lock)
    shutil.copy(lock, WORK / "Cargo.lock")
    result = run("cargo", "test", "--locked", "-p", "pagebook", "--lib",
                 "--no-run", "--message-format=json-render-diagnostics", cwd=WORK, stdout=subprocess.PIPE)
    exe, = [v["executable"] for v in map(json.loads, result.stdout.splitlines()) if v.get("executable")]
    return exe


METRICS = ("cpu memory disk_reads memory_reads writes disk_bytes write_bytes events_bytes "
           "persistent_ledger_bytes persistent_bumps temporary_ledger_bytes temporary_bumps "
           "fee persistent_rent temporary_rent rent_floor").split()


@dataclass
class Call:
    side: str
    wasm_sha256: str
    case: str
    ordinal: int
    method: str
    digest: str
    metrics: list[int]


def traces(path, side, expected_sha256):
    rows = defaultdict(list)
    for raw in records(path):
        call = decode(Call, raw)
        require(call.side == side, f"{path}: expected {side} side, got {call.side}")
        require(call.wasm_sha256 == expected_sha256, f"{path}: unexpected {side} WASM {call.wasm_sha256}")
        require(call.case and call.method and call.ordinal == len(rows[call.case]),
                f"{path}: unexpected {call.case} #{call.ordinal} {call.method}")
        require(len(call.metrics) == len(METRICS), f"{path}: incomplete resource vector")
        rows[call.case].append((call.method, sha256_digest(call.digest), call.metrics))
    require(rows, f"{path}: missing calls")
    return rows


# Per-test method order from the pinned upstream replay at Soro 3f957aeb,
# before the observer switched to JSONL. Thread scheduling can interleave tests.
INVENTORY = "3f821b49af0f01974d2ca8cc5542d8066e16b21d6dece1be38ecffe1b81aeca2"


def inventory(rows):
    methods = {case: [method for method, _, _ in calls] for case, calls in rows.items()}
    return hashlib.sha256(json.dumps(methods, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def mismatches(actual, upstream, reference):
    method, digest, costs = actual
    bad = []
    for side, (ref, expected, limits) in (("rust", upstream), ("sdk30", reference)):
        bad.extend(f"{side}:{m}" for m, x, y in zip(METRICS, costs, limits, strict=True) if x > y)
        if (method, digest) != (ref, expected):
            bad.append(f"{side}:trace")
    return bad


def compare(soro_sha256):
    require(len({soro_sha256, RUST_SHA256, SDK30_SHA256}) == 3, "identical PageBook executables")
    rust = traces(TARGET / "pagebook-rust.jsonl", "rust", RUST_SHA256)
    sdk30 = traces(TARGET / "pagebook-sdk30.jsonl", "sdk30", SDK30_SHA256)
    soro = traces(TARGET / "pagebook-soro.jsonl", "soro", soro_sha256)
    for side, rows in [("rust", rust), ("sdk30", sdk30), ("soro", soro)]:
        require(inventory(rows) == INVENTORY, f"{side}: upstream method inventory changed")
    failures = 0
    total = 0
    with (TARGET / "pagebook.csv").open("w") as f:
        out = csv.writer(f)
        out.writerow(["test", "index", "method", "mismatch"] +
                     [f"{m}_{side}" for side in ("soro", "rust", "sdk30") for m in METRICS])
        for case in sorted(rust):
            for i, (actual, upstream, reference) in enumerate(zip(soro[case], rust[case], sdk30[case], strict=True)):
                bad = mismatches(actual, upstream, reference)
                method = actual[0]
                costs = [*actual[2], *upstream[2], *reference[2]]
                out.writerow([case, i, method, " ".join(bad), *costs])
                total += 1
                if bad:
                    failures += 1
                    print(case, i, method, *bad, costs)
    print(f"{total} three-way upstream calls, {failures} mismatches")
    methods = {method for calls in rust.values() for method, _, _ in calls}
    return total == 10611 and len(methods) == 17 and failures == 0


def replay(exe, soro_sha256):
    passed = True
    for side, wasm in (("rust", WASM), ("sdk30", REFERENCE), ("soro", TARGET / "pagebook.wasm")):
        log = TARGET / f"pagebook-{side}.log"
        calls = log.with_suffix(".jsonl")
        calls.unlink(missing_ok=True)
        with log.open("w") as f:
            result = subprocess.run([exe, "--nocapture"], cwd=WORK, stdout=f, stderr=subprocess.STDOUT,
                                    env={**os.environ, "PAGEBOOK": str(wasm), "PAGEBOOK_CALLS": str(calls),
                                         "PAGEBOOK_SIDE": side, "PROPTEST_RNG_SEED": "557"})
        print(side, log, result.returncode)
        passed &= result.returncode == 0
        passed &= bool(re.search(r"^test result: ok\. 137 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;",
                                 log.read_text(), re.M))
    return compare(soro_sha256) and passed


if __name__ == "__main__":
    soro_sha256 = prepare()
    with (TARGET / "pagebook-local.log").open("w") as log:
        paired = subprocess.run(["python3", HERE / "compare.py", WASM, REFERENCE], stdout=log)
    if not replay(harness(), soro_sha256) or paired.returncode:
        raise SystemExit(1)
