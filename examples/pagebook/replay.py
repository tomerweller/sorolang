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
from scratch import build_dirs, scratch
from upstream import ensure_source

TARGET = ROOT / "target"
SOURCE = TARGET / "pagebook-rust"


def run(*args, cwd=ROOT, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, text=True, **kwargs)


def prepare(tree):
    require(run("rustc", "--version", capture_output=True).stdout.split()[1] == "1.95.0",
            "PageBook requires Rust 1.95.0")
    ensure_source("pagebook", SOURCE)
    rust = release(SOURCE, tree / "rust", "27.0.6", RUST_SHA256)
    # Keep the observer and its patched host out of both release workspaces.
    sdk30 = tree / "sdk30"
    copy_workspace(sdk30)
    shutil.copy(HERE / "sdk30.lock", sdk30 / "Cargo.lock")
    reference = release(sdk30, sdk30 / "target", "30.0.0", SDK30_SHA256)
    run("cargo", "test", "--locked", "--manifest-path", SOURCE / "Cargo.toml", "-p", "pagebook", "--lib",
        env=dict(os.environ, **build_dirs(tree / "rust")))
    run("cargo", "run", "--locked", "--", "build", HERE / "pagebook.soro",
        "--out", TARGET / "pagebook.wasm")
    return rust, reference, hashlib.sha256((TARGET / "pagebook.wasm").read_bytes()).hexdigest()


def copy_workspace(work):
    for name in ("contracts", "crates"):
        shutil.copytree(SOURCE / name, work / name)
    manifest = (SOURCE / "Cargo.toml").read_text().replace('soroban-sdk = "27.0.6"', 'soroban-sdk = "=30.0.0"')
    (work / "Cargo.toml").write_text(manifest)


def release(source, output, version, expected):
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
    env = dict(os.environ, CARGO_ENCODED_RUSTFLAGS=flags, **build_dirs(output))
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
    wasm = output / target / "release/pagebook.wasm"
    digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
    require(digest == expected, f"unexpected SDK {version} release WASM {digest}")
    return wasm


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


def harness(work):
    # Neither release build nor the native suite uses this test workspace.
    copy_workspace(work)
    meta = json.loads(run("cargo", "metadata", "--locked", "--format-version=1",
                          capture_output=True).stdout)
    host, = [Path(p["manifest_path"]).parent for p in meta["packages"]
             if p["name"] == "soroban-env-host"]
    shutil.copytree(host, work / "host")
    # The native store::trace is compiled out in release builds. Expose the
    # host's real recorded keys read-only, after the meter has finished.
    with (work / "host/src/host/data_helper.rs").open("a") as f:
        f.write("""
impl Host {
    pub fn recorded_keys(&self) -> Result<Vec<Rc<LedgerKey>>, HostError> {
        Ok(self.try_borrow_storage()?.footprint.0.iter(self.budget_ref())?
            .map(|(key, _)| key.clone()).collect())
    }
}
""")
    with (work / "Cargo.toml").open("a") as f:
        f.write('\n[patch.crates-io]\nsoroban-env-host = { path = "host" }\n')
    pkg = work / "contracts/pagebook"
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
    shutil.copy(lock, work / "Cargo.lock")
    result = run("cargo", "test", "--locked", "-p", "pagebook", "--lib",
                 "--no-run", "--message-format=json-render-diagnostics", cwd=work, stdout=subprocess.PIPE,
                 env=dict(os.environ, **build_dirs(work / "target")))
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


def replay(work, rust, reference, soro_sha256):
    exe = harness(work)
    passed = True
    for side, wasm in (("rust", rust), ("sdk30", reference), ("soro", TARGET / "pagebook.wasm")):
        log = TARGET / f"pagebook-{side}.log"
        calls = log.with_suffix(".jsonl")
        calls.unlink(missing_ok=True)
        with log.open("w") as f:
            result = subprocess.run([exe, "--nocapture"], cwd=work, stdout=f, stderr=subprocess.STDOUT,
                                    env={**os.environ, "PAGEBOOK": str(wasm), "PAGEBOOK_CALLS": str(calls),
                                         "PAGEBOOK_SIDE": side, "PROPTEST_RNG_SEED": "557"})
        print(side, log, result.returncode)
        passed &= result.returncode == 0
        passed &= bool(re.search(r"^test result: ok\. 137 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;",
                                 log.read_text(), re.M))
    return compare(soro_sha256) and passed


if __name__ == "__main__":
    with scratch("build-pagebook", TARGET) as tree:
        rust, reference, soro_sha256 = prepare(tree)
        with (TARGET / "pagebook-local.log").open("w") as log:
            paired = subprocess.run([sys.executable, HERE / "compare.py", rust, reference], stdout=log)
        if not replay(tree / "observer", rust, reference, soro_sha256) or paired.returncode:
            raise SystemExit(1)
