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
from adapters.sdk30 import release_env, require_test_host
from compare import RUST_SHA256, SDK30_SHA256
from measurements import RESOURCE_FIELDS
from paired import check_costs, decode, digest as sha256_digest, records, require
from scratch import build_dirs, scratch
from suites import attempt, evidence_path, passed_tests
from upstream import compile_module, ensure_source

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
    soro = compile_module(HERE / "pagebook.soro", tree / "pagebook.wasm")
    return rust, reference, soro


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
    env = release_env(output, remap=[(sdk, original)])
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
    require(len(methods) == 17, "unexpected PageBook method inventory")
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
        check_costs(call.metrics, f"{path}: {call.case} #{call.ordinal} {call.method}")
        rows[call.case].append((call.method, sha256_digest(call.digest), call.metrics))
    require(rows, f"{path}: missing calls")
    return rows


# Per-test method order from the pinned upstream replay at Soro 3f957aeb,
# before the observer switched to JSONL. Thread scheduling can interleave tests.
INVENTORY = "3f821b49af0f01974d2ca8cc5542d8066e16b21d6dece1be38ecffe1b81aeca2"
# Both Rust releases replayed independently with the observer at 91738993.
TRACE = "ebd3d272feb6ed3d49ae673c80c7c7cd57f2bb209e435090aeef83a8a3233a95"
REFERENCE_TRACES = {
    "rust": "994c6fed71f88190805688376ad4aa1b5948c9a6753d4e0ad7e0820b5aefc020",
    "sdk30": "b3f6d3e2e2845c3f8409bf64efb21f554b87d6485a668d89572875c238cdf84c",
}


def fingerprint(rows):
    return hashlib.sha256(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def inventory(rows):
    return fingerprint({case: [method for method, _, _ in calls] for case, calls in rows.items()})


def observations(rows):
    return fingerprint({case: [(method, digest) for method, digest, _ in calls] for case, calls in rows.items()})


def mismatches(actual, upstream, reference):
    method, digest, costs = actual
    bad = []
    for side, (ref, expected, limits) in (("rust", upstream), ("sdk30", reference)):
        bad.extend(f"{side}:{m}" for m, x, y in zip(RESOURCE_FIELDS, costs, limits, strict=True) if x > y)
        if (method, digest) != (ref, expected):
            bad.append(f"{side}:trace")
    return bad


def compare(evidence, soro_sha256):
    require(len({soro_sha256, RUST_SHA256, SDK30_SHA256}) == 3, "identical PageBook executables")
    journals, errors = {}, []
    for side, digest in (("rust", RUST_SHA256), ("sdk30", SDK30_SHA256), ("soro", soro_sha256)):
        with attempt(errors, f"{side} journal"):
            rows = traces(evidence / f"pagebook-{side}.jsonl", side, digest)
            require(inventory(rows) == INVENTORY, f"{side}: upstream method inventory changed")
            journals[side] = rows
    if errors:
        raise ExceptionGroup("invalid PageBook journals", errors)
    rust, sdk30, soro = journals["rust"], journals["sdk30"], journals["soro"]
    failures = 0
    total = 0
    with (evidence / "pagebook.csv").open("x") as f:
        out = csv.writer(f)
        out.writerow(["test", "index", "method", "mismatch"] +
                     [f"{m}_{side}" for side in ("soro", "rust", "sdk30") for m in RESOURCE_FIELDS])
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
    # Preserve the per-operation comparison even if all three runs drift
    # together, or the live Rust costs no longer reproduce the ceilings.
    for side, rows in journals.items():
        with attempt(errors, f"{side} trace"):
            require(observations(rows) == TRACE, f"{side}: upstream observations changed")
        if side in REFERENCE_TRACES:
            with attempt(errors, f"{side} reference"):
                require(fingerprint(rows) == REFERENCE_TRACES[side], f"{side}: reference trace or costs changed")
    if errors:
        raise ExceptionGroup("changed PageBook observations", errors)
    print(f"{total} three-way upstream calls, {failures} mismatches")
    methods = {method for calls in rust.values() for method, _, _ in calls}
    return total == 10611 and len(methods) == 17 and failures == 0


def test_names(command, cwd, env, log):
    # Keep Cargo diagnostics in the log and parse only the libtest stream.
    with log.open("x") as out:
        result = subprocess.run(command, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=out)
        out.write(result.stdout)
    result.check_returncode()
    names = set(passed_tests(result.stdout))
    print(f"{log}: {len(names)} tests passed", flush=True)
    require(len(names) == 137, f"{log}: expected 137 tests")
    return names


def replay(tree, evidence, rust, reference, soro, soro_sha256):
    failures = []
    with attempt(failures, "local PageBook comparison"):
        with (evidence / "pagebook-local.log").open("x") as log:
            subprocess.run([sys.executable, HERE / "compare.py", rust, reference,
                            soro_sha256, evidence / "pagebook-local.jsonl"], stdout=log, check=True)
    # The method journal covers 124 tests. Compare all 137, including those
    # that exercise only native helpers, against the pinned unmodified crate.
    native = None
    with attempt(failures, "native PageBook tests"):
        native = test_names(
            ["cargo", "test", "--locked", "--manifest-path", SOURCE / "Cargo.toml", "-p", "pagebook", "--lib"],
            ROOT, dict(os.environ, **build_dirs(tree / "rust")), evidence / "pagebook-native.log")
    work = tree / "observer"
    with attempt(failures, "PageBook observer"):
        exe = harness(work)
        for side, wasm in (("rust", rust), ("sdk30", reference), ("soro", soro)):
            log = evidence / f"pagebook-{side}.log"
            with attempt(failures, str(log)):
                env = dict(os.environ, PAGEBOOK=str(wasm), PAGEBOOK_CALLS=str(log.with_suffix(".jsonl")),
                           PAGEBOOK_SIDE=side, PROPTEST_RNG_SEED="557")
                names = test_names([exe, "--show-output"], work, env, log)
                if native is not None:
                    require(names == native, f"{side}: changed upstream tests: {sorted(names ^ native)}")
    with attempt(failures, "PageBook calls"):
        require(compare(evidence, soro_sha256), "incomplete or mismatched PageBook calls")
    if failures:
        raise ExceptionGroup("PageBook replay failed", failures)


if __name__ == "__main__":
    with evidence_path("pagebook") as evidence, scratch("build-pagebook", TARGET) as tree:
        rust, reference, soro = prepare(tree)
        soro_sha256 = hashlib.sha256(soro.read_bytes()).hexdigest()
        replay(tree, evidence, rust, reference, soro, soro_sha256)
