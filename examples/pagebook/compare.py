"""Run the repository's paired host checks against a PageBook SDK WASM."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "conformance"))
from paired import read_runs, report, require

RUST_SHA256 = "06636e91fa4b50a8f38e7c0942acd1616102cf8a8888dd4f2d26f41771614e1b"


def sparse():
    # Exact histories from the additional #96 run. The maker alternates
    # between selling and buying, with orders in price priority order.
    histories = json.loads(Path(__file__).with_name("sparse.json").read_text())
    assert len(histories) == 24
    for i, (orders, cancellations, takes) in enumerate(histories):
        assert (len(orders), len(cancellations), len(takes)) == (20, 4, 10)
        maker = str(bool(i % 2)).lower()
        taker = str(not i % 2).lower()
        yield f'test "pagebook::random{i}" {{'
        yield """
    mock auth
    let maker = address(1)
    let taker = address(2)
    init(address(3), address(4))
    let base = asset(hex("0000000161616100000000000000000000000000000000000000000000000000000000000000000000000004"), 0)
    let quote = asset(hex("0000000161616100000000000000000000000000000000000000000000000000000000000000000000000005"), 0)
    assert create_market(base, quote, 1u64, 1u64, 1, 4194304, 0, 1u64, 100u64) == 0
    invoke_at(base, 'mint', maker, 3i128)
    invoke_at(quote, 'mint', taker, 20000000i128)
    let f = PlaceFlags(post_only: false, fill_or_kill: false, no_rest: false)
    let ioc = PlaceFlags(post_only: false, fill_or_kill: false, no_rest: true)
    invoke_at(base, 'mint', maker, 5000000000i128)
    invoke_at(quote, 'mint', maker, 5000000000i128)
    invoke_at(base, 'mint', taker, 5000000000i128)
    invoke_at(quote, 'mint', taker, 5000000000i128)"""
        for nonce, (tick, qty) in enumerate(orders):
            yield f"_ = place(maker,0,{maker},{tick},{qty}u64,{tick},{nonce}u64,f)"
        for nonce in cancellations:
            yield f"_ = settle(maker,0,{nonce}u64)"
        for tick, qty, start in takes:
            yield f"_ = quote_place(0,{taker},{tick},{qty}u64)"
            yield f"_ = place(taker,0,{taker},{tick},{qty}u64,{start},0u64,ioc)"
            yield f"_ = best(0,{maker})"
        yield "}"


def local_run(path, work, soro_sha256):
    run, = read_runs(path, ("protocol",), "", root=work)
    # read_runs binds every call to the inventory's ordered implementation pair.
    module, = run.inventory.modules
    require(module.protocol == 27, "unexpected local PageBook module protocol")
    require((module.soro, module.sdk) == (soro_sha256, RUST_SHA256),
            "unexpected local PageBook WASM hashes")
    return run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wasm", type=Path)
    reference = parser.parse_args().wasm.resolve(strict=True)
    root = Path(__file__).resolve().parents[2]
    build = subprocess.check_output(
        ["cargo", "test", "--locked", "--lib", "--no-run", "--message-format=json-render-diagnostics"],
        cwd=root, text=True,
    )
    (runner,) = [
        row["executable"] for row in map(json.loads, build.splitlines())
        if row.get("executable") and row["target"]["name"] == "soro"
    ]
    # The meter resolves both its inventory and its artifacts from cwd.
    # Keep this optional comparison independent of the protocol benchmarks.
    (root / "target").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / "target") as tmp:
        work = Path(tmp)
        book = work / "examples/pagebook"
        book.mkdir(parents=True)
        (book / "pagebook.soro").symlink_to(root / "examples/pagebook/pagebook.soro")
        matched = work / "target/reference/matched/pagebook"
        matched.mkdir(parents=True)
        (matched / "reference.wasm").symlink_to(reference)
        (work / "conformance").mkdir()
        suite = book / "pagebook.test.soro"
        suite.write_text((root / "examples/pagebook/pagebook.test.soro").read_text()
                         + "\n" + "\n".join(sparse()))
        count = sum(line.startswith("test ") for line in suite.read_text().splitlines())
        (work / "conformance/protocol-tests.txt").write_text(
            f"pagebook\tpagebook/pagebook.soro\t{count}\n"
        )
        path = root / "target/pagebook-local.jsonl"
        path.unlink(missing_ok=True)
        subprocess.run(
            [runner, "test_runner::meter::pagebook_replay_wasm", "--exact", "--ignored"],
            cwd=work, check=True,
        )
        soro_sha256 = hashlib.sha256((work / "target/pagebook-27.wasm").read_bytes()).hexdigest()
        subprocess.run(
            [runner, "test_runner::meter::protocol_invocations", "--exact", "--ignored", "--nocapture"],
            cwd=work, check=True,
            env={**os.environ, "SORO_STRICT_PARITY": "1", "SORO_METER_EVIDENCE": str(path)},
        )
        run = local_run(path, work, soro_sha256)
        rows = [c for c in run.calls if not c.deployment and c.case == "pagebook"]
        paired = {c.scenario for c in rows}
        if not count or len(paired) != count:
            raise SystemExit(f"Expected {count} PageBook cases, compared {len(paired)}")
        if len(rows) < 1605 or sum(c.scenario.startswith("pagebook::random") for c in rows) != 1320:
            raise SystemExit("Missing PageBook invocations")
        report(run)


if __name__ == "__main__":
    main()
