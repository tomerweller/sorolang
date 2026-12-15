"""Measure artifact replay and separately count kernel-checked compositions."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import composition, execution
else:
    import composition
    import execution


SORO = "target/debug/soro"
REPORT = Path("target/verification/translation.json")
BASELINE = Path("lean/replayed-examples.txt")
COMPOSED = Path("lean/composed-examples.txt")
CORPUS = Path("lean/example-corpus.sha256")


def original_sources(sources):
    """Keep the denominator independent of additions and coverage changes."""
    expected = {}
    for line in CORPUS.read_text().splitlines():
        digest, name = line.split("  ", 1)
        if name in expected:
            raise SystemExit(f"Duplicate corpus path: {name}")
        expected[name] = digest
    if len(expected) != 125:
        raise SystemExit("Expected 125 original example contracts")
    missing = sorted(expected.keys() - set(map(str, sources)))
    if missing:
        raise SystemExit(f"Missing original examples: {missing}")
    changed = [name for name, digest in expected.items()
               if sha256(Path(name).read_bytes()).hexdigest() != digest]
    if changed:
        raise SystemExit(f"Changed original examples: {changed}")
    return set(expected)


def check(source):
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "plain.wasm"
        artifact = Path(tmp) / "checked.wasm"
        build = [SORO, "build", source, "--protocol", "30", "--out"]
        subprocess.run([*build, plain], check=True, stdout=subprocess.DEVNULL)
        result = subprocess.run([*build, artifact, "--prove-translation"],
                                text=True, capture_output=True)
        if result.returncode:
            if artifact.exists() or artifact.with_suffix(".wasm.lean").exists():
                raise ValueError(f"{source}: failed certification wrote an artifact")
            if result.stderr.strip() == f"{source}:1:1: program outside translation proof coverage":
                return {"structural_replay": "unsupported"}
            raise ValueError(f"{source}: {result.stdout}{result.stderr}")
        if plain.read_bytes() != artifact.read_bytes():
            raise ValueError(f"{source}: normal and certified builds differ")
        subprocess.run([SORO, "check-translation", source, "--protocol", "30",
                        "--artifact", artifact], check=True, stdout=subprocess.DEVNULL)
        decoded = "not assessed"
        correspondence = "not assessed"
        composed = None
        if source == Path("examples/counter/counter.soro"):
            execution.check(SORO, source, artifact)
            decoded = "CounterExecution.transfer"
            correspondence = "CounterSource.agrees"
            composed = "Artifact.composed"
        if source == Path("examples/deployer/contract.soro"):
            execution.check_child(SORO, source, artifact)
            decoded = "ChildExecution.constructor + getter"
            correspondence = "ChildSource.agrees"
            composed = "ChildArtifact.composed"
        if source == Path("examples/cross_contract/contract_a.soro"):
            execution.arithmetic(SORO, source, artifact)
            decoded = "WasmExecute.Verified via ExprCertificate.decoded_execution"
            correspondence = "ArithmeticArtifact.agrees"
            composed = "ArithmeticArtifact.composed"
        if source == Path("examples/events/events.soro"):
            execution.increment(SORO, source, artifact)
            decoded = "EventAgreement.transfer (conditional host laws)"
            correspondence = "EventSource.agrees"
            composed = "EventArtifact.composed"
        if source == Path("examples/errors/errors.soro"):
            execution.increment(SORO, source, artifact)
            decoded = "WasmLimit.agreement (conditional host laws)"
            correspondence = "LimitAgreement.agrees"
            composed = "LimitArtifact.transfer"
        if source == Path("examples/simple_account/simple_account.soro"):
            composition.account(SORO, source, artifact)
            decoded = "AccountAgreement.constructor + authenticate (conditional host laws)"
            correspondence = "AccountSource.constructor + authentication"
            composed = "AccountArtifact.registration + authentication"
        if source == Path("examples/ml_dsa_account/ml_dsa_account.soro"):
            composition.account(SORO, source, artifact)
            decoded = "ContextAgreement.registration + authentication (conditional host laws)"
            correspondence = "ContextSource.constructor + authentication"
            composed = "ContextArtifact.registration + authentication"
        if source == Path("examples/pause/pause.soro"):
            execution.flags(SORO, source, artifact)
            decoded = "WasmFlags.get_run + set_run"
            correspondence = "FlagAgreement.get_source + set_source"
            composed = "FlagArtifact.getter + setter"
        if source == Path("examples/math/math.soro"):
            execution.scale(SORO, source, artifact)
            decoded = "WasmScale.execution"
            correspondence = "ScaleAgreement.agrees"
            composed = "ScaleArtifact.composed"
        if source == Path("examples/ttl/ttl.soro"):
            execution.lifetime(SORO, source, artifact)
            decoded = "WasmBatch.agreement (conditional host laws)"
            correspondence = "LifetimeAgreement.agrees"
            composed = "LifetimeArtifact.transfer"
        return {"artifact_identity": "identical", "sha256": sha256(artifact.read_bytes()).hexdigest(),
                "structural_replay": "passed", "logical_model_agreement": "fragment theorem",
                "decoded_execution_preservation": decoded,
                "checked_ir_correspondence": correspondence, "composed_theorem": composed}


def main():
    REPORT.unlink(missing_ok=True)
    sources = sorted(p for p in Path("examples").rglob("*.soro")
                     if not p.name.endswith(".test.soro"))
    original = original_sources(sources)
    composition.check(SORO)
    required = set(BASELINE.read_text().splitlines())
    joined = set(COMPOSED.read_text().splitlines())
    if not joined or not joined <= required & original:
        raise SystemExit("Composition baseline must name replayed original contracts")
    if not sources or not required:
        raise SystemExit("Missing examples or empty translation baseline")
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = dict(zip(map(str, sources), pool.map(check, sources), strict=True))
    replayed = {name for name, row in results.items() if row["structural_replay"] == "passed"}
    composed = {name for name in original & replayed if results[name]["composed_theorem"]}
    lost = sorted(required - replayed)
    added = sorted(replayed - required)
    count = len(original & replayed)
    report = {"protocol": 30, "total": len(sources), "replayed": len(replayed),
              "original": {"total": len(original), "replayed": count,
                            "remaining": sorted(original - replayed),
                            "composed": len(composed),
                            "remaining_composition": sorted(original - composed)},
              "lost": lost, "added": added, "examples": results}
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Original artifact replays: {count}/{len(original)}; "
          f"composed: {len(composed)}/{len(original)}; "
          f"all examples: {len(replayed)}/{len(sources)}; report: {REPORT}")
    if lost:
        raise SystemExit(f"Lost translation coverage: {lost}")
    if joined != composed:
        raise SystemExit(f"Composition baseline mismatch: lost={sorted(joined - composed)}, "
                         f"added={sorted(composed - joined)}")
    if added:
        raise SystemExit(f"Add newly replayed examples to {BASELINE}: {added}")


if __name__ == "__main__":
    main()
