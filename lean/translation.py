"""Measure artifact replay and separately count kernel-checked compositions."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from . import composition, evidence
else:
    import composition
    import evidence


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


def interface(soro, source, path, artifact):
    result = json.loads(subprocess.check_output(
        [soro, "check-interface", source, "--artifact", path]))
    if result["protocol"] != 30 or result["sha256"] != sha256(artifact).hexdigest():
        raise ValueError("interface check used a different protocol or artifact")
    return result


def check(source):
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "plain.wasm"
        artifact = Path(tmp) / "checked.wasm"
        build = [SORO, "build", source, "--protocol", "30", "--out"]
        subprocess.run([*build, plain], check=True, stdout=subprocess.DEVNULL)
        data = plain.read_bytes()
        checked = interface(SORO, source, plain, data)
        binding = {"interface_check": "passed", "sha256": checked["sha256"],
                   "function_exports": len(checked["exports"])}
        result = subprocess.run([*build, artifact, "--prove-translation"],
                                text=True, capture_output=True)
        if result.returncode:
            if artifact.exists() or artifact.with_suffix(".wasm.lean").exists():
                raise ValueError(f"{source}: failed certification wrote an artifact")
            if result.stderr.strip() == f"{source}:1:1: program outside translation proof coverage":
                return {**binding, "structural_replay": "unsupported"}
            raise ValueError(f"{source}: {result.stdout}{result.stderr}")
        if data != artifact.read_bytes():
            raise ValueError(f"{source}: normal and certified builds differ")
        subprocess.run([SORO, "check-translation", source, "--protocol", "30",
                        "--artifact", artifact], check=True, stdout=subprocess.DEVNULL)
        claims = {"decoded_execution_preservation": "not assessed",
                  "checked_ir_correspondence": "not assessed", "composed_theorem": None}
        key = source.relative_to("examples").with_suffix("").as_posix()
        if key in evidence.CLAIMS:
            _, claims = evidence.replay(SORO, source, artifact)
        return {**binding, "artifact_identity": "identical",
                 "structural_replay": "passed", "logical_model_agreement": "fragment theorem",
                 **claims}


def main():
    REPORT.unlink(missing_ok=True)
    sources = sorted(p for p in Path("examples").rglob("*.soro")
                     if not p.name.endswith(".test.soro"))
    original = original_sources(sources)
    composition.check(SORO)
    required = set(BASELINE.read_text().splitlines())
    joined = set(COMPOSED.read_text().splitlines())
    if joined != {f"examples/{k}.soro" for k in evidence.CLAIMS}:
        raise SystemExit("Composition theorem registry and required paths disagree")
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
                            "interfaces": sum(results[p]["interface_check"] == "passed" for p in original),
                            "remaining": sorted(original - replayed),
                            "composed": len(composed),
                            "remaining_composition": sorted(original - composed)},
              "lost": lost, "added": added, "examples": results}
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Original interfaces: {report['original']['interfaces']}/{len(original)}; "
          f"artifact replays: {count}/{len(original)}; "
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
