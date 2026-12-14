"""Replay every supported example and fail if a certified example loses coverage."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile


SORO = "target/debug/soro"
REPORT = Path("target/verification/translation.json")
BASELINE = Path("lean/certified-examples.txt")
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
                return "unsupported"
            raise ValueError(f"{source}: {result.stdout}{result.stderr}")
        if plain.read_bytes() != artifact.read_bytes():
            raise ValueError(f"{source}: normal and certified builds differ")
        subprocess.run([SORO, "check-translation", source, "--protocol", "30",
                        "--artifact", artifact], check=True, stdout=subprocess.DEVNULL)
        return "certified"


def main():
    REPORT.unlink(missing_ok=True)
    sources = sorted(p for p in Path("examples").rglob("*.soro")
                     if not p.name.endswith(".test.soro"))
    original = original_sources(sources)
    required = set(BASELINE.read_text().splitlines())
    if not sources or not required:
        raise SystemExit("Missing examples or empty translation baseline")
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = dict(zip(map(str, sources), pool.map(check, sources), strict=True))
    certified = {name for name, status in results.items() if status == "certified"}
    lost = sorted(required - certified)
    added = sorted(certified - required)
    count = len(original & certified)
    report = {"protocol": 30, "total": len(sources), "certified": len(certified),
              "original": {"total": len(original), "certified": count,
                           "remaining": sorted(original - certified)},
              "lost": lost, "added": added, "examples": results}
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Original corpus: {count}/{len(original)}; "
          f"all examples: {len(certified)}/{len(sources)}; report: {REPORT}")
    if lost:
        raise SystemExit(f"Lost translation coverage: {lost}")
    if added:
        raise SystemExit(f"Add newly certified examples to {BASELINE}: {added}")


if __name__ == "__main__":
    main()
