"""Replay every supported example and fail if a certified example loses coverage."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile


SORO = "target/debug/soro"
REPORT = Path("target/verification/translation.json")
BASELINE = Path("lean/certified-examples.txt")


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
    required = set(BASELINE.read_text().splitlines())
    if not sources or not required:
        raise SystemExit("Missing examples or empty translation baseline")
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = dict(zip(map(str, sources), pool.map(check, sources), strict=True))
    certified = {name for name, status in results.items() if status == "certified"}
    lost = sorted(required - certified)
    added = sorted(certified - required)
    report = {"protocol": 30, "total": len(sources), "certified": len(certified),
              "lost": lost, "added": added, "examples": results}
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Translation certificates: {len(certified)}/{len(sources)}; report: {REPORT}")
    if lost:
        raise SystemExit(f"Lost translation coverage: {lost}")
    if added:
        raise SystemExit(f"Add newly certified examples to {BASELINE}: {added}")


if __name__ == "__main__":
    main()
