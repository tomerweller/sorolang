"""Regenerate every example and elaborate it independently, including imports."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess


def check(source):
    model = Path("target/lean") / source.relative_to("examples").with_suffix(".lean")
    model.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(["target/debug/soro", "emit-lean", source], capture_output=True)
    if result.returncode:
        return f"{source}: {result.stderr.decode()}"
    model.write_bytes(result.stdout)
    result = subprocess.run(["lean", "-j2", "-DwarningAsError=true", model],
                            capture_output=True, text=True)
    if result.returncode:
        return f"{source}: {result.stdout}{result.stderr}"


if __name__ == "__main__":
    subprocess.run(["cargo", "build", "--locked"], check=True)
    sources = sorted(Path("examples").rglob("*.soro"))
    assert sources
    with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 8)) as pool:
        failures = list(filter(None, pool.map(check, sources)))
    print(f"{len(sources) - len(failures)}/{len(sources)} models checked", flush=True)
    if failures:
        raise SystemExit("\n".join(failures))
    root = Path("target/lean").resolve()
    (root / "Tallies.lean").write_bytes((root / "tallies.lean").read_bytes())
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "Tallies.olean", "Tallies.lean"],
                   cwd=root, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", "lean/TalliesSpec.lean"],
                   env={**os.environ, "LEAN_PATH": str(root)}, check=True)
