"""Regenerate every example and elaborate it independently, including imports."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess


def check(source):
    model = Path("target/lean") / source.relative_to("examples").with_suffix(".lean")
    model.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(["target/debug/soro", "emit-lean", source, "--shared"], capture_output=True)
    if result.returncode:
        return f"{source}: {result.stderr.decode()}"
    model.write_bytes(result.stdout)
    result = subprocess.run(["lean", "-j2", "-DwarningAsError=true", model],
                            capture_output=True, text=True)
    if result.returncode:
        return f"{source}: {result.stdout}{result.stderr}"


if __name__ == "__main__":
    subprocess.run(["cargo", "build", "--locked"], check=True)
    root = Path("target/lean").resolve()
    root.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(root)
    (root / "SoroHost.lean").write_bytes(subprocess.check_output(["target/debug/soro", "lean-host"]))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "SoroHost.olean", "SoroHost.lean"],
                   cwd=root, check=True)
    sources = sorted(p for p in Path("examples").rglob("*.soro") if not p.name.endswith(".test.soro"))
    assert sources
    with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 8)) as pool:
        failures = list(filter(None, pool.map(check, sources)))
    print(f"{len(sources) - len(failures)}/{len(sources)} models checked", flush=True)
    if failures:
        raise SystemExit("\n".join(failures))
    for name, model in [("PausableToken", "openzeppelin/fungible_pausable"),
                        ("Tallies", "tallies"), ("AuthA", "deep_contract_auth/a"),
                        ("AuthB", "deep_contract_auth/b"), ("AuthC", "deep_contract_auth/c")]:
        (root / f"{name}.lean").write_bytes((root / f"{model}.lean").read_bytes())
        subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=root, check=True)
    for spec in ["TalliesSpec", "NetworkSpec", "OzFungibleSpec"]:
        subprocess.run(["lean", "-DwarningAsError=true", f"lean/{spec}.lean"], check=True)
