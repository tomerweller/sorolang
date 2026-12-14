"""Compile example models, then check adjacent proofs and shared host specs."""
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
from pathlib import Path
import os
import subprocess
from verify import baseline, checker, compile_lean, module


ROOT = Path("target/lean").resolve()
EXAMPLES = Path("examples")


def check(source):
    # Mirror the source path so imports are stable even for repeated filenames
    # and contracts whose declared name differs from their source filename.
    model = source.with_suffix(".lean")
    output = ROOT / model
    output.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(["target/debug/soro", "emit-lean", source, "--shared"], capture_output=True)
    if result.returncode:
        return f"{source}: {result.stderr.decode()}"
    output.write_bytes(result.stdout)
    result = subprocess.run(["lean", "-j2", "-DwarningAsError=true",
                             "-o", model.with_suffix(".olean"), model],
                            cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        return f"{source}: {result.stdout}{result.stderr}"


def check_proofs(specs, sources):
    # Ask Lean for direct imports, so a consumer can import another checked
    # proof without relying on the order in which files happen to be found.
    modules = {}
    for path in specs + sorted(Path("lean").glob("*/*.lean")):
        base = Path("lean") if path.parts[0] == "lean" else Path(".")
        obj = ROOT / path.relative_to(base).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        modules[obj] = path, base
    graph = TopologicalSorter()
    for obj, (path, _) in modules.items():
        deps = subprocess.check_output(["lean", "--deps", path], text=True).splitlines()
        graph.add(obj, *(d for d in map(Path, deps) if d in modules))
    for obj in graph.static_order():
        path, base = modules[obj]
        print(f"Checking {path}", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", f"--root={base}", "-o", obj, path],
                       check=True)
    for source in sources:
        # Model coverage is broader than the proof suite. A source spec or
        # checked-in baseline opts an example into automatic proof checking.
        model = (ROOT / source.with_suffix(".lean")).read_text()
        full = source.with_suffix(".spec.lock").exists() or "\n-- explicit Soro spec\n" in model
        script = checker("target/debug/soro", source, source)
        if not full:
            if "\nnamespace Native\n" in model:
                print(f"{source}: standard obligations generated, not checked (no spec or lock)")
            # Every reachable guard is checked, including internal module calls,
            # even for examples without a baseline or a handwritten proof.
            if "theorem inferred_policy_" not in script:
                continue
            prefix, marker, _ = script.partition("\n-- end policy proofs\n")
            if not marker or "theorem inferred_policy_" not in prefix:
                raise ValueError(f"{source}: missing policy proof section")
            script = prefix + "\n" + script.splitlines()[-1] + "\n"
            print("Module policies only:", end=" ")
        if script:
            path = source.with_suffix(".checked.lean")
            print(f"Verifying {source}", flush=True)
            (ROOT / path).write_text(script)
            compile_lean(ROOT, path)
            if full:
                baseline(source, script, model)
            modules[ROOT / path.with_suffix(".olean")] = path, ROOT
    imports = ["import " + module(obj.relative_to(ROOT)) for obj in modules]
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], cwd=ROOT, check=True,
                   input="\n".join(imports) + '\n#eval Soro.Report.generate "proofs.json"\n',
                   text=True)
    report = ROOT / "proofs.json"
    rows = json.loads(report.read_text())
    missing = {dep for row in rows for dep in row["uses"]} - {row["name"] for row in rows}
    if missing:
        raise SystemExit(f"Unresolved proof dependencies: {sorted(missing)}")
    print(f"Proof dependencies and assumptions: {report}")


def main():
    (ROOT / "proofs.json").unlink(missing_ok=True)
    sources = sorted(p for p in EXAMPLES.rglob("*.soro") if not p.name.endswith(".test.soro"))
    if not sources:
        raise SystemExit("No example contracts found; run from the repository root")
    specs = sorted(EXAMPLES.rglob("*.spec.lean"))
    for spec in specs + sorted(EXAMPLES.rglob("*.spec.lock")):
        source = spec.with_suffix("").with_suffix(".soro")
        if source not in sources:
            raise SystemExit(f"{spec}: no matching contract {source}")

    subprocess.run(["cargo", "build", "--locked"], check=True)
    ROOT.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(ROOT)
    # A deleted or renamed contract must not remain importable by another spec.
    for compiled in ROOT.rglob("*.olean"):
        if compiled.name != "SoroHost.olean" and compiled.relative_to(ROOT).with_suffix(".soro") not in sources:
            compiled.unlink()
    (ROOT / "SoroHost.lean").write_bytes(subprocess.check_output(["target/debug/soro", "lean-host"]))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "SoroHost.olean", "SoroHost.lean"],
                   cwd=ROOT, check=True)
    with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 8)) as pool:
        failures = list(filter(None, pool.map(check, sources)))
    print(f"{len(sources) - len(failures)}/{len(sources)} models checked", flush=True)
    if failures:
        raise SystemExit("\n".join(failures))
    checks = specs + sorted(Path("lean").glob("*Spec.lean"))
    check_proofs(checks, sources)
    if output := os.getenv("GITHUB_OUTPUT"):
        with open(output, "a") as out:
            print("models=" + json.dumps({"count": len(sources), "specs": list(map(str, checks))}), file=out)


if __name__ == "__main__":
    main()
