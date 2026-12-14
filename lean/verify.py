"""Check source-level claims against freshly compiled Lean modules."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile


def module(path):
    # Quote the dotted stem of a companion as a single Lean name.
    if any("»" in p or "«" in p or "\n" in p for p in path.parts):
        raise ValueError(f"invalid Lean module path: {path}")
    return ".".join(f"«{p}»" for p in path.with_suffix("").parts)


def checker(binary, source, relative):
    proofs = subprocess.check_output([binary, "emit-lean", source, "--proofs"], text=True)
    if not proofs:
        return ""
    imports = ["Lean", "Proofs.Execution", module(relative)]
    if source.with_suffix(".spec.lean").is_file():
        imports.append(module(relative.with_suffix(".spec.lean")))
    return "".join(f"import {name}\n" for name in imports) + proofs


def compile_lean(root, path):
    subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o",
                    path.with_suffix(".olean"), path], cwd=root, check=True)


def verify(binary, source, root):
    # Resolve project imports relative to the working directory, using a
    # fresh search path so stale .oleans cannot satisfy a changed claim.
    project = Path.cwd()
    source = source.resolve()
    if not source.is_relative_to(project):
        project = source.parent
    relative = source.relative_to(project)
    script = checker(binary, source, relative)
    if not script:
        raise ValueError(f"{source}: no spec block")
    os.environ["LEAN_PATH"] = str(root)
    (root / "SoroHost.lean").write_bytes(subprocess.check_output([binary, "lean-host"]))
    compile_lean(root, Path("SoroHost.lean"))
    for sub in ["Proofs", "Interfaces", "examples"]:
        (root / sub).mkdir()
    (root / "Proofs/Execution.lean").write_text(os.environ.pop("SORO_EXECUTION"))
    compile_lean(root, Path("Proofs/Execution.lean"))

    visiting = set()

    def build(path):
        output = root / path
        if output.with_suffix(".olean").exists():
            return
        if path in visiting:
            raise ValueError(f"cyclic Lean import: {path}")
        visiting.add(path)
        output.parent.mkdir(parents=True, exist_ok=True)
        contract = (project / path).with_suffix(".soro")
        if contract.is_file():
            output.write_bytes(subprocess.check_output([binary, "emit-lean", contract, "--shared"]))
        else:
            proof = project / path
            if not proof.is_file():
                proof = project / "lean" / path
            output.write_bytes(proof.read_bytes())
            deps = subprocess.check_output(["lean", "--deps", path], cwd=root, text=True)
            for dep in map(Path, deps.splitlines()):
                if dep.is_relative_to(root):
                    build(dep.relative_to(root).with_suffix(".lean"))
        compile_lean(root, path)
        visiting.remove(path)

    build(relative.with_suffix(".lean"))
    companion = relative.with_suffix(".spec.lean")
    if (project / companion).is_file():
        build(companion)
    check = relative.with_suffix(".checked.lean")
    (root / check).write_text(script)
    compile_lean(root, check)


if __name__ == "__main__":
    try:
        with tempfile.TemporaryDirectory(prefix="soro-verify-") as temp:
            verify(sys.argv[1], Path(sys.argv[2]), Path(temp))
    except subprocess.CalledProcessError:
        sys.exit("verification incomplete")
    except (OSError, ValueError) as error:
        sys.exit(str(error))
