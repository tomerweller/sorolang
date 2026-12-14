"""Check source-level claims against freshly compiled Lean modules."""
from pathlib import Path
from difflib import unified_diff
from hashlib import sha256
import os
import subprocess
import sys
import tempfile


class LockDrift(ValueError):
    pass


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


def baseline(source, script, model, mode=None):
    # Compare data only. Never treat the contents of a lock as Lean input.
    path = source.with_suffix(".spec.lock")
    lines = []
    # Retain sensitivity to proof-statement changes even when the Soro
    # shorthand is unchanged. Tactics and proof bodies are not part of it.
    digest = sha256()
    # Native postconditions and invariants are defined in the model. Include
    # their projections even when a getter's public name stays the same.
    native = model.partition("\nnamespace Native\n")[2].partition("\nend Native\n")[0]
    digest.update(native.encode())
    statement = False
    for line in script.splitlines():
        if line == "-- lock":
            lines.append("\n")
        elif line.startswith("-- lock "):
            lines.append(line.removeprefix("-- lock ") + "\n")
        if line.startswith(("theorem inferred_", "theorem rollback_")):
            statement = True
        if statement:
            digest.update((line.removesuffix(" := by") + "\n").encode())
            if line.endswith(" := by"):
                statement = False
    if not lines or lines[-1] != "}\n" or statement:
        raise ValueError(f"{source}: incomplete inferred specification")
    lines.append(f"// obligations: sha256:{digest.hexdigest()}\n")
    if mode is not None:
        print("".join(lines), end="")
    if mode == "--lock":
        path.write_text("".join(lines))
        print(f"Saved {path}")
    elif path.exists():
        previous = path.read_text().splitlines(keepends=True)
        if previous != lines:
            sys.stderr.writelines(unified_diff(previous, lines, str(path), "inferred"))
            raise LockDrift(f"{source}: inferred guarantees changed; review before --lock")


def compile_lean(root, path, quiet=False):
    result = subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o",
                             path.with_suffix(".olean"), path], cwd=root,
                            stdout=subprocess.PIPE if quiet else None)
    if result.returncode and result.stdout:
        sys.stderr.buffer.write(result.stdout)
    result.check_returncode()


def verify(binary, source, root, mode):
    # Resolve project imports relative to the working directory, using a
    # fresh search path so stale .oleans cannot satisfy a changed claim.
    project = Path.cwd()
    # Keep the filename supplied to the compiler, including a file symlink.
    # Imports, tests, proof companions and locks all live beside that name.
    source = source.parent.resolve() / source.name
    if not source.is_relative_to(project):
        project = source.parent
    relative = source.relative_to(project)
    script = checker(binary, source, relative)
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
        compile_lean(root, path, quiet=True)
        visiting.remove(path)

    build(relative.with_suffix(".lean"))
    companion = relative.with_suffix(".spec.lean")
    if (project / companion).is_file():
        build(companion)
    check = relative.with_suffix(".checked.lean")
    (root / check).write_text(script)
    compile_lean(root, check, quiet=True)
    baseline(source, script, (root / relative.with_suffix(".lean")).read_text(), mode)
    if mode != "--infer":
        print(f"Checked {relative}")


if __name__ == "__main__":
    try:
        with tempfile.TemporaryDirectory(prefix="soro-verify-") as temp:
            verify(sys.argv[1], Path(sys.argv[2]), Path(temp), sys.argv[3])
    except LockDrift as error:
        # The CLI forwards stderr on failure. Keep the status separate from
        # the user-controlled diff and the human-readable diagnostic.
        print(error, file=sys.stderr)
        print("proof=checked spec_lock=changed", file=sys.stderr)
        sys.exit(2)
    except FileNotFoundError as error:
        if error.filename == "lean":
            sys.exit("Lean unavailable: install Lean 4.36.0 and put lean on PATH, "
                     "or use soro verify --quick for host checks only")
        sys.exit(str(error))
    except subprocess.CalledProcessError:
        sys.exit("verification incomplete")
    except (OSError, ValueError) as error:
        sys.exit(str(error))
