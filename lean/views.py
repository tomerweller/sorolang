"""Replay individual shared exports. This is not whole-contract evidence."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import evidence, execution, translation
else:
    import evidence
    import execution
    import translation


def metadata(data):
    """Take the reference tail at a section boundary, never by name search."""
    pos = 8
    for section in (1, 2, 3, 5, 7, 10, 11):
        if data[pos] != section:
            raise ValueError(f"expected WASM section {section}")
        pos += 1
        size = 0
        for shift in range(0, 35, 7):
            byte = data[pos]
            pos += 1
            size |= (byte & 127) << shift
            if byte < 128:
                break
        else:
            raise ValueError("invalid section length")
        pos += size
    if data[pos] != 0:
        raise ValueError("missing custom sections")
    return data[pos:]


def admin(soro, source, artifact, reference):
    model = execution.shared(soro, source)
    namespace = re.search(r"^namespace (Soro_\w+)$", model, re.MULTILINE)[1]
    entry = subprocess.check_output([soro, "emit-lean", source, "--checked-export", "get_admin"],
                                    text=True)
    body = Path("lean/AdminView.lean.in").read_text()
    body = (body.replace("@MODEL@", namespace).replace("@ENTRY@", entry)
            .replace("@WASM@", str(list(artifact)))
            .replace("@METADATA@", str(list(metadata(reference)))))
    role = subprocess.check_output([soro, "emit-lean", source, "--checked-export", "get_role_admin"],
                                   text=True)
    indexed = (Path("lean/RoleView.lean.in").read_text()
               .replace("@MODEL@", namespace).replace("@ROLE@", role))
    rank = subprocess.check_output([soro, "emit-lean", source, "--checked-export", "has_role"],
                                   text=True)
    membership = (Path("lean/RankView.lean.in").read_text()
                  .replace("@MODEL@", namespace).replace("@RANK@", rank))
    count = subprocess.check_output([soro, "emit-lean", source, "--checked-export",
                                     "get_role_member_count"], text=True)
    sizes = (Path("lean/CountView.lean.in").read_text()
             .replace("@MODEL@", namespace).replace("@COUNT@", count))
    audit = evidence.Evidence(admin,
        "AdminView.finishes RoleView.finishes RankView.finishes CountView.finishes WasmKeyMemory.checked",
        "AdminView.agrees RoleView.agrees RankView.agrees CountView.agrees",
        "AdminView.composed RoleView.composed RankView.composed CountView.composed", True).audit()
    return "\n".join(["import Lean", "import IndexedImage", "import RankImage", "import CountImage",
                      "import SoroHost", model, body, indexed, membership, sizes, audit])


def prepare(soro, root):
    env = dict(os.environ, LEAN_PATH=str(root))
    (root / "SoroHost.lean").write_bytes(subprocess.check_output([soro, "lean-host"]))
    for name in ("SoroHost", "WasmTarget", "WasmDecode", "WasmExpr", "WasmExecution",
                 "WasmIncrement", "ExportSlice", "CheckedView", "WasmKeyMemory",
                 "IndexedFrames", "CheckedRole", "IndexedImage", "RankFrames", "CheckedRank",
                 "RankImage", "CountFrames", "CheckedCount", "CountImage"):
        path = name + ".lean"
        if name != "SoroHost":
            (root / path).write_bytes((Path("lean") / path).read_bytes())
        subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", path],
                       cwd=root, env=env, check=True)
    return env


def replay(soro, source, env, supplied=None):
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "plain.wasm"
        subprocess.run([soro, "build", source, "--protocol", "30", "--out", plain],
                       check=True, stdout=subprocess.DEVNULL)
        data = plain.read_bytes()
        artifact = supplied.read_bytes() if supplied else data
        proof = admin(soro, source, artifact, data)
        subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=proof,
                       text=True, env=env, check=True)
        if data != artifact:
            raise ValueError("supplied bytes differ from the original build")
        print(f"{source}: get_admin get_role_admin has_role get_role_member_count "
              f"{len(data)} bytes {sha256(data).hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soro", default=translation.SORO)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--artifact", type=Path)
    args = parser.parse_args()
    if args.artifact and not args.source:
        parser.error("--artifact requires --source")
    original = translation.original_sources(Path("examples").rglob("*.soro"))
    paths = Path("lean/admin-views.txt").read_text().splitlines()
    if not paths or len(set(paths)) != len(paths) or not set(paths) <= original:
        raise ValueError("expected distinct original paths")
    with tempfile.TemporaryDirectory() as tmp:
        env = prepare(args.soro, Path(tmp))
        if args.source:
            replay(args.soro, args.source, env, args.artifact)
            return
        for source in paths:
            replay(args.soro, Path(source), env)
    print(f"{len(paths)*4} individual exports in {len(paths)} modules; no whole-contract credit")


if __name__ == "__main__":
    main()
