"""Build the pinned upstream examples with the official optimizing CLI."""
import os
from pathlib import Path
import shutil
import sys

from adapters import sdk30
from scratch import build_dirs, scratch
from upstream import (REFERENCE as ROOT, PINS, STELLAR_MODULES, artifact_stamp,
                      cache_matches, ensure_source, extract_archive, tool_stamp)

force = "--force" in sys.argv[1:]
args = [a for a in sys.argv[1:] if a != "--force"]
source = Path(args[0]) if args else None

ROOT.mkdir(parents=True, exist_ok=True)
stamp_path = ROOT / ".stellar-build-stamp"
stamp = tool_stamp(__file__, PINS["stellar"][1], *STELLAR_MODULES, inputs=[Path(sdk30.__file__)])
outputs = [ROOT / (case.split("/")[-1] + ".wasm") for case in STELLAR_MODULES]
if not force and cache_matches(stamp_path, stamp, outputs):
    ensure_source("stellar", source)
    sys.exit(0)
with scratch("build-stellar", ROOT) as tree:
    extract_archive("stellar", tree, source)
    env = dict(os.environ, **build_dirs(tree / "target"))
    for case, output in zip(STELLAR_MODULES, outputs, strict=True):
        crate = tree / case
        wasm = sdk30.build_wasm(crate / "Cargo.toml", tree / "wasm", env)
        shutil.copyfile(wasm, output)
        # Some contractimport! paths are relative to the original crate.
        if case in {"atomic_swap", "cross_contract/contract_a", "deployer/contract"}:
            dest = crate / "target/wasm32v1-none/release"
            dest.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(wasm, dest / wasm.name)
stamp_path.write_text(artifact_stamp(stamp, outputs))
