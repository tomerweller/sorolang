"""Run the pinned SDK workspaces with the public contracts registered as Soro WASM."""
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

from protocols import PINS, REF, ROOT, ROWS, source


def adapt(tree, suite, wasm):
    if suite == "reflector":
        macro = tree / "oracle/src/testutils/macros.rs"
        cases = " ".join(
            f'"{name.title()}OracleContract" => include_bytes!("{wasm}/reflector_{name}.wasm").as_slice(),'
            for name in ("beam", "pulse")
        )
        registration = "env.register($contract_type, ())"
        if macro.read_text().count(registration) != 1:
            raise RuntimeError("unexpected Reflector registration")
        macro.write_text(macro.read_text().replace(
            registration,
            f"env.register(match stringify!($contract_type) {{ {cases} _ => unreachable!() }}, ())",
        ))
        return

    # SDK 20 contractimport! reads these paths relative to the crate manifest.
    legacy = tree / "target/wasm32-unknown-unknown"
    for case, _, artifact in ROWS:
        if not case.startswith("governor_"):
            continue
        dest = legacy / ("release" if case == "governor_subcall" else "optimized")
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm / f"{case}.wasm", dest / f"{artifact}.wasm")
    shutil.copyfile(wasm / "governor_bonding.wasm", legacy / "release/soroban_votes.wasm")
    for path in (tree / "contracts/tests").rglob("*.rs"):
        # SDK 20 meters an entire multi-transaction test as one invocation.
        # Measure individual calls separately in the paired runner.
        text = path.read_text().replace(
            "fn set_default_info(&self) {",
            "fn set_default_info(&self) {\n        self.budget().reset_unlimited();",
        ).replace(
            "e.register_contract(None, GovernorContract {})",
            f'e.register_contract_wasm(None, include_bytes!("{wasm}/governor_core.wasm").as_slice())',
        ).replace(
            "e.register_contract(None, TokenVotes {})",
            "e.register_contract_wasm(None, bonding_token_votes_wasm::WASM)",
        )
        if "register_contract(" in text:
            raise RuntimeError(f"native registration in {path}")
        path.write_text(text)


def replay(suite):
    archive = subprocess.check_output(["git", "archive", PINS[suite][1]], cwd=source(suite))
    with tempfile.TemporaryDirectory(dir=REF) as tmp:
        tree = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(tree, filter="data")
        adapt(tree, suite, ROOT / "target/protocol-replay")
        env = dict(os.environ, CARGO_PROFILE_TEST_DEBUG="0",
                   CARGO_TARGET_DIR=str(REF / f"replay-build-{suite}"))
        result = subprocess.run(
            ["cargo", "test", "--locked", "--workspace", "--tests", "--no-fail-fast"],
            env=env, cwd=tree, text=True, stdout=subprocess.PIPE,
        )
        print(result.stdout, flush=True)
        result.check_returncode()
        counts = sorted(int(n) for n in re.findall(
            r"test result: ok\. ([1-9]\d*) passed; 0 failed; 0 ignored;", result.stdout
        ))
        expected = {"reflector": [34, 35, 64], "governor": [1, 2, 3, 18, 34, 78]}
        if counts != expected[suite]:
            raise RuntimeError(f"{suite}: unexpected test counts {counts}")


if __name__ == "__main__":
    subprocess.run(["cargo", "test", "--locked", "--lib", "protocol_replay_wasms",
                    "--", "--ignored"], check=True, cwd=ROOT)
    for name in sys.argv[1:] or PINS:
        replay(name)
