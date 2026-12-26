"""Run the pinned SDK workspaces with the public contracts registered as Soro WASM."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from protocols import SUITES, inventory
from upstream import REFERENCE as REF, ROOT, extract_archive


def governor_budgets(contracts):
    """Adapt only standalone jumps in the pinned default-budget SDK tests."""
    tests = contracts / "tests/tests"
    counts = [0, 0, 0, 0]
    for path in contracts.rglob("*.rs"):
        source = path.read_text()
        if not path.is_relative_to(tests):
            if ".budget(" in source or ".jump(" in source:
                raise RuntimeError(f"review Governor helper budget or ledger change in {path}")
            continue
        parts = source.split("#[test]")
        if ".budget(" in parts[0] or ".jump(" in parts[0]:
            raise RuntimeError(f"unexpected Governor test helper in {path}")
        for i, test in enumerate(parts[1:], 1):
            # No helper functions in these test bodies. Fail closed if upstream
            # moves a budget setting out of the test that owns it.
            if len(re.findall(r"\bfn\s+\w+", test)) != 1:
                raise RuntimeError(f"unexpected Governor test layout in {path}")
            jumps = test.count(".jump(")
            counts[0] += 1
            if ".budget(" in test:
                if test.count(".budget(") != 1 or "e.budget().reset_unlimited();" not in test:
                    raise RuntimeError(f"unexpected Governor budget in {path}")
                counts[1] += 1
                counts[2] += jumps
                continue
            # SDK 20 accumulates costs across transactions. Check the actual
            # sequence after the jump: a zero or saturated jump is no boundary.
            parts[i], n = re.subn(
                r"(?m)^    (e\.jump\([^;\n]+\);)$",
                r"""    {
        use soroban_sdk::testutils::Ledger as _;
        let before = e.ledger().sequence();
        \1
        if e.ledger().sequence() > before {
            e.budget().reset_default();
        }
    }""", test)
            if n != jumps:
                raise RuntimeError(f"unexpected Governor jump in {path}")
            counts[3] += n
        path.write_text("#[test]".join(parts))
    # Integration tests, explicit budgets, untouched jumps, guarded jumps.
    if counts != [84, 16, 64, 69]:
        raise RuntimeError(f"unexpected Governor replay budget inventory: {counts}")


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
    for case, _, artifact in inventory(suite):
        dest = legacy / ("release" if case == "governor_subcall" else "optimized")
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm / f"{case}.wasm", dest / f"{artifact}.wasm")
    shutil.copyfile(wasm / "governor_bonding.wasm", legacy / "release/soroban_votes.wasm")
    governor_budgets(tree / "contracts")
    for path in (tree / "contracts/tests").rglob("*.rs"):
        text = path.read_text().replace(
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
    REF.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REF) as tmp:
        tree = Path(tmp)
        extract_archive(suite, tree)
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
    suites = sys.argv[1:] or SUITES
    for name in suites:
        inventory(name)
    subprocess.run(["cargo", "test", "--locked", "-p", "soro-conformance", "--lib",
                    "protocol_replay_wasms", "--", "--ignored"], check=True, cwd=ROOT)
    for name in suites:
        replay(name)
