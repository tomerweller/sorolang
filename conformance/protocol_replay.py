"""Run the pinned SDK workspaces with the public contracts registered as Soro WASM."""
from difflib import unified_diff
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from adapters.sdk30 import test_host
from paired_artifacts import soro_hashes, unique
from protocols import SUITES, inventory
from scratch import build_dirs, scratch
from suites import attempt, passed_tests
from upstream import PINS, REFERENCE as REF, ROOT, compile_module, extract_archive


def governor_budgets(contracts):
    """Check the pinned budgets and jumps without rewriting either."""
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
        for test in parts[1:]:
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
            if len(re.findall(r"(?m)^    e\.jump\([^;\n]+\);$", test)) != jumps:
                raise RuntimeError(f"unexpected Governor jump in {path}")
            counts[3] += jumps
    if counts != [84, 16, 64, 69]:
        raise RuntimeError(f"unexpected Governor replay budget inventory: {counts}")


def governor_tests(contracts):
    # The SDK 30 meter resets at each invocation. Keep all explicit budgets;
    # there is no need to infer transaction boundaries from ledger jumps.
    governor_budgets(contracts)
    helper = Path(__file__).parent / "adapters/governor_events.rs"
    with (contracts / "tests/src/lib.rs").open("a") as lib:
        lib.write(helper.read_text())
    reads = getters = 0
    for path in contracts.rglob("*.rs"):
        text = path.read_text().replace("protocol_version: 20,", "protocol_version: 30,")
        # SDK 30 retains only the most recent invocation. Collect the same
        # ordered suffix, including events from any intervening getters.
        parts = text.split("    let events = e.events().all();")
        for i, part in enumerate(parts[:-1]):
            calls = list(re.finditer(
                r"(?:governor|votes)_client\.(?:cancel|close|execute|propose|vote|mint|set_admin|"
                r"clawback|delegate|deposit|set_emis|claim|withdraw)\([^;]*;", part))
            pos = calls[-1].end()
            tail, count = re.subn(r"(\w+_client\.[^;]+;)",
                                  r"\1\n    events.append(&tests::invocation_events(&e));", part[pos:])
            if count != part[pos:].count("_client."):
                raise RuntimeError(f"unexpected Governor getter in {path}")
            parts[i] = part[:pos] + "\n    let mut events = tests::invocation_events(&e);" + tail
            getters += count
            reads += 1
        path.write_text("".join(parts))
    if (reads, getters) != (18, 51):
        raise RuntimeError(f"unexpected Governor event inventory: {reads}, {getters}")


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

    # Governor contractimport! reads these paths relative to the crate manifest.
    imports = tree / "target/wasm32-unknown-unknown"
    for case, _, artifact in inventory(suite):
        dest = imports / ("release" if case == "governor_subcall" else "optimized")
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wasm / f"{case}.wasm", dest / f"{artifact}.wasm")
    shutil.copyfile(wasm / "governor_bonding.wasm", imports / "release/soroban_votes.wasm")
    governor_tests(tree / "contracts")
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


def compile_inputs(suite, wasm):
    pins = soro_hashes(ROOT / "conformance")
    cases = inventory(suite)
    expected = {case for case in pins if case.startswith(suite + "_")}
    if sorted(case for case, _, _ in cases) != sorted(expected):
        raise ValueError(f"{suite}: unexpected replay contracts")
    wasm.mkdir()
    for case, source, _ in cases:
        path = wasm / f"{case}.wasm"
        compile_module(ROOT / "examples" / source, path)
        if sha256(path.read_bytes()).hexdigest() != pins[case]:
            raise ValueError(f"{case}: replay WASM differs from paired-soro.txt")


def test_binaries(tree, env):
    # Source paths distinguish unit and integration targets even when both use lib.rs.
    output = subprocess.check_output(
        ["cargo", "test", "--locked", "--workspace", "--tests", "--no-run",
         "--message-format=json-render-diagnostics"], cwd=tree, env=env, text=True)
    return unique((Path(m["target"]["src_path"]).relative_to(tree).as_posix(),
                   (m["executable"], Path(m["manifest_path"]).parent))
                  for m in map(json.loads, output.splitlines())
                  if m.get("executable") and m["profile"]["test"])


def check_inventory(suite, passed):
    lines = [PINS[suite][1]]
    for source, names in sorted(passed.items()):
        lines.append(f"{source}\t{len(names)}")
        lines.extend(f"  {name}" for name in names)
    expected = (ROOT / f"conformance/{suite}-replay.txt").read_text().splitlines()
    if lines != expected:
        raise ValueError("\n".join(unified_diff(expected, lines, "pinned", "executed", lineterm="")))


def check_tests(suite, binaries, env):
    passed = {}
    failures = []
    for source, (executable, cwd) in sorted(binaries.items()):
        with attempt(failures, source):
            print(f"Running {source}", flush=True)
            result = subprocess.run([executable], cwd=cwd, env=env, text=True, stdout=subprocess.PIPE)
            print(result.stdout, flush=True)
            result.check_returncode()
            passed[source] = sorted(passed_tests(result.stdout))
    with attempt(failures, "upstream test inventory"):
        check_inventory(suite, passed)
    if failures:
        raise ExceptionGroup(f"{suite} replay failed", failures)


def replay(suite):
    with scratch(f"replay-{suite}", REF) as tree:
        extract_archive(suite, tree)
        wasm = tree / "soro"
        compile_inputs(suite, wasm)
        adapt(tree, suite, wasm)
        env = dict(os.environ, CARGO_PROFILE_TEST_DEBUG="0",
                   **build_dirs(REF / f"replay-build-{suite}"))
        with test_host(tree, suite):
            check_tests(suite, test_binaries(tree, env), env)


if __name__ == "__main__":
    suites = sys.argv[1:] or SUITES
    for name in suites:
        inventory(name)
    failures = []
    for name in suites:
        with attempt(failures, name):
            replay(name)
    if failures:
        raise ExceptionGroup("protocol replay failed", failures)
