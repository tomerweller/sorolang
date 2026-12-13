"""Publish only complete, passing host and mutation runs to the CI summary."""
import json
import os
from pathlib import Path
import subprocess


def run(*cmd):
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE)
    print(result.stdout, flush=True)
    result.check_returncode()
    return result.stdout.splitlines()


os.environ["SORO_DIFFERENTIAL"] = "1"
revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
lines = run("cargo", "test", "--locked", "--release", "--test", "conformance",
            "--test", "correctness", "--test", "translation", "--", "--include-ignored")
passed = [line.split()[1] for line in lines if line.startswith("test ") and line.endswith(" ... ok")]
required = {"blend::factory_parity", "blend::pool_setup", "blend::backstop_lifecycle",
            "amm::interfaces", "amm::aquarius_permissions", "amm::soroswap_round_trip",
            "amm::aquarius_round_trip", "protocol_interfaces",
            "critical", "trace_examples", "signed_swaps", "token_model", "stateful",
            "generated_programs", "primitives", "translation"}
required.update(json.loads(Path("conformance/benchmarks.json").read_text())["lines"])
if missing := required.difference(passed):
    raise SystemExit(f"missing expected tests: {sorted(missing)}")
mutations = run("python3", "correctness/mutate.py")
detected = [line for line in mutations if line.startswith("detected ")]
if len(detected) < 9:
    raise SystemExit("missing mutation results")
report = f"""## Protocol 30 correctness run

Revision `{revision}` · SDK 30.0.0 · host 30.0.1

{len(passed)} passing tests: {', '.join(sorted(passed))}

{len(detected)} behavioral mutants detected:

""" + "".join(f"- `{line}`\n" for line in detected)
Path("target/correctness.md").write_text(report)
if summary := os.getenv("GITHUB_STEP_SUMMARY"):
    with open(summary, "a") as out:
        out.write(report)
if output := os.getenv("GITHUB_OUTPUT"):
    with open(output, "a") as out:
        print("evidence=" + json.dumps({"revision": revision, "tests": sorted(passed),
                                       "mutants": len(detected)}), file=out)
