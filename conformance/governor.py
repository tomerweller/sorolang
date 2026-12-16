"""Check that the strict Governor run covered every scenario and linker probe."""
from collections import Counter
from pathlib import Path
import re
import sys

from protocols import inventory


# Preserve repeated calls: rejected operations and retries are separate measurements.
SCENARIOS = {
    "governor_admin": ["initialize mint delegate set_admin clawback clawback get_votes"],
    "governor_token": [
        "initialize mint set_vote_sequence approve transfer_from allowance burn_from "
        "burn_from delegate get_votes get_past_votes get_past_total_supply total_supply"
    ],
    "governor_bonding": ["initialize deposit set_emis claim claim withdraw total_supply"],
    "governor_core": [
        "initialize propose close vote vote get_vote close execute execute council",
        "initialize propose propose vote get_proposal_votes close execute execute",
        "initialize settings vote_token propose propose cancel cancel propose cancel "
        "close execute propose vote close execute",
    ],
    "governor_subcall": ["initialize subcall call_subcall"],
}


def check(log):
    cases = Counter(case for case, _, _ in inventory("governor"))
    probes = Counter(re.findall(r"^LINKER_COST (\w+) _ WasmVm\(UnexpectedSize\) ", log, re.M))
    if cases != Counter(SCENARIOS.keys()) or probes != cases:
        raise SystemExit(f"Unexpected Governor profiles or linker probes: {cases}, {probes}")
    calls = {}
    for kind, case, name, index, method in re.findall(
        r'^(CONSTRUCTOR|PAIRED) (\w+) (".*") #(\d+) (\w+) ', log, re.M
    ):
        trace = calls.setdefault((case, name), [])
        if int(index) != len(trace) or (kind == "CONSTRUCTOR") != (index == "0"):
            raise SystemExit(f"Unexpected Governor call: {case} {name} #{index} {method}")
        trace.append(method)
    actual = Counter((case, " ".join(trace)) for (case, _), trace in calls.items())
    expected = Counter((case, "__constructor " + methods)
                       for case, scenarios in SCENARIOS.items() for methods in scenarios)
    if actual != expected or "Measured 70 calls, 0 regressions" not in log:
        raise SystemExit(f"Incomplete Governor comparison: missing {expected-actual}, extra {actual-expected}")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text())
