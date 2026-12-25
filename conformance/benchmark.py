"""Check the Stellar and Blend test journals against their independent inventories."""
from dataclasses import asdict, dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from measurements import RESOURCE_FIELDS
from paired import Costs, decode, digest, records, require
from sizes import Artifact
from upstream import PINS, ROOT


def journal_path(suite, filename):
    # Rust creates the file exclusively. Keep its directory through validation
    # and artifact upload, even when another invocation starts in this checkout.
    root = ROOT / "target/benchmarks"
    root.mkdir(parents=True, exist_ok=True)
    path = Path(tempfile.mkdtemp(prefix=f"{suite}-", dir=root)) / filename
    print(f"{suite} evidence: {path}", flush=True)
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a") as file:
            print(f"{suite}={path.relative_to(ROOT)}", file=file)
    return path


def benchmark(suite, tests, *args, **env):
    path = journal_path(suite, f"{suite}-benchmark.jsonl")
    result = subprocess.run(
        ["cargo", "test", "--locked", "--test", *args, "--test-threads=1"],
        env=dict(os.environ, SORO_BENCHMARK_EVIDENCE=str(path), **env),
        stdout=subprocess.PIPE, text=True)
    print(result.stdout)
    result.check_returncode()
    passed = [line.split()[1] for line in result.stdout.splitlines()
              if line.startswith("test ") and line.endswith(" ... ok")]
    require(sorted(passed) == sorted(tests), f"unexpected {suite} tests: {passed}")
    return path


def native_journal():
    path = journal_path("native", "native-costs.jsonl")
    env = dict(os.environ, SORO_METER_EVIDENCE=str(path))
    env.pop("SORO_METER_CASE", None)
    subprocess.run(
        ["cargo", "test", "--locked", "--lib", "paired_invocations", "--",
         "--ignored", "--nocapture", "--test-threads=1"],
        env=env, check=True)
    return path


class Journal:
    def __init__(self, path):
        self.rows = enumerate(records(path))

    def take(self, test, kind, schema):
        i, row = next(self.rows, (None, None))
        require(row is not None and decode(int, row.pop("sequence", None)) == i
                and row.pop("test", None) == test and row.pop("kind", None) == kind,
                f"expected {test} {kind} at record {i}")
        return decode(schema, row)

    def finish(self):
        require(next(self.rows, None) is None, "unexpected trailing benchmark evidence")


def check_costs(label, costs):
    costs.check(label)
    for values in (costs.soro, costs.sdk):
        require(values[0] and values[1] and values[12], f"{label}: missing CPU, memory or fee")


@dataclass
class Measurement:
    case: str
    operation: str
    rust: bool
    bytes: int
    implementation: str
    costs: list[int]


# The swap trace loads its entry and market separately; multiswap also loads that market.
DEPENDENCIES = {
    "atomic_swap": "atomic_swap", "atomic_multiswap": "atomic_swap",
    "contract_b": "contract_a", "deployer": "contract", "old_contract": "new_contract",
}
OPERATIONS = {
    "account": [], "deployer": [], "old_contract": [],
    "auth": ["last"], "contract_b": ["last"], "custom_types": ["last"], "errors": ["last"],
    "events": ["last"], "hello_world": ["last"], "increment": ["last"],
    "atomic_swap": ["swap"], "atomic_multiswap": ["multi_swap"], "timelock": ["deposit", "claim"],
    "liquidity_pool": ["deposit", "swap", "withdraw"], "ttl": ["extend_temporary"],
    "token": ["mint", "transfer", "approve", "burn", "balance"],
}


def stellar_measurements(path, scenarios):
    journal = Journal(path)
    artifacts, metrics = {}, {}
    for case in sorted(scenarios):
        for module in [case, DEPENDENCIES[case]] if case in DEPENDENCIES else [case]:
            artifact = journal.take(case, "artifact", Artifact)
            artifact.check(module)
            require(artifacts.setdefault(module, artifact) == artifact, f"changed artifact: {module}")
        for rust, lang in enumerate(("soro", "rust")):
            for op in OPERATIONS[case]:
                label = f"{case}.{op}"
                row = journal.take(case, "measurement", Measurement)
                require((row.case, row.operation, row.rust) == (case, op, bool(rust)),
                        f"unexpected measurement: {label} {lang}")
                require(row.bytes == artifacts[case].full[rust], f"{label}: metered WASM size differs")
                require(row.implementation == artifacts[case].sha256[rust],
                        f"{label}: metered {lang} WASM digest differs")
                pair = metrics.setdefault((case, op), {})
                pair[lang] = [row.bytes, *row.costs]
                if rust:
                    check_costs(label, Costs(pair["soro"][1:], row.costs))
    journal.finish()
    return artifacts, metrics


def stellar_cpu(snapshot):
    """Check the published operation inventory and recover CPU from the full vectors."""
    require(snapshot.get("revision") == PINS["stellar"][1], "wrong Stellar revision")
    require(snapshot.get("resourceFields") == list(RESOURCE_FIELDS), "wrong Stellar resource order")
    operations, resources = snapshot["operations"], snapshot["resources"]
    expected = {case for case, ops in OPERATIONS.items() if ops}
    require(operations.keys() == resources.keys() == expected, "wrong Stellar case inventory")
    result = {}
    for case, stats in operations.items():
        require(stats.keys() == resources[case].keys() == set(OPERATIONS[case]),
                f"{case}: wrong Stellar operation inventory")
        for op, row in stats.items():
            label = f"{case}.{op}"
            soro, sdk = decode(list[list[int]], resources[case][op])
            check_costs(label, Costs(soro, sdk))
            pair = [soro[0], sdk[0]]
            require(decode(list[int], row.get("cpu")) == pair, f"{label}: CPU differs from resources")
            result[label] = pair
    require(len(result) == 20, "expected 20 Stellar operations")
    return result


@dataclass
class Trace:
    implementation: str
    method: str
    ok: bool
    cpu: int
    memory: int


@dataclass
class Call(Costs):
    scenario: str
    ordinal: int
    method: str
    input: str
    outcome: str


BLEND = {
    "blend::factory_parity": ("factory", [("factory", 13)]),
    "blend::pool_setup": ("pool", [("pool", 107), ("pool_caps", 46)]),
    "blend::backstop_lifecycle": ("backstop", [("backstop", 20), ("rewards", 22)]),
}

# SHA-256 of each ordered [method, input, outcome] list from
# 3f957aeb:conformance/blend-costs.jsonl. A report refresh cannot update these.
BLEND_SIGNATURES = {
    "factory": "695d46be67a483907343c3da9e10831512df8d97ecf093f939b54c00d455b9e5",
    "pool": "ec8f8c4b290398e6d9f2a961e2c24653936434748b8e766584619baf9ca6ed0f",
    "pool_caps": "d47a45ac43148d8f0505b9b395f9b35e97f85b0d6b9406a543c01f53be3f6734",
    "backstop": "7fb2a349dc15a66ae9f63c77ba79061b548bd51fdbe08f6d775daa4e7083de7d",
    "rewards": "92065bac8d87bc231c1f2d9976a5b695efa27e2e4fbd904b89d8587553ff752b",
}


def blend_measurements(path):
    journal = Journal(path)
    artifacts, calls = {}, {}
    for test in sorted(BLEND):
        name, scenarios = BLEND[test]
        artifact = journal.take(test, "artifact", Artifact)
        artifact.check(name)
        soro, sdk = artifact.sha256
        require(soro != sdk, f"identical Blend implementations: {name}")
        artifacts[name] = artifact
        calls[name] = []
        for scenario, count in scenarios:
            sequence = []
            # trace() samples the active implementation and meter before capture().
            rust, local = ([journal.take(test, "trace", Trace) for _ in range(count - 1)]
                           for _ in range(2))
            for i in range(count):
                label = f"blend/{scenario} #{i}"
                call = journal.take(test, "call", Call)
                require((call.scenario, call.ordinal) == (scenario, i) and call.method
                        and (call.method == "__constructor") == (i == 0), f"wrong call: {label}")
                check_costs(label, call)
                digest(call.input)
                ok = call.outcome.startswith("ok:")
                if ok:
                    digest(call.outcome[3:])
                else:
                    require(i and call.outcome.startswith("error:") and call.outcome[6:],
                            f"invalid outcome: {label}")
                if i:
                    require(local[i-1] == Trace(soro, call.method, ok, *call.soro[:2])
                            and rust[i-1] == Trace(sdk, call.method, ok, *call.sdk[:2]),
                            f"unpaired invocation: {label}")
                calls[name].append(dict(contract=name, sha256=artifact.sha256, **asdict(call)))
                sequence.append([call.method, call.input, call.outcome])
            actual = sha256(json.dumps(sequence, separators=(",", ":")).encode()).hexdigest()
            require(actual == BLEND_SIGNATURES[scenario], f"changed Blend scenario: {scenario}")
    journal.finish()
    return artifacts, [row for name, _ in BLEND.values() for row in calls[name]]
