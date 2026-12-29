"""Verify the ordered three-build AMM and Blend observations from the SDK tests."""
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import sys

from benchmark import BLEND
from measurements import RESOURCE_FIELDS
from paired import Costs, check_costs, decode, digest, host_batch, records, require, u32, xdr
from paired_artifacts import PROFILES, marker_hashes, rows, sdk_hashes, soro_hashes, unique
from suites import attempt
from upstream import PINS, ROOT


DIRECTORY = ROOT / "conformance"
SUITES = {"soroswap", "aquarius", "blend"}
LIMITS = [400_000_000, 40 * 1024**2]  # InvocationResourceLimits::mainnet() in SDK 30.0.0
PERMISSIONS = {
    "aquarius_calculator": 42, "aquarius_fees_collector": 42, "aquarius_locker_feed": 38,
    "aquarius_plane": 42, "aquarius_pool": 40, "aquarius_provider_factory": 38,
    "aquarius_router": 42, "aquarius_stableswap": 40,
}


def inventory():
    """Tests can run concurrently. Each test has its own fixed scenario and profile order."""
    yield "amm::soroswap_round_trip", "soroswap", [("soroswap", p, 54) for p in PROFILES]
    yield "amm::aquarius_round_trip", "aquarius", [("aquarius", "reference", 47)]
    yield "amm::aquarius_permissions", "aquarius", [(k, "reference", n) for k, n in PERMISSIONS.items()]
    for test, (_, scenarios) in BLEND.items():
        yield test, "blend", [("blend/" + case, "reference", n) for case, n in scenarios]


def pins(suite, profile):
    if suite == "blend":
        def build(name, sdk):
            return unique((case, h) for case, rev, version, h in rows(DIRECTORY / name)
                          if rev == PINS[suite][1] and version == sdk)
        return build("blend-markers.txt", "30.0.0"), build("blend-release.txt", "22.0.7")
    index = PROFILES.index(profile)
    return tuple({case: hashes[index] for case, hashes in read(DIRECTORY, suite).items()}
                 for read in (sdk_hashes, marker_hashes))


@dataclass
class Observation:
    role: str
    implementation: str
    protocol: int
    ledger: int
    timestamp: int
    target: str
    method: str
    args: str
    ok: bool
    outcome: str
    auth: list[list[tuple[str, str]]]
    events: list[tuple[str, bool]]
    before: list[tuple[str, str, int | None]]
    after: list[tuple[str, str, int | None]]
    rollback: bool
    costs: list[int]

    def record(self, label, add, history, costs):
        target = xdr(self.target)
        require(len(target) == 36 and target[:4] == u32(1) and self.ledger < 2**32, f"bad inputs: {label}")
        method = self.method.encode("ascii")
        history.update(u32(self.ledger) + self.timestamp.to_bytes(8) + target + u32(len(method)) + method
                       + xdr(self.args) + bytes([self.ok]) + xdr(self.outcome))
        check_costs(self.costs, label)
        require(all(x <= y for x, y in zip(self.costs[:2], LIMITS, strict=True)), f"stock budget exceeded: {label}")
        add(label, "Costs", tuple(self.costs))
        costs.update(b"".join(n.to_bytes(8) for n in self.costs))
        require(self.rollback == (not self.ok) and (self.ok or self.before == self.after),
                f"failed rollback: {label}")

    def effects(self):
        return self.before, self.after, self.auth, self.events, self.rollback


@dataclass
class Call:
    suite: str
    scenario: str
    profile: str
    ordinal: int
    module: str
    revision: str
    host: str
    protocol: int
    limits: list[int]
    method: str
    expected: tuple[bool, str]
    soro: Observation
    sdk: Observation
    release: Observation
    release_excess: list[int]
    disposition: str

    def check(self, label, builds, add):
        entries = (self.soro, self.sdk, self.release)
        for obs, (role, _, _, history, costs) in zip(entries, builds, strict=True):
            obs.record(f"{label} {role}", add, history, costs)
        require(self.revision == PINS[self.suite][1] and self.host == "30.0.1"
                and self.protocol == 30 and self.limits == LIMITS, f"wrong execution environment: {label}")
        for obs, (role, protocol, hashes, _, _) in zip(entries, builds, strict=True):
            require((obs.role, obs.protocol, digest(obs.implementation)) == (role, protocol, hashes[self.module]),
                    f"wrong {role} implementation: {label}")
            require(obs.method == self.method and (obs.ok, obs.outcome) == self.expected,
                    f"unexpected {role} outcome: {label}")
            require(obs.effects() == self.soro.effects(), f"{role} effects mismatch: {label}")
        Costs(self.soro.costs, self.sdk.costs).check(label)
        # Only the published protocol-20 deployments predate constructor
        # dispatch. Retain and report their counters separately from SDK 30.
        legacy = self.suite == "soroswap" and self.method == "__constructor"
        excess = [i for i, (a, b) in enumerate(zip(self.soro.costs, self.release.costs, strict=True)) if a > b]
        require(self.release_excess == excess and (legacy or not excess), f"release costs {excess}: {label}")
        require(self.disposition == "EXACT", f"failed comparison: {label}")


class Scenario:
    """Each scenario owns its digests, so one failure cannot shift the next scenario's inputs."""
    def __init__(self, suite, scenario, profile, n, fixture, local):
        self.name = scenario
        self.suite = suite
        self.ref = fixture[scenario]
        self.calls = decode(list[tuple[str, str, bool, str]], self.ref["calls"])
        require(len(self.calls) == n, f"incomplete fixture: {scenario}")
        release = "upstream" if profile == "reference" else "upstream-" + profile
        sdk, original = pins(suite, profile)
        self.builds = [("soro", 30, local, sha256(), sha256()),
                       (profile, 30, sdk, sha256(), sha256()),
                       (release, 20 if suite == "soroswap" else 22, original, sha256(), sha256())]
        self.effects = sha256()

    def check(self, row, add):
        label = f"{self.name} {row.profile} #{row.ordinal} {row.method}"
        require(row.suite == self.suite and row.ordinal < len(self.calls)
                and (row.module, row.method, *row.expected) == self.calls[row.ordinal],
                f"unexpected integration call: {label}")
        self.effects.update(json.dumps(row.sdk.effects(), separators=(",", ":")).encode() + b"\n")
        row.check(label, self.builds, add)
        for j in row.release_excess:
            print(f"{label} {RESOURCE_FIELDS[j]}: Soro {row.soro.costs[j]}, "
                  f"SDK 30 {row.sdk.costs[j]}, pre-constructor release {row.release.costs[j]}")

    def finish(self, local_costs):
        require(self.effects.hexdigest() == self.ref["effects"], f"changed {self.name} effects")
        histories = self.ref["histories"]
        for role, _, _, history, costs in self.builds:
            key = "reference" if role == "soro" and "soro" not in histories else role
            require(history.hexdigest() == histories[key], f"changed {self.name} {role} history")
            # Soro must be identical across all Soroswap profiles.
            baseline = local_costs.setdefault(self.name, costs.hexdigest()) if role == "soro" else self.ref["costs"][role]
            require(costs.hexdigest() == baseline, f"changed {self.name} {role} costs")


def check(path, suites=SUITES):
    fixture = json.loads((DIRECTORY / "integration.json").read_text(), object_pairs_hook=unique)
    local = soro_hashes(DIRECTORY)
    runs, expected, observed, counts = {}, {}, {}, {}
    for test, suite, scenarios in inventory():
        if suite not in suites:
            continue
        expected[test], observed[test] = [], []
        for name, profile, n in scenarios:
            runs[test, name, profile] = Scenario(suite, name, profile, n, fixture, local)
            expected[test].extend((name, profile, i) for i in range(n))
    failures = []
    with attempt(failures, "host costs"), host_batch() as add, attempt(failures, "read integration journal"):
        for i, raw in enumerate(records(path)):
            with attempt(failures, f"integration record {i}"):
                test = decode(str, raw.pop("test", None))
                require(decode(int, raw.pop("sequence", None)) == i and raw.pop("kind", None) == "integration"
                        and test in expected, f"unexpected integration record {i}: {test}")
                row = decode(Call, raw)
                observed[test].append((row.scenario, row.profile, row.ordinal))
                runs[test, row.scenario, row.profile].check(row, add)
                counts[row.suite] = counts.get(row.suite, 0) + 1
    for test, order in expected.items():
        with attempt(failures, test):
            require(observed[test] == order, f"missing, extra or misordered records: {test}")
    local_costs = {}
    for (test, name, profile), run in runs.items():
        with attempt(failures, f"{test} {name} {profile}"):
            run.finish(local_costs)
    if failures:
        raise ExceptionGroup("invalid integration evidence", failures)
    print(f"SDK 30 integration comparisons: {counts}")
    return counts


if __name__ == "__main__":
    check(Path(sys.argv[1]))
