"""Verify the ordered three-build AMM and Blend observations from the SDK tests."""
from collections import defaultdict
from dataclasses import dataclass, field
from hashlib import sha256
import json
from pathlib import Path
import sys

from benchmark import BLEND
from measurements import RESOURCE_FIELDS
from paired import Costs, InvalidFields, check_costs, decode, digest, host_batch, observations, require, u32, xdr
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

    def check(self, label):
        target = xdr(self.target)
        require(len(target) == 36 and target[:4] == u32(1) and self.ledger < 2**32, f"bad inputs: {label}")
        xdr(self.args)
        xdr(self.outcome)
        check_costs(self.costs, label)
        require(all(x <= y for x, y in zip(self.costs[:2], LIMITS, strict=True)), f"stock budget exceeded: {label}")
        require(self.rollback == (not self.ok) and (self.ok or self.before == self.after),
                f"failed rollback: {label}")

    def invocation(self):
        return self.ledger, self.timestamp, self.target, self.method, self.args, self.ok, self.outcome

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
    soro: Observation | None
    sdk: Observation | None
    release: Observation | None
    release_excess: list[int]
    host_errors: list[str]
    scenario_errors: list[str]

    def check(self, label, builds, pin):
        require(self.revision == PINS[self.suite][1] and self.host == "30.0.1"
                and self.protocol == 30 and self.limits == LIMITS, f"wrong execution environment: {label}")
        entries = (self.soro, self.sdk, self.release)
        for obs, (role, protocol, hashes) in zip(entries, builds, strict=True):
            require(obs is not None, f"missing {role} observation: {label}")
            obs.check(f"{label} {role}")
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
        # Physical inputs can differ at implementation-hash arguments.
        # Effects must agree, so only one copy belongs in the independent pin.
        data = [*(obs.invocation() for obs in entries), self.sdk.effects(), self.sdk.costs, self.release.costs]
        require(sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest() == pin,
                f"changed inputs, effects or reference costs: {label}")
        require(not self.host_errors, f"failed comparison: {label}: {self.host_errors}")
        for j in self.release_excess:
            print(f"{label} {RESOURCE_FIELDS[j]}: Soro {self.soro.costs[j]}, "
                  f"SDK 30 {self.sdk.costs[j]}, pre-constructor release {self.release.costs[j]}")


@dataclass
class Comparison:
    suite: str
    expected: tuple[str, str, bool, str]
    builds: list[tuple[str, int, dict[str, str]]]
    pin: str
    sequence: int | None = None
    meters: list[int] = field(default_factory=list)
    errors: list[Exception] = field(default_factory=list)

    def record(self, raw, add, local_costs, failures):
        require(decode(int, raw.pop("version", None)) == 1 and raw.pop("kind", None) == "integration",
                f"unexpected integration record {self.sequence}")
        row = decode(Call, raw)
        failures.extend(ValueError(message) for message in row.scenario_errors)
        label = f"{row.scenario} {row.profile} #{row.ordinal} {row.method}"
        require(row.suite == self.suite and (row.module, row.method, *row.expected) == self.expected,
                f"unexpected integration call: {label}")
        for obs in (row.soro, row.sdk, row.release):
            if obs and len(obs.costs) == len(RESOURCE_FIELDS):
                self.meters.append(add(f"{label} {obs.role}", "Costs", tuple(obs.costs)))
        if row.soro:
            local_costs[row.scenario, row.ordinal].add(tuple(row.soro.costs))
        row.check(label, self.builds, self.pin)


def comparisons(suites):
    fixture = json.loads((DIRECTORY / "integration.json").read_text(), object_pairs_hook=unique)
    local = soro_hashes(DIRECTORY)
    for test, suite, scenarios in inventory():
        if suite not in suites:
            continue
        for name, profile, n in scenarios:
            release = "upstream" if profile == "reference" else "upstream-" + profile
            sdk, original = pins(suite, profile)
            builds = [("soro", 30, local), (profile, 30, sdk), (release, 20 if suite == "soroswap" else 22, original)]
            calls = decode(list[tuple[str, str, bool, str]], fixture[name]["calls"])
            hashes = decode(list[str], fixture[name]["observations"][profile])
            require(len(calls) == len(hashes) == n, f"incomplete fixture: {name} {profile}")
            for i, call in enumerate(calls):
                yield (test, name, profile, i), Comparison(suite, call, builds, digest(hashes[i]))


def check(path, suites=SUITES):
    expected = unique(comparisons(suites))
    failures, host = [], []
    local_costs = defaultdict(set)
    previous = -1
    with attempt(host, "host costs"), host_batch() as add, attempt(failures, "read integration journal"):
        for i, raw in enumerate(observations(path)):
            with attempt(failures, f"integration record {i}"):
                require(type(raw) is dict and "test" in raw, f"malformed integration record {i}")
                test = decode(str, raw.pop("test"))
                key = (test, raw.get("scenario"), raw.get("profile"), raw.get("ordinal"))
                require(key in expected, f"unexpected integration record {i}: {key}")
                op = expected[key]
                with attempt(op.errors, f"integration record {i}"):
                    require(op.sequence is None, f"duplicate integration record {i}: {key}")
                    op.sequence = decode(int, raw.pop("sequence", None))
                    # Each expected identity is required exactly once. Keeping
                    # sequence numbers strictly increasing and in range permits
                    # gaps only when another record has already gone missing.
                    if not previous < op.sequence < len(expected):
                        op.errors.append(ValueError(f"misordered integration sequence {op.sequence} at record {i}"))
                    previous = op.sequence
                    op.record(raw, add, local_costs, failures)

    # Check the relative order of the available calls in each test. Missing
    # calls fail separately and never shift the remaining comparisons.
    present = defaultdict(list)
    for (test, *_), op in expected.items():
        if op.sequence is not None:
            present[test].append(op)
    for ops in present.values():
        for op, position in zip(ops, sorted(o.sequence for o in ops), strict=True):
            if op.sequence != position:
                op.errors.append(ValueError(f"misordered integration record {op.sequence}, expected {position}"))

    # A rejected cost vector affects every operation that used it. If the
    # host itself did not finish, no vector has a conclusive validation.
    invalid = host.pop().errors if host and isinstance(host[0], InvalidFields) else {}
    results, counts = [], {}
    for (test, name, profile, ordinal), op in expected.items():
        if op.sequence is None:
            op.errors.append(ValueError(f"missing integration record: {name} {profile} #{ordinal}"))
        if len(local_costs[name, ordinal]) > 1:
            op.errors.append(ValueError(f"inconsistent Soro costs across profiles: {name} #{ordinal}"))
        op.errors.extend(ValueError(invalid[m]) for m in op.meters if m in invalid)
        results.append(dict(test=test, scenario=name, profile=profile, ordinal=ordinal, method=op.expected[1],
                            sequence=op.sequence, disposition="MISMATCH" if op.errors or host else "EXACT",
                            errors=list(map(str, op.errors))))
        counts[op.suite] = counts.get(op.suite, 0) + 1
    report = dict(unresolved=list(map(str, host)), errors=list(map(str, failures)), operations=results)
    with path.with_suffix(".report.json").open("x") as output:
        json.dump(report, output, indent=2)
        output.write("\n")
    failures.extend(host)
    for op in expected.values():
        failures.extend(op.errors)
    if failures:
        raise ExceptionGroup("invalid integration evidence", failures)
    print(f"SDK 30 integration comparisons: {counts}")
    return counts


if __name__ == "__main__":
    check(Path(sys.argv[1]))
