"""Read and check version 3 of the paired meter's ordered JSONL journal."""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass, fields, is_dataclass
from functools import cache
from hashlib import sha256
from itertools import zip_longest
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryFile
from types import UnionType
from typing import get_args, get_origin

from measurements import RESOURCE_FIELDS
from paired_artifacts import check_artifacts, rows, unique
from paired_observations import (CALLBACKS, DEPOSIT, LIQUIDITY, LINKER_ERROR, UPGRADES, Control, Entry, Observation, State,
                                 check_callback, check_costs, check_decision, check_pair, check_upgrade, digest, encoded,
                                 instance_key, require, u32, vec, xdr)
from upstream import ROOT, SHA256, VOTES, cargo_executable


def meter_env(path):
    """Run the entire inventory even when the parent shell selects a single case."""
    env = dict(os.environ, SORO_METER_EVIDENCE=str(path))
    for key in ("SORO_METER_CASE", "SORO_METER_LOCAL"):
        env.pop(key, None)
    return env


class Snapshots:
    """Scenario-local definitions, in Soro then SDK, before then after order."""
    def __init__(self):
        self.entries = []
        self.states = []

    def resolve(self, cls, value):
        table = self.states if cls is State else self.entries
        if type(value) is int:
            require(0 <= value < len(table), f"unknown snapshot reference {value}")
            return table[value]
        result = decode(cls, value, self if cls is State else None)
        table.append(result)
        return result


def decode(cls, value, snapshots=None):
    """Exact JSON types and fields, including nested objects. bool isn't a counter."""
    if cls is Control:
        # Control invocations are self-contained and never enter the scenario's tables.
        snapshots = None
    if get_origin(cls) is UnionType:
        inner, null = get_args(cls)
        require(null is type(None), "expected nullable field")
        return None if value is None else decode(inner, value, snapshots)
    if get_origin(cls) is list:
        require(type(value) is list, f"expected {cls}")
        item, = get_args(cls)
        if snapshots is not None and item == Entry:
            return [snapshots.resolve(Entry, v) for v in value]
        return [decode(item, v) for v in value]
    if get_origin(cls) is tuple:
        types = get_args(cls)
        require(type(value) is list and len(value) == len(types), f"expected {cls}")
        return tuple(decode(t, v) for t, v in zip(types, value, strict=True))
    if is_dataclass(cls):
        schema = {f.name: f.type for f in fields(cls)}
        require(type(value) is dict and value.keys() == schema.keys(), f"invalid {cls.__name__} fields")
        return cls(**{k: snapshots.resolve(t, value[k]) if snapshots is not None and t is State
                      else decode(t, value[k], snapshots) for k, t in schema.items()})
    if type(value) is not cls:
        raise ValueError(f"expected {cls.__name__}, got {value!r}")
    if cls is int:
        require(0 <= value < 2**63, f"invalid counter {value}")
    return value


def observations(path):
    """Retain a malformed line's position so later observations can still be checked."""
    def invalid_number(value):
        raise ValueError(f"expected integer, got {value}")

    with path.open("rb") as file:
        for line in file:
            try:
                if line.endswith(b"\n"):
                    yield json.loads(line.decode(), object_pairs_hook=unique,
                                     parse_float=invalid_number, parse_constant=invalid_number)
                    continue
            except ValueError:
                pass
            yield {"malformed": line.decode(errors="replace")}


def records(path, version=1):
    with path.open(encoding="utf-8") as file:
        for i, line in enumerate(file):
            require(line.endswith("\n"), f"{path}: truncated line {i + 1}")
            row = json.loads(line, object_pairs_hook=unique)
            require(type(row) is dict and decode(int, row.pop("version", None)) == version,
                    f"{path}: invalid version at line {i + 1}")
            yield row


@dataclass
class Costs:
    soro: list[int]
    sdk: list[int]

    def check(self, label, dimensions=len(RESOURCE_FIELDS)):
        for values in (self.soro, self.sdk):
            check_costs(values, label)
        for i, (metric, a, b) in enumerate(zip(RESOURCE_FIELDS, self.soro, self.sdk, strict=True)):
            if i < dimensions:
                require(a <= b, f"{label}: {metric} {a} exceeds {b}")


@dataclass
class Linker:
    method: str
    outcome: str
    costs: Costs
    soro: Observation
    sdk: Observation


@dataclass
class Companion:
    case: str
    upstream: str
    protocol: int
    sdk_protocol: int
    soro: str
    sdk: str


@dataclass
class Module(Companion):
    suite: str
    revision: str
    full: list[int] | None
    core: list[int] | None
    linker: Linker | None
    companion: Companion | None


@dataclass
class Inventory:
    host: str
    profile: str
    filter: str
    local: str | None
    modules: list[Module]


@dataclass
class Child:
    pair: str
    prior: int
    instance: int
    code: int

    def check(self, obs, label):
        ledger = obs.inputs.ledger
        require(self.prior == ledger + 4095 and self.instance == self.code == ledger + 518400,
                f"pair expiry inconsistent with creation ledger: {label}")
        address = xdr(obs.outcome)
        require(len(address) == 40 and address[:8] == u32(18) + u32(1), f"wrong pair address: {label}")
        key = instance_key(address[8:].hex())
        require(all(k != key for k, _, _ in obs.before.storage), f"pre-existing pair: {label}")
        executable = u32(19) + u32(0) + bytes.fromhex(digest(self.pair))
        require(any(k == key and xdr(v).startswith(executable) and ttl == self.instance
                    for k, v, ttl in obs.after.storage), f"wrong pair instance or expiry: {label}")
        require(dict(obs.before.code).get(self.pair) == self.prior
                and dict(obs.after.code).get(self.pair) == self.code, f"wrong pair code expiry: {label}")


@dataclass
class Call:
    case: str
    scenario: str
    ordinal: int
    method: str
    deployment: bool
    implementations: list[str]
    soro: Observation
    sdk: Observation
    control: Control | None
    costs: Costs
    probe: Costs | None
    child: Child | None
    disposition: str

    @property
    def identity(self):
        return self.case, self.scenario, self.ordinal, self.method


@dataclass
class Summary:
    calls: int
    constructors: int
    approved: int
    regressions: int


@dataclass
class Run:
    inventory: Inventory
    calls: list[Call]
    summary: Summary


STELLAR = {
    "modular-account": "modular_account",
    "stellar-upgrade": "upgradeable_contract/old_contract",
}
UPGRADE_COMPANIONS = {
    STELLAR["stellar-upgrade"]: "upgradeable_contract/new_contract",
    "examples/upgradeable/lazy-v1": "examples/upgradeable/lazy-v2",
    "examples/upgradeable/v2": "examples/upgradeable/v1",
}
COMPANIONS = {"examples/fungible-votes": VOTES, **UPGRADE_COMPANIONS}
APPROVALS = {
    DEPOSIT: SHA256["privacy_pools_sdk30"],
    LIQUIDITY: SHA256["aquarius_calculator_sdk30"],
}
# Keep rejected calls and retries in the independent Governor inventory.
GOVERNOR = {
    ("governor_admin", "clawback removes delegated voting power"):
        "@ initialize mint delegate set_admin clawback clawback get_votes",
    ("governor_bonding", "bond, accrue emissions and withdraw"):
        "@ initialize deposit set_emis claim claim withdraw total_supply",
    ("governor_core", "council cancellation, snapshot expiry and upgrade"):
        "@ initialize settings vote_token propose propose cancel cancel propose cancel "
        "close execute propose vote close execute",
    ("governor_core", "execute a nested authorized treasury transfer against live voting contracts"):
        "@ initialize propose propose vote get_proposal_votes close execute execute",
    ("governor_core", "replace council after quorum and timelock"):
        "@ initialize propose close vote vote get_vote close execute execute council",
    ("governor_subcall", "forward governor authority"): "@ initialize subcall call_subcall",
    ("governor_token", "delegated transfer, allowance and historical votes"):
        "@ initialize mint set_vote_sequence approve transfer_from allowance burn_from "
        "burn_from delegate get_votes get_past_votes get_past_total_supply total_supply",
}
# A matching edit to the journal and paired-calls.txt must not drop an
# approval's setup or recovery, a callback, or any post-upgrade operation.
REQUIRED_TRACES = {
    **GOVERNOR,
    DEPOSIT[:2]: "@ deposit deposit",
    LIQUIDITY[:2]: "@ init_admin set_pools_plane get_liquidity get_pools_plane",
    **{(STELLAR["modular-account"], name): "@ __check_auth" for name in CALLBACKS},
    **{(name.partition("::")[0], name): " ".join("@" if s.method == "__constructor" else s.method for s in steps)
       for name, steps in UPGRADES.items()},
}


NATIVE = ("oz", "stellar")
# These tests only deploy the root, inspect setup or invoke dependencies.
DEPLOYMENT_ONLY = {
    "examples/fungible-governor/token::test::initialization",
    "examples/multisig-smart-account/account::test::create_account",
    "examples/multisig-smart-account/spending-limit-policy::test::spending_history_past_the_cap_exceeds_the_ledger_entry_limit",
    "examples/sac-admin-generic::test::test_sac_generic_e2e_mint_and_clawback",
    "token::test::decimal_is_over_eighteen",
}


def test_titles(path):
    """Read the inventory's single-line Soro declarations independently of meter output."""
    for source in (path, path.with_suffix(".test.soro")):
        for line in source.read_text().splitlines():
            line = line.strip()
            if not line.startswith("test "):
                continue
            head, quote, rest = line.partition('"')
            name, end, tail = rest.partition('"')
            require(head.strip() == "test" and quote and name and end, f"bad test title: {line}")
            if tail.strip().startswith(("with ", "(")):  # Fixture or parameterized test.
                continue
            require(tail.strip().startswith("{"), f"unsupported test declaration: {line}")
            yield name


def expected_inventory(suites, selection, root, local=None):
    modules, traces = [], []
    for suite in suites:
        for line in (root / f"conformance/{suite}-tests.txt").read_text().splitlines():
            if not line.startswith(" ") and line:
                case, file, count = line.split("\t")
                if count == "dependency" or selection not in case:
                    continue
                modules.append((suite, case))
                selected = 0
                for name in test_titles(root / "examples" / file):
                    if name.startswith("local::"):
                        if (case, name) != (selection, local):
                            continue
                    elif suite in NATIVE and not name.startswith(case + "::"):
                        continue
                    selected += 1
                    package = name.startswith("examples/fungible-votes::package_votes::")
                    traces.append((VOTES if package else case, name))
                require(selected, f"no selected scenarios: {case}")
    require(len(traces) == len(set(traces)), "duplicate expected scenario")
    return modules, traces


@cache
def call_inventory():
    """Keep the reviewed traces independent of both the journal and temporary suite roots."""
    lines = Path(__file__).with_name("paired-calls.txt").read_text().splitlines()
    pins = {}
    for line in lines:
        if line.startswith("#"):
            continue
        case, name, sequence = line.split("\t")
        trace = case, name
        require(trace not in pins, f"duplicate call inventory: {trace}")
        ops = []
        for block in sequence.split():
            methods, star, count = block.partition("*")
            repeats = int(count) if star else 1
            require(repeats > 0, f"invalid repetition: {trace} {block}")
            ops.extend(methods.split(",") * repeats)
        require(ops and ops[0] == "@", f"missing pinned deployment: {trace}")
        pins[trace] = ops
    return pins


def expected_calls(trace):
    pins = call_inventory()
    require(trace in pins, f"missing call inventory: {trace}")
    if trace[0] in UPGRADE_COMPANIONS or trace[0] == STELLAR["modular-account"]:
        require(trace in REQUIRED_TRACES, f"unreviewed upgrade or callback: {trace}")
    if trace in REQUIRED_TRACES:
        require(pins[trace] == REQUIRED_TRACES[trace].split(), f"call inventory differs from required trace: {trace}")
    for i, op in enumerate(pins[trace]):
        if op == "@":
            yield i, "__constructor", True, False
        else:
            yield i, op.removeprefix("+"), False, op.startswith("+")


@cache
def observation_pins():
    return unique(rows(Path(__file__).with_name("paired-observations.txt")))


def observation_group(case, scenario):
    # Each supplemental test runs separately alongside the regular scenarios.
    return f"{case} {scenario}" if scenario.startswith("local::") else case


def observation_digests(run):
    groups = {}

    def add(key, record):
        if key not in groups:
            groups[key] = sha256()
        # Hash resolved observations, independent of the writer's choice of
        # snapshot references. Stream one call at a time for long histories.
        line = json.dumps(record, default=vars, sort_keys=True, separators=(",", ":"))
        groups[key].update((line + "\n").encode())

    for module in run.inventory.modules:
        if module.linker:
            add(module.case, [module.case, module.linker.method, module.linker.sdk])
    for call in run.calls:
        add(observation_group(call.case, call.scenario), [*call.identity, call.deployment, call.sdk])
    return {key: group.hexdigest() for key, group in groups.items()}


def check_observations(runs):
    """Two matching hosts must still execute the reviewed workload."""
    pins = observation_pins()
    changes = [
        f"changed SDK observations: {key} [{run.inventory.profile}]: "
        f"expected {pins.get(key, 'missing pin')}, got {actual}"
        for run in runs for key, actual in observation_digests(run).items()
        if actual != pins.get(key)
    ]
    require(not changes, "\n".join(changes))


def check_modules(inventory, expected):
    require(inventory.host == "30.0.1", "wrong meter host")
    require([(m.suite, m.case) for m in inventory.modules] == expected, "wrong module inventory")
    targets = {}
    for m in inventory.modules:
        require(m.case not in targets and m.protocol and m.sdk_protocol, f"invalid module {m.case}")
        targets[m.case] = [[digest(m.soro), digest(m.sdk)]]
        companion = COMPANIONS.get(m.case)
        if companion:
            c = m.companion
            require(c and c.case == companion and c.protocol, f"missing companion {companion}")
            pair = [digest(c.soro), digest(c.sdk)]
            if companion == VOTES:
                targets[VOTES] = [pair]
            else:
                require(c.soro != m.soro and c.sdk != m.sdk, f"indistinct upgrade targets {m.case}")
                targets[m.case].append(pair)
                if m.case == "examples/upgradeable/v2":
                    targets[m.case].reverse()  # Starts at the companion v1.
        else:
            require(m.companion is None, f"unexpected companion: {m.case}")
        for size in (m.full, m.core):
            if m.suite in ("amm", "protocol"):
                require(size and len(size) == 2 and 0 < size[0] <= size[1], f"invalid sizes: {m.case}")
            else:
                require(size is None, f"unexpected size: {m.case}")
        marker = m.case.startswith(("soroswap_", "aquarius_", "governor_"))
        require((m.linker is not None) == marker, f"unexpected linker coverage: {m.case}")
        if m.linker:
            require((m.linker.method, m.linker.outcome) == ("_", "WasmVm(UnexpectedSize)"),
                    f"wrong linker result: {m.case}")
            m.linker.costs.check(m.case + " linker")
            check_pair(m.linker, (m.case, "_"))
            probe = m.linker.soro
            require(probe.inputs.args == encoded(vec()) and not probe.auth
                    and probe.inputs.auth_mode == "enforcing" and not probe.inputs.auth_entries
                    and probe.outcome == encoded(LINKER_ERROR), f"wrong linker observation: {m.case}")
    return targets


# Other suites install an existing fixture at the end of a scenario.
SHARED_UPGRADES = {
    ("aquarius_fees_collector", "upgrade cancellation and completion", 8, "apply_upgrade"): "aquarius_plane",
    ("aquarius_locker_feed", "emergency upgrade", 7, "apply_upgrade"): "aquarius_plane",
    ("governor_core", "council cancellation, snapshot expiry and upgrade", 15, "execute"): "governor_subcall",
    ("reflector_pulse", "history crosses a 128-bit limb and expires after 256 periods", 13, "update_contract"):
        "reflector_beam",
}


def check_roles(trace, calls, targets):
    pairs = targets[trace[0]]
    switch = len(calls)
    if len(pairs) == 2:
        # The first upgrade installs the second implementation. A rejected
        # retry or same-version upgrade must keep using the installed pair.
        switch = REQUIRED_TRACES[trace].split().index("upgrade") + 1
    require(all(c.deployment for c in calls) == (trace[1] in DEPLOYMENT_ONLY),
            f"unexpected deployment-only coverage: {trace}")
    for i, call in enumerate(calls):
        pair = pairs[0] if i < switch else pairs[1]
        require(pair[0] != pair[1] and call.implementations == pair, f"wrong implementation {call.identity}")
        upgrade = pairs[1] if len(pairs) == 2 and call.method == "upgrade" else None
        check_pair(call, call.identity, deployment=call.deployment, upgrade=upgrade,
                   approved=call.identity in APPROVALS, probe=call.probe)
        fixed = len(pairs) == 2 and i == switch - 1
        require((call.control is not None) == (fixed or call.identity in APPROVALS),
                f"wrong control coverage {call.identity}")
        if fixed:
            Costs(call.costs.soro, call.control.costs).check(f"{call.identity} fixed target")
        created = call.case == "soroswap_factory" and call.method == "create_pair" and call.soro.success
        require(created == (call.child is not None), f"wrong pair creation result: {call.identity}")
        if call.child:
            # Both hosts already agree. check_soroswap also binds this summary to the release pins.
            call.child.check(call.soro, call.identity)
        if fixture := SHARED_UPGRADES.get(call.identity):
            require(fixture in targets and call.soro.upgrade == targets[fixture][0][0],
                    f"wrong fixture upgrade {call.identity}")
        elif trace[0] not in UPGRADE_COMPANIONS:
            require(call.soro.upgrade is None, f"unexpected upgrade {call.identity}")
    if trace[0] == STELLAR["modular-account"]:
        check_callback(*calls)
    if trace[0] in UPGRADE_COMPANIONS:
        check_upgrade(calls, pairs[1][0])


def check_run(run, expected, scenarios):
    inv = run.inventory
    targets = check_modules(inv, expected)
    required = {key for key in APPROVALS if key[0] in targets and (key != DEPOSIT or inv.local == key[1])}
    approved = set()
    traces = {}
    previous = None
    for call in run.calls:
        label = call.identity
        trace = call.case, call.scenario
        require(call.case in targets and call.scenario and call.method, f"invalid call {label}")
        require(previous == trace or trace not in traces, f"interleaved trace {label}")
        previous = trace
        calls = traces.setdefault(trace, [])
        require(call.ordinal == len(calls), f"wrong ordinal {label}")
        if not calls:
            require(call.deployment, f"missing initial deployment {label}")
        calls.append(call)
        require(not call.deployment or call.method == "__constructor", f"bad deployment {label}")
        require(len(call.implementations) == 2, f"incomplete implementations {label}")
        probe = call.case == STELLAR["modular-account"] and call.method == "__check_auth"
        require((call.probe is not None) == probe, f"wrong probe coverage {label}")
        if call.probe:
            call.probe.check(f"{label} protected")
        if label in required:
            require(call.disposition == "APPROVED_DIFFERENCE" and call.implementations[1] == APPROVALS[label]
                    and not call.deployment, f"wrong approved difference {label}")
            call.costs.check(label, 2 if label == DEPOSIT else 16)
            require(call.costs.soro[0] < call.costs.sdk[0] and call.costs.soro[0] <= 100_000_000,
                    f"wrong approved CPU costs {label}")
            approved.add(label)
        else:
            require(call.disposition == "EXACT", f"wrong disposition {label}")
            call.costs.check(label)
    require(list(traces) == scenarios,
            f"wrong scenario inventory or order: missing {set(scenarios) - traces.keys()}, "
            f"extra {traces.keys() - set(scenarios)}")
    for trace, calls in traces.items():
        actual = ((c.ordinal, c.method, c.deployment, c.child is not None) for c in calls)
        for want, got in zip_longest(expected_calls(trace), actual):
            if want != got:
                raise ValueError(f"{inv.profile} {trace}: wrong call (ordinal, method, deployment, child): "
                                 f"expected {want}, got {got}")
        check_roles(trace, calls, targets)
    require(required == approved, f"missing approved differences: {required - approved}")
    for key in required:
        check_decision(key, traces[key[:2]])
    if inv.local:
        require((inv.filter, inv.local) in traces, "missing local comparison")
    constructors = sum(c.deployment for c in run.calls)
    require(len(run.calls) > constructors + len(approved)
            and run.summary == Summary(len(run.calls), constructors, len(approved), 0),
            f"incomplete meter run: {run.summary}")


class InvalidFields(ValueError):
    def __init__(self, errors):
        self.errors = errors
        super().__init__("invalid paired evidence: " + "; ".join(errors.values()))


@contextmanager
def host_batch():
    """Send each distinct typed field from the decoded observations to the pinned host once."""
    seen = {}

    def add(label, kind, value):
        key = kind, value
        if key not in seen:
            seen[key] = len(seen)
            batch.write(json.dumps([f"{label} {kind}", {kind: value}]) + "\n")
        return seen[key]

    # Some journals are hundreds of MB. Never reopen the caller's journal by name.
    with TemporaryFile(mode="w+", encoding="ascii") as batch:
        yield add
        batch.seek(0)
        result = subprocess.run([cargo_executable("build", "--example", "paired_evidence")],
                                cwd=ROOT, stdin=batch, stderr=subprocess.PIPE, text=True)
        if result.returncode == 2:
            errors = unique(decode(list[tuple[int, str]], json.loads(result.stderr)))
            require(errors and max(errors) < len(seen), "invalid host batch error indices")
            raise InvalidFields(errors)
        require(result.returncode == 0, f"invalid paired evidence: {result.stderr.strip()}")


def host_checks(runs):
    def observation(label, obs, costs):
        add(label, "Costs", tuple(costs))
        add(label, "Args", obs.inputs.args)
        for mock in obs.inputs.mocks:
            add(label, "Mock", mock)
        for entry in obs.inputs.auth_entries:
            add(label, "Entry", entry)
        add(label, "Outcome", obs.outcome)
        if obs.expected not in ("success", "failure", "test"):
            add(label, "Outcome", obs.expected)
        for auth in obs.auth:
            add(label, "Auth", auth)
        if obs.inputs.auth_mode == "enforcing" and obs.auth:
            # A rollback restores the enforcing trackers' unverified state.
            require(obs.success, f"authenticated entries after rollback: {label}")
            add(label, "EnforcedAuth", (tuple(obs.inputs.auth_entries), tuple(obs.auth)))
        for event in obs.events:
            add(label, "Event", event)
        for state in (obs.before, obs.after):
            for key, value, _ in state.storage:
                add(label, "Storage", (key, value))

    def pair(label, row):
        add(label, "Method", row.method)
        observation(f"{label} soro", row.soro, row.costs.soro)
        observation(f"{label} sdk", row.sdk, row.costs.sdk)

    with host_batch() as add:
        for run in runs:
            for module in run.inventory.modules:
                if module.linker:
                    pair(f"{module.case} linker", module.linker)
            for call in run.calls:
                label = call.identity
                pair(label, call)
                if call.probe:
                    add(f"{label} probe soro", "Costs", tuple(call.probe.soro))
                    add(f"{label} probe sdk", "Costs", tuple(call.probe.sdk))
                if d := call.control:
                    add(label, "Method", d.method)
                    observation(f"{label} control", d.observation, d.costs)
                    if d.recording_nonce:
                        add(label, "Storage", d.recording_nonce[:2])


def read_runs(path, suites, selection, *, profiles=("reference",), local=None, root=ROOT,
              native_artifacts=None):
    expected, scenarios = expected_inventory(suites, selection, root, local)
    native = tuple(suites) == NATIVE and not selection
    for case in STELLAR.values():
        if native or selection == case:
            traces = [trace for trace in scenarios if trace[0] == case]
            pinned = [trace for trace in call_inventory() if trace[0] == case]
            required = [trace for trace in REQUIRED_TRACES if trace[0] == case]
            require((native or expected == [("stellar", case)]) and traces == pinned == required,
                    f"incomplete Stellar scenario inventory: {case}")
    if selection == "governor_":
        require(len(expected) == 5 and set(scenarios) == GOVERNOR.keys(),
                "incomplete Governor scenario inventory")
    rows = iter(enumerate(records(path, version=3)))

    def next_record():
        i, row = next(rows, (None, None))
        require(row is not None and decode(int, row.pop("sequence", None)) == i,
                f"{path}: missing or misordered record {i}")
        return row.pop("kind", None), row

    result = []
    for profile in profiles:
        kind, row = next_record()
        require(kind == "inventory", f"missing inventory: {profile}")
        inv = decode(Inventory, row)
        require((inv.profile, inv.filter, inv.local) == (profile, selection, local),
                f"wrong inventory: {profile}")
        calls = []
        trace = None
        kind, row = next_record()
        while kind == "call":
            current = row.get("case"), row.get("scenario")
            if current != trace:
                trace, snapshots = current, Snapshots()
            calls.append(decode(Call, row, snapshots))
            kind, row = next_record()
        require(kind == "summary", f"missing summary: {profile}")
        run = Run(inv, calls, decode(Summary, row))
        check_run(run, expected, scenarios)
        if native:
            methods = [(c.case, c.method) for c in calls if not c.deployment]
            coverage = len(inv.modules), len(scenarios), run.summary.constructors, len(methods), len(set(methods))
            require(coverage == (89, 573, 674, 3859, 415),
                    f"incomplete paired native test measurements (modules, scenarios, deployments, calls, entry points): {coverage}")
        if native or selection == "examples/":
            verifier = [c for c in calls if c.case == "examples/confidential/verifier"]
            require(len(verifier) == 62 and sum(c.deployment for c in verifier) == 15,
                    "expected 15 verifier deployments and 47 methods")
        check_artifacts(inv, root, native_artifacts)
        result.append(run)
    require(next(rows, None) is None, f"{path}: unexpected trailing evidence")
    host_checks(result)
    check_observations(result)
    return result


def report(run, details=False):
    inv, s = run.inventory, run.summary
    print(f"{inv.filter or 'all'} [{inv.profile}]: {len(inv.modules)} modules, "
          f"{s.constructors} deployments, {s.calls - s.constructors} calls, "
          f"{sum(m.linker is not None for m in inv.modules)} linker probes, "
          f"{s.calls - s.approved} exact, {s.approved} approved differences, {s.regressions} regressions")
    if details:
        print("Soro CPU / SDK CPU   Case, scenario and invocation")
        for c in run.calls:
            print(f"{c.costs.soro[0]:9,} / {c.costs.sdk[0]:9,}   {c.case} · {c.scenario} "
                  f"#{c.ordinal} {c.method} ({c.disposition})")
            if c.probe:
                print(f"{c.probe.soro[0]:9,} / {c.probe.sdk[0]:9,}     Probe.protected (includes callback)")
            if c.method == "upgrade" and c.control:
                print(f"{c.costs.soro[0]:9,} / {c.control.costs[0]:9,}     upgrade to identical code")


def reflector(run):
    methods = [c for c in run.calls if not c.deployment]
    full = "full 256-asset subscription"
    required = {
        ("reflector_beam", full, 6, "tracked_until"),
        ("reflector_beam", full, 7, "tracked_until"),
        ("reflector_beam", "independent consumers only increase shared feed expirations", 6, "track"),
    }
    require(required <= {c.identity for c in methods}, "missing Beam subscription or consumer calls")
    require(any(c.case == "reflector_pulse" and c.scenario == "full 256-asset updates and history boundary"
                for c in methods), "missing full Pulse updates")
    for case, minimum in (("reflector_pulse", 112), ("reflector_beam", 42)):
        require(sum(c.case == case and c.scenario.startswith("partial chunks") for c in methods) >= minimum,
                f"missing {case} chunk boundaries")
    require(run.summary.constructors >= 53 and len(methods) >= 288, "missing Reflector calls")


SUPPLEMENTAL = {
    "alloc-boundaries": ("alloc", "local::allocation_boundaries"),
    "alloc-growth": ("alloc", "local::capacity_growth"),
    "liquidity-billion": ("liquidity_pool", "local::balanced_1000000000"),
    "liquidity-large": ("liquidity_pool", "local::balanced_13043817825332782212"),
    "multisig-expiry": ("examples/multisig-smart-account/account", "local::expand a full rule with optional expiry"),
    "deposits-order": (DEPOSIT[0], "local::a commitment equal to the field order"),
    "deposits-largest": (DEPOSIT[0], "local::the largest commitment"),
    "deposits": DEPOSIT[:2],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["reflector", "governor", "oz", *STELLAR, "deposits", "aquarius",
                                         "native", "supplemental"])
    parser.add_argument("path", type=Path)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    if args.suite == "supplemental":
        for name, (case, label) in SUPPLEMENTAL.items():
            run, = read_runs(args.path / f"{name}.jsonl", NATIVE, case, local=label)
            report(run, args.details)
        return
    if args.suite == "reflector":
        run, = read_runs(args.path, ("protocol",), "reflector")
        reflector(run)
    elif args.suite == "governor":
        run, = read_runs(args.path, ("protocol",), "governor_")
        require(run.summary.constructors == 7 and run.summary.calls == 70, "missing Governor calls")
    elif args.suite == "oz":
        run, = read_runs(args.path, NATIVE, "examples/")
    elif args.suite in STELLAR:
        run, = read_runs(args.path, NATIVE, STELLAR[args.suite])
    elif args.suite == "deposits":
        run, = read_runs(args.path, NATIVE, DEPOSIT[0], local=DEPOSIT[1])
    elif args.suite == "aquarius":
        run, = read_runs(args.path, ("amm",), "aquarius_")
        require(run.summary.constructors >= 38 and run.summary.calls - run.summary.constructors >= 283,
                "missing Aquarius calls")
    else:
        run, = read_runs(args.path, NATIVE, "")
    report(run, args.details)


if __name__ == "__main__":
    main()
