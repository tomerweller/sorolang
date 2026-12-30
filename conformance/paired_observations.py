"""Offline checks of the paired hosts' XDR inputs, results and ledger snapshots."""
from base64 import b64decode, b64encode
from dataclasses import dataclass, replace

from measurements import RESOURCE_FIELDS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_costs(values, label, *, child=False):
    """Nested frames can reuse memory already charged to the parent."""
    require(len(values) == len(RESOURCE_FIELDS), f"incomplete costs: {label}")
    require(values[0] > 0 and (child or values[1] > 0) and values[12] > 0,
            f"{label}: missing CPU, memory or fee")


def digest(value):
    require(len(value) == 64 and set(value) <= set("0123456789abcdef"), f"invalid SHA-256: {value}")
    return value


def encoded(data):
    return b64encode(data).decode("ascii")


def xdr(value):
    data = b64decode(value, validate=True)
    require(data and len(data) % 4 == 0 and encoded(data) == value, "invalid XDR envelope")
    return data


def u32(n):
    return n.to_bytes(4, "big")


def sc_u32(n: int) -> bytes:
    return u32(3) + u32(n)


def sc_i128(n: int) -> bytes:
    return u32(10) + n.to_bytes(16, "big", signed=True)


def vec(*items):
    return u32(16) + u32(1) + u32(len(items)) + b"".join(items)


def opaque(tag, data):
    return u32(tag) + u32(len(data)) + data + bytes(-len(data) % 4)


def addr(n):
    return u32(18) + u32(1) + n.to_bytes(32, "big")


def instance_key(target):
    return encoded(u32(6) + u32(1) + bytes.fromhex(target) + u32(20) + u32(1))


STOCK = [100_000_000, 40 * 1024**2]
DEFAULT_TTLS = (4096, 16, 6_312_000)
VOID = u32(1)
EXHAUSTED = u32(2) + u32(7) + u32(5)
LINKER_ERROR = u32(2) + u32(1) + u32(9)
TARGET = "b3a09716a6ddbc85a3f281869a66928171cc914ef56dd1ac8297b49a243d2d17"
DEPOSIT = ("privacy-pools/contract", "local::later deposits fit the stock budget", 2, "deposit")
LIQUIDITY = ("aquarius_calculator", "test_out_of_fuel", 3, "get_liquidity")


@dataclass
class Inputs:
    target: str
    ledger: int
    timestamp: int
    protocol: int
    limits: list[int] | None
    args: str
    mocks: list[str]
    auth_mode: str
    auth_entries: list[str]
    ttl_limits: tuple[int, int, int] = DEFAULT_TTLS


Entry = tuple[str, str, int | None]


@dataclass
class State:
    storage: list[Entry]
    code: list[tuple[str | None, int | None]]

    def check(self, label, instance, root_code, ledger):
        keys = set()
        for key, value, ttl in self.storage:
            require(key not in keys and ttl is not None and ttl < 2**32, f"invalid storage: {label}")
            keys.add(key)
            # trace::snapshot drops expired temporary data. Archived
            # persistent entries remain visible until the host restores them.
            if xdr(key)[-4:] == u32(0):
                require(ttl >= ledger, f"expired temporary entry: {label}")
            data = xdr(value)
            if key == instance:
                # trace::snapshot masks the measured WASM hash, leaving the
                # executable discriminant and instance storage intact.
                require(data.startswith(u32(19) + bytes(36)), f"wrong measured WASM instance: {label}")
        require(instance is None or instance in keys, f"missing instance: {label}")
        code = dict(self.code)
        require(root_code in code and len(code) == len(self.code), f"invalid root code: {label}")
        for code, ttl in self.code:
            if code is not None:
                digest(code)
            require(ttl is not None and ttl < 2**32, f"invalid code TTL: {label}")


@dataclass
class Observation:
    inputs: Inputs
    expected: str
    success: bool
    outcome: str
    exceeded: list[bool]
    auth: list[tuple[str, str]]
    events: list[str]
    upgrade: str | None
    before: State
    after: State
    rollback: bool

    def check(self, label, costs, limits, deployment=False, *, root_code=None, account=None):
        i = self.inputs
        digest(i.target)
        require(i.ledger < 2**32, f"invalid ledger: {label}")
        persistent, temporary, maximum = i.ttl_limits
        require(0 < persistent <= maximum < 2**32 and 0 < temporary <= maximum and i.ledger + maximum <= 2**32,
                f"invalid TTL limits: {label}")
        require(i.protocol == 30 and i.limits == limits, f"wrong host limits or protocol: {label}")
        check_costs(costs, label)
        args = xdr(i.args)
        require(len(args) >= 12 and args.startswith(vec()[:8]), f"missing argument vector: {label}")
        for mock in i.mocks:
            xdr(mock)
        create = deployment and i.target == TARGET
        modes = ("recording", "recording_root") if create else ("enforcing", "recording")
        require(i.auth_mode in modes, f"invalid auth mode: {label}")
        require(i.auth_mode == "enforcing" or not i.auth_entries, f"entries in recording mode: {label}")
        for entry in i.auth_entries:
            xdr(entry)
        result = xdr(self.outcome)
        require(self.success != result.startswith(u32(2)), f"wrong outcome flags: {label}")
        require(self.expected in ("success" if self.success else "failure", self.outcome)
                or self.expected == "test" and label[:2] == ("fuzzing", "fuzzing::proptest::test"),
                f"unexpected result: {label}")
        require(self.rollback != self.success, f"wrong rollback flag: {label}")
        require(self.exceeded == [bool(limits and costs[0] > limits[0]), False, False, False]
                and (limits is None or costs[1] <= limits[1])
                and (not self.exceeded[0] or result == EXHAUSTED), f"wrong budget evidence: {label}")
        for signer, invocation in self.auth:
            xdr(signer)
            xdr(invocation)
        # The journal's [emitter, topics, data] ScVal is 12 bytes larger
        # than the host ContractEvent. System events can add more charges.
        event_bytes = sum(len(xdr(event)) - 12 for event in self.events)
        require(costs[7] >= event_bytes, f"unmetered contract events: {label}")
        if self.upgrade is not None:
            digest(self.upgrade)
            require(all(self.upgrade in dict(state.code) for state in (self.before, self.after)),
                    f"missing upgrade code: {label}")
        instance = instance_key(account or i.target)
        self.before.check(label, None if deployment else instance, root_code, i.ledger)
        self.after.check(label, instance if self.success else None, root_code, i.ledger)
        if deployment and self.success:
            require(result == VOID, f"wrong deployment result: {label}")
            if create:
                require(all(k != instance for k, _, _ in self.before.storage), f"pre-existing deployment: {label}")
                require(self.auth == deployment_auth(args), f"wrong deployment authorization: {label}")
        if not self.success:
            require(self.before == self.after and not self.events and self.upgrade is None,
                    f"failed rollback: {label}")
        elif self.upgrade is not None or self.before != self.after:
            self.check_storage_costs(label, costs, instance_key(i.target), deployment)

    def check_storage_costs(self, label, costs, instance, deployment):
        """Lower bounds only: the footprint can include unchanged and rolled-back writes."""
        ledger = self.inputs.ledger
        prior = {k: (v, ttl) for k, v, ttl in self.before.storage}
        writes = write_bytes = 0
        persistent = temporary = persistent_bumps = temporary_bumps = 0
        reads = 1  # The target instance, even when unchanged.
        for key, value, ttl in self.after.storage:
            old, until = prior.pop(key, (None, ledger))
            if deployment and key == instance and self.inputs.target != TARGET:
                # Test::install preinstalls an empty custom-ID instance outside
                # the meter. Only growth is certain; its initial TTL isn't recorded.
                old, until = encoded(u32(19) + bytes(40)), ttl
            if key == instance and not deployment:
                require(ttl >= until, f"shortened instance TTL: {label}")
            # The snapshot masks the executable hash on both sides, even
            # when switching implementations is the only committed change.
            written = value != old or (key == instance and self.upgrade is not None)
            if not written and ttl == until:
                continue
            reads += key != instance
            raw = xdr(key)
            # LedgerEntry adds lastModifiedLedgerSeq and two extension tags
            # to the ContractData ledger key and value.
            size = len(raw) + len(xdr(value)) + 12
            previous = len(raw) + len(xdr(old)) + 12 if old else 0
            if written:  # A TTL extension alone needs only read access.
                writes += 1
                write_bytes += size
            # Charge growth for the remaining lifetime and the full new
            # size for additional ledgers, as in host invocation_metering.
            until = max(ledger, until)
            rent = max(0, size - previous) * (until - ledger) + size * max(0, ttl - until)
            if raw[-4:] == u32(0):  # Temporary data, including recording nonces.
                temporary += rent
                temporary_bumps += rent > 0
            else:
                persistent += rent
                persistent_bumps += rent > 0

        # Deleted entries still occupy read/write slots, but have no final bytes.
        writes += len(prior)
        reads += len(prior)
        # A normalized root can alias a child code key. Distinct named keys
        # cannot alias each other. Each code entry has at least 52 XDR bytes
        # before the WASM and any extra charges for module memory.
        code = dict(self.before.code)
        require(all(ttl >= code.get(k, 0) for k, ttl in self.after.code), f"shortened code TTL: {label}")
        extensions = {k: ttl - max(ledger, code[k]) for k, ttl in self.after.code
                      if k in code and ttl > max(ledger, code[k])}
        root = extensions.pop(None, 0)
        persistent += 52 * max(root, sum(extensions.values()))
        persistent_bumps += max(int(root > 0), len(extensions))
        reads += max(1, len(extensions))
        require(costs[4] >= writes and costs[6] >= write_bytes, f"unmetered storage writes: {label}")
        require(costs[2] + costs[3] >= reads, f"insufficient footprint reads: {label}")
        require(costs[8] >= persistent and costs[9] >= persistent_bumps, f"missing persistent rent: {label}")
        require(costs[10] >= temporary and costs[11] >= temporary_bumps, f"missing temporary rent: {label}")


@dataclass
class Control:
    method: str
    implementation: str
    observation: Observation
    costs: list[int]
    recording_nonce: Entry | None


def check_pair(pair, label, *, deployment=False, upgrade=None, approved=False, probe=None):
    limits = None if label[0] in ("import_ark_bn254", "fuzzing") else STOCK
    a, b = pair.soro, pair.sdk
    # The host reports budget flags for the top-level invocation. The
    # protected wrapper itself consumes CPU and memory on each host.
    costs = probe or pair.costs
    if probe:
        for child, outer in ((pair.costs.soro, probe.soro), (pair.costs.sdk, probe.sdk)):
            # Probe.protected only authorizes the account. Its footprint
            # includes the callback's accesses, which can overlap its own.
            require(child[0] < outer[0] and child[1] < outer[1]
                    and all(c <= p for c, p in zip(child[2:], outer[2:], strict=True)),
                    f"callback outside probe: {label}")
    # Graph normalization keys code by the Soro role on both sides. For
    # callbacks the measured account is distinct from the outer probe.
    root_code = pair.implementations[0] if label[0] == "deep_contract_auth" else None
    account = CALLBACKS[pair.scenario][0] if probe else None
    a.check(label, costs.soro, limits, deployment, root_code=root_code, account=account)
    b.check(label, costs.sdk, limits, deployment, root_code=root_code, account=account)
    if upgrade:
        # check_chain paired only the first Bytes32 argument in this position.
        def rest(side, digest):
            args = xdr(side.inputs.args)
            require(args[12:52] == opaque(13, bytes.fromhex(digest)), f"wrong upgrade hash argument: {label}")
            return args[:12] + args[52:]

        require(rest(a, upgrade[0]) == rest(b, upgrade[1]), f"different upgrade arguments: {label}")
        b = replace(b, inputs=replace(b.inputs, args=a.inputs.args))
    require(a.inputs == b.inputs and a.before == b.before, f"different inputs or initial state: {label}")
    if not approved:
        require(a == b, f"different outcomes or effects: {label}")


# Deployed account, protected probe and authorized delegate in each reviewed test.
ACCOUNT = "628003fbab90a7e70ce9b6b33cbb69845bae3b45b5a628984803b805cc9d2711"
PROBE_CODE = "28ef52d5db0041f3b77be8c5868fa80773d32bb446b460a5ed880bc312fa731b"
CALLBACKS = {
    "modular_account::test::test": (ACCOUNT, 3, 1),
    "modular_account::test::test_empty_delegates_is_rejected": (ACCOUNT, 3, None),
    "modular_account::test::test_unknown_delegate_is_rejected":
        ("13731514dea3a91781adeba2075794a8fa060c6dec9b07a6c4bf627fd32bdf1f", 4, 2),
}


def delegate_instances(account, probe):
    """The approving account stores the protected invocation in ApprovedContexts."""
    executable = "72c397416074ea0ee228474d687cddddd14e61d03d609516481897f47e325b40"
    context = (u32(17) + u32(1) + u32(3) + opaque(15, b"args") + vec(account)
               + opaque(15, b"contract") + addr(probe) + opaque(15, b"fn_name") + opaque(15, b"protected"))
    field = vec(opaque(15, b"ApprovedContexts")), vec(vec(opaque(15, b"Contract"), context))
    return mock_instance(1, executable, 4095), mock_instance(1, executable, 4095, field)


def check_callback(deployment, callback):
    label = callback.identity
    target, probe, delegate = CALLBACKS[callback.scenario]
    init, call = deployment.soro, callback.soro  # check_pair already compared both observations.
    require(init.inputs == Inputs(target, 0, 0, 30, STOCK, encoded(vec(vec(addr(1)))), [], "recording", [])
            and init.outcome == init.expected == encoded(VOID) and not init.auth and init.after == call.before,
            f"wrong account deployment: {label}")
    account = addr(int(target, 16))
    args = vec(account)
    invocation = u32(0) + addr(probe)[4:] + opaque(15, b"protected")[4:] + args[8:] + u32(0)
    # AddressWithDelegates credentials: nonce 1, expiration 100, void signatures,
    # and zero or one delegate without any nested delegates.
    delegates = u32(0) if delegate is None else u32(1) + addr(delegate)[4:] + VOID + u32(0)
    nonce, expiration = 1, 100
    entry = u32(3) + account[4:] + nonce.to_bytes(8, "big") + u32(expiration) + VOID + delegates + invocation
    require(call.inputs == replace(init.inputs, target=addr(probe)[8:].hex(), args=encoded(args),
                                   auth_mode="enforcing", auth_entries=[encoded(entry)]),
            f"wrong protected inputs or credentials: {label}")
    require(all(mock_instance(probe, PROBE_CODE, 4095) in state.storage
                and (PROBE_CODE, 4095) in state.code for state in (call.before, call.after)),
            f"wrong protected probe executable: {label}")
    auth = [(encoded(account[4:]), encoded(invocation))] if delegate == 1 else []
    result = VOID if delegate == 1 else u32(2) + u32(9) + u32(6)
    require(call.auth == auth and call.outcome == call.expected == encoded(result)
            and not call.events and call.upgrade is None, f"wrong protected authorization or result: {label}")
    # Only a verified credential consumes its nonce. The temporary entry
    # must be new, and live through the signature expiration ledger.
    prefix = u32(6) + account[4:] + u32(21)
    expected = [recording_nonce(int(target, 16), nonce, expiration)] if call.success else []
    require(not any(xdr(key).startswith(prefix) for key, _, _ in call.before.storage)
            and [e for e in call.after.storage if xdr(e[0]).startswith(prefix)] == expected,
            f"wrong protected nonce or expiry: {label}")
    if call.success:
        # The nonce belongs to the enclosing call. The delegate write happens
        # inside __check_auth and must fit both hosts' callback meters as well.
        empty, approved = delegate_instances(account, probe)
        stored = [approved if e == empty else e for e in call.before.storage]
        after = State(stored, call.before.code)
        require(empty in call.before.storage and call.after == State(stored + expected, after.code),
                f"wrong delegate contexts: {label}")
        child = replace(call, after=after)
        for costs in (callback.costs.soro, callback.costs.sdk):
            child.check_storage_costs(label, costs, instance_key(target), False)


# Construct the reviewed ScVals independently of the Soro tests and runner.
POOL = addr(int(TARGET, 16))
COMMITMENT = opaque(13, b"\x01" + bytes(30) + b"\x07")
ROOT = opaque(13, bytes.fromhex("3beb522bc2510019f1f1663565bd6f646254d1dacd916cceed7da310c8d4ee34"))
DEPOSIT_ARGS = vec(addr(6), COMMITMENT)
TRANSFER = vec(addr(3), opaque(15, b"transfer"),
               vec(addr(6), POOL, u32(10) + (10**9).to_bytes(16, "big")), VOID)
POOLS = vec(addr(3))


def amounts(*numbers):
    return vec(*(u32(9) + n.to_bytes(16, "big") for n in numbers))


PLANE_ROW = vec(opaque(15, b"stable"), amounts(10, 5000, 1718230749, 5000, 1718230749),
                amounts(5157363573, 61817519211, 11875744570237, 5866985200))
GET = vec(addr(2), opaque(15, b"get"), vec(POOLS), vec(PLANE_ROW))
ANSWER = vec(u32(11) + (345242385178).to_bytes(32, "big"))
TRACES = {
    DEPOSIT: [(vec(opaque(13, b"\0"), addr(3), addr(4), addr(5)), [], VOID),
              (DEPOSIT_ARGS, [TRANSFER], u32(3) + u32(0)),
              (DEPOSIT_ARGS, [TRANSFER], u32(3) + u32(1))],
    LIQUIDITY: [(vec(), [], VOID), (vec(addr(1)), [], VOID), (vec(addr(1), addr(2)), [], VOID),
                (vec(POOLS), [GET], ANSWER), (vec(), [], addr(2))],
}


# Reviewed vectors in RESOURCE_FIELDS order, by ordinal (Soro, SDK).
# Keep the measurements exact even where the two executions diverge:
# the second deposit commits writes only on Soro.
REVIEWED_COSTS = {
    DEPOSIT: [
        ([579906, 364712, 0, 2, 1, 0, 400, 0, 1638000, 1, 0, 0, 23152, 18341, 0, 1528],
         [22807167, 3173440, 0, 2, 1, 0, 400, 0, 1638000, 1, 0, 0, 38712, 18341, 0, 1528]),
        ([21185269, 857131, 0, 5, 2, 0, 512, 0, 163800, 1, 454463928, 1, 2221725, 4122, 2194209, 343],
         [44729008, 2641575, 0, 5, 2, 0, 512, 0, 163800, 1, 454463928, 1, 2238206, 4122, 2194209, 343]),
        ([21190639, 858091, 0, 5, 2, 0, 552, 0, 163800, 1, 454463928, 1, 2221763, 4122, 2194209, 343],
         [100000207, 5486742, 0, 4, 1, 0, 72, 0, 0, 0, 454463928, 1, 2268335, 0, 2194209, 0]),
    ],
    LIQUIDITY: [
        ([654798, 357284, 0, 2, 1, 0, 104, 0, 425880, 1, 0, 0, 11261, 6650, 0, 554],
         [941944, 2463528, 0, 2, 1, 0, 104, 0, 425880, 1, 0, 0, 11462, 6650, 0, 554]),
        ([336693, 178872, 0, 2, 1, 0, 176, 0, 1327299570900, 2, 0, 0, 12801895827, 12801891377, 0, 1066824281],
         [528526, 1232922, 0, 2, 1, 0, 176, 0, 1373760574785, 2, 0, 0, 13250015211, 13250010627, 0, 1104167552]),
        ([361782, 182206, 0, 4, 2, 0, 316, 0, 211507200, 1, 454463928, 1, 4245402, 2042542, 2194209, 170211],
         [526183, 1236005, 0, 4, 2, 0, 316, 0, 211507200, 1, 454463928, 1, 4245517, 2042542, 2194209, 170211]),
        ([96859404, 1082674, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 67802, 0, 0, 0],
         [99998890, 1238062, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 70000, 0, 0, 0]),
        ([330262, 178504, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 232, 0, 0, 0],
         [478239, 1231626, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 335, 0, 0, 0]),
    ],
}
DIAGNOSTIC_COSTS = {
    DEPOSIT: [283985, 181731, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 199, 0, 0, 0],
    LIQUIDITY: [153121697, 1239205, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 107186, 0, 0, 0],
}


def deployment_auth(args):
    signer = bytes(8) + b"\xff" * 32
    # CreateContractV2: address preimage, salt 150, normalized executable.
    create = u32(2) + u32(0) + signer + (150).to_bytes(32, "big") + bytes(36)
    return [(encoded(signer), encoded(create + args[8:] + u32(0)))]


def call_auth(signer, method, args):
    invocation = u32(0) + POOL[4:] + opaque(15, method)[4:] + args[8:] + u32(0)
    return [(encoded(addr(signer)[4:]), encoded(invocation))]


def score(points: int, level: int = 0) -> bytes:
    return (u32(17) + u32(1) + u32(2) + opaque(15, b"level") + sc_u32(level)
            + opaque(15, b"points") + sc_u32(points))


@dataclass(frozen=True)
class UpgradeStep:
    method: str
    args: tuple[bytes, ...] = ()
    result: bytes = VOID
    signer: int | None = None
    event: bytes | None = None

    def arguments(self, destination):
        if self.method == "upgrade":
            return vec(opaque(13, bytes.fromhex(destination)), *self.args)
        return vec(*self.args)

    def authorization(self, args):
        if self.method == "__constructor":
            return deployment_auth(args)
        return call_auth(self.signer, self.method.encode(), args) if self.signer else []


def upgrade_traces():
    """One expectation per call, independent of the journal and paired-calls.txt."""
    def event(topics, field, value):
        data = u32(17) + u32(1) + u32(1) + opaque(15, field) + value
        return vec(POOL, vec(*topics), data)

    def grant(user, role):
        who, name = addr(user), opaque(15, role)
        emitted = event((opaque(15, b"role_granted"), name, who), b"caller", addr(1))
        return UpgradeStep("grant_role", (who, name, addr(1)), signer=1, event=emitted)

    def transfer(method, amount):
        value = sc_i128(amount)
        mint = method == "mint"
        args = (addr(5), value, addr(2)) if mint else (addr(5), value)
        emitted = event((opaque(15, method.encode()), addr(5)), b"amount", value)
        return UpgradeStep(method, args, signer=2 if mint else 5, event=emitted)

    def supply(amount):
        return UpgradeStep("total_supply", result=sc_i128(amount))

    invalid_action = u32(2) + u32(1) + u32(6)
    init = UpgradeStep("__constructor", (addr(1),))
    upgrade = UpgradeStep("upgrade", signer=1)
    original = UpgradeStep("get_score", (addr(3),), score(100))
    token = [
        UpgradeStep("__constructor", (addr(1), sc_i128(1000)),
                    event=event((opaque(15, b"mint"), addr(1)), b"amount", sc_i128(1000))),
        grant(2, b"minter"), grant(3, b"manager"), grant(4, b"migrator"),
    ]
    install = UpgradeStep("upgrade", (addr(3),), signer=3)
    migrate = UpgradeStep("migrate", (addr(4),), signer=4)
    return {
        "upgradeable_contract/old_contract::test::test": [
            init, UpgradeStep("version", result=sc_u32(1)), upgrade,
            UpgradeStep("version", result=sc_u32(2)), UpgradeStep("new_v2_fn", result=sc_u32(1010101)),
            UpgradeStep("upgrade", result=invalid_action), UpgradeStep("handle_upgrade", signer=1), upgrade,
        ],
        "examples/upgradeable/lazy-v1::test::test_lazy_migration": [
            init, UpgradeStep("set_score", (addr(3), sc_u32(100))), UpgradeStep("set_score", (addr(4), sc_u32(200))),
            UpgradeStep("get_score", (addr(3),), sc_u32(100)), grant(2, b"manager"),
            UpgradeStep("upgrade", (addr(2),), signer=2), original, UpgradeStep("get_score", (addr(4),), score(200)),
            UpgradeStep("set_score", (addr(6), sc_u32(300), sc_u32(5))),
            UpgradeStep("get_score", (addr(6),), score(300, 5)), original,
        ],
        "examples/upgradeable/v2::test::test_mint_between_upgrade_and_migrate": [
            *token, install, transfer("mint", 300), supply(300), migrate, supply(1300),
        ],
        "examples/upgradeable/v2::test::test_upgrade_and_migrate": [
            *token, transfer("mint", 500), transfer("burn", 100), supply(1400), install, supply(0),
            UpgradeStep("burn", (addr(5), sc_i128(1)), u32(2) + u32(0) + u32(104)),
            UpgradeStep("balance", (addr(1),), sc_i128(1000)), UpgradeStep("balance", (addr(5),), sc_i128(400)),
            migrate, supply(1400), transfer("mint", 200), transfer("burn", 50), supply(1550),
            UpgradeStep("migrate", (addr(4),), invalid_action),
        ],
    }


UPGRADES = upgrade_traces()


def check_upgrade(calls, destination):
    first = next(c for c in calls if c.method == "upgrade")
    steps = UPGRADES[first.scenario]
    for call in calls:
        obs = call.soro
        label = call.identity
        step = steps[call.ordinal]
        args = step.arguments(destination)
        require(obs.inputs == Inputs(TARGET, 0, 0, 30, STOCK, encoded(args), [], "recording", [])
                and obs.auth == step.authorization(args), f"wrong upgrade arguments or authorization {label}")
        require(obs.upgrade == (destination if call is first else None), f"wrong upgrade destination {label}")
        if call.ordinal >= first.ordinal:
            require(all(destination in dict(s.code) for s in (obs.before, obs.after)), f"missing upgrade code {label}")
        require(obs.expected == obs.outcome == encoded(step.result), f"wrong migration result {label}")
        require(obs.events == ([encoded(step.event)] if step.event else []), f"wrong upgrade events {label}")
    fixed = first.control
    require(fixed.implementation == first.implementations[1] and fixed.method == "upgrade"
            and fixed.observation == first.soro and fixed.recording_nonce is None,
            f"wrong fixed upgrade target or effects: {first.identity}")
    fixed.observation.check(first.identity, fixed.costs, STOCK)


def instance(ttl, *fields, target=TARGET, code="00" * 32):
    storage = u32(1) + u32(len(fields)) + b"".join(k + v for k, v in fields) if fields else u32(0)
    return instance_key(target), encoded(u32(19) + u32(0) + bytes.fromhex(code) + storage), ttl


def mock_instance(n, code, ttl, *fields):
    return instance(ttl, *fields, target=f"{n:064x}", code=code)


def recording_nonce(signer, nonce, ttl):
    key = u32(6) + addr(signer)[4:] + u32(21) + nonce.to_bytes(8, "big") + u32(0)
    return encoded(key), encoded(VOID), ttl


FIRST_NONCE = 0x0146B070ABDBCAC0
SECOND_DEPOSIT_NONCE = recording_nonce(6, 0x72B7699A287EC25D, 6_311_999)


def deposit_effects():
    def pool(root, *leaves):
        fields = dict(admin=addr(4), depth=u32(3) + u32(20), g16v=addr(5),
                      leaves=vec(*leaves), root=root, token=addr(3), vk=opaque(13, b"\0"))
        return instance(4095, *((opaque(15, k.encode()), v) for k, v in fields.items()))

    empty = pool(opaque(13, bytes.fromhex("276b3bddf0aaccd173fcb1b7d167d34d10680f45f6ed6363ab7ce2096874e0b3")))
    one = pool(opaque(13, bytes.fromhex("5665485c8f86e3e181fe779ad2ca61addee741b683d959ac009ad43678aa1602")),
               COMMITMENT)
    two = pool(ROOT, COMMITMENT, COMMITMENT)
    code = [(None, 4095)]
    # The transfer mock is installed between deployment and deposit one.
    token = "36cb30a16206e339600b3e02e18c499ee8ebafd6221bb78473568e1fe0c2db8b"
    transfer = mock_instance(3, token, 4095)
    installed = code + [(token, 4095)]
    first = recording_nonce(6, FIRST_NONCE, 6_311_999)
    deposited = State([transfer, first, one], installed)
    auth = call_auth(6, b"deposit", DEPOSIT_ARGS)
    return [
        (State([], code), State([empty], code), deployment_auth(TRACES[DEPOSIT][0][0])),
        (State([transfer, empty], installed), deposited, auth),
        (deposited, State([transfer, first, SECOND_DEPOSIT_NONCE, two], installed), auth),
    ]


def liquidity_effects():
    code = [(None, 4096)]
    deployed = State([instance(4096)], code)
    renewed = [(None, 3_110_401)]
    admin = (vec(opaque(15, b"Admin")), addr(1))
    plane = (vec(opaque(15, b"Plane")), addr(2))
    initialized = State([instance(3_110_401, admin)], renewed)
    nonce = recording_nonce(1, FIRST_NONCE, 6_312_000)
    calculator = instance(3_110_401, admin, plane)
    configured = State([nonce, calculator], renewed)
    # The plane mock remains installed through the recovery read.
    mock = "74beb3d1766e5455fda0dc427f938b1490e614db4e1af37a884e05f94d87a7d6"
    ready = State([nonce, mock_instance(2, mock, 4096), calculator], renewed + [(mock, 4096)])
    return [
        (State([], code), deployed, deployment_auth(vec())),
        (deployed, initialized, []),
        (initialized, configured, call_auth(1, b"set_pools_plane", vec(addr(1), addr(2)))),
        (ready, ready, []),
        (ready, ready, []),
    ]


def check_deposit(call):
    a, b, d = call.soro, call.sdk, call.control
    # The exhausted SDK leaves exactly the same temporary recording nonce
    # as the successful transfer. It is reported separately from contract data.
    require(b.exceeded[0] and d.recording_nonce == SECOND_DEPOSIT_NONCE,
            "wrong deposit CPU exhaustion or recording nonce")
    read = d.observation
    read.check(call.identity, d.costs, STOCK)
    require(d.method == "get_merkle_root" and d.implementation == call.implementations[0]
            and read.inputs == replace(a.inputs, args=encoded(vec()), mocks=[])
            and read.success and read.expected == read.outcome == encoded(ROOT) and read.before == read.after == a.after
            and not read.auth and not read.events and read.upgrade is None, "wrong root read")


def check_liquidity(call):
    a, b, d = call.soro, call.sdk, call.control
    require(not b.exceeded[0], "wrong calculator budget")
    raised = [400_000_000, STOCK[1]]
    d.observation.check(call.identity, d.costs, raised)
    require(d.method == call.method and d.implementation == call.implementations[1]
            and d.recording_nonce is None and d.costs[0] > STOCK[0]
            and d.observation == replace(a, inputs=replace(a.inputs, limits=raised)),
            "wrong raised-limit reference")


def check_decision(key, trace):
    effects = deposit_effects() if key == DEPOSIT else liquidity_effects()
    require([c.ordinal for c in trace] == list(range(len(effects))), f"incomplete approved trace: {key}")
    ledger, time = (0, 0) if key == DEPOSIT else (1, 1918465537)
    for i, call in enumerate(trace):
        args, mocks, result = TRACES[key][i]
        reference = EXHAUSTED if i == key[2] else result
        inputs = Inputs(TARGET, ledger, time, 30, STOCK, encoded(args), list(map(encoded, mocks)), "recording", [])
        require(call.soro.inputs == call.sdk.inputs == inputs, f"wrong approved inputs: {call.identity}")
        require((call.soro.outcome, call.sdk.outcome) == (encoded(result), encoded(reference)),
                f"wrong approved results: {call.identity}")
        before, after, auth = effects[i]
        sdk_after = before if i == key[2] else after
        for side, final in ((call.soro, after), (call.sdk, sdk_after)):
            # Aquarius deploys implicitly; all other outcomes have direct assertions.
            expected = "success" if key == LIQUIDITY and i == 0 else side.outcome
            require(side.expected == expected, f"wrong decision expectations: {call.identity}")
            require(side.auth == auth and not side.events and side.upgrade is None,
                    f"wrong approved effects: {call.identity}")
            require(side.before == before and side.after == final, f"wrong approved state: {call.identity}")
        require((call.costs.soro, call.costs.sdk) == REVIEWED_COSTS[key][i],
                f"wrong approved costs: {call.identity}")
    call = trace[key[2]]
    require(call.control.costs == DIAGNOSTIC_COSTS[key], f"wrong diagnostic costs: {key}")
    if key == DEPOSIT:
        check_deposit(call)
    else:
        check_liquidity(call)
