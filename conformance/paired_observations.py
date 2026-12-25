"""Offline checks of the paired hosts' XDR inputs, results and ledger snapshots."""
from base64 import b64decode, b64encode
from dataclasses import dataclass, replace


def require(condition, message):
    if not condition:
        raise ValueError(message)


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


def vec(*items):
    return u32(16) + u32(1) + u32(len(items)) + b"".join(items)


def opaque(tag, data):
    return u32(tag) + u32(len(data)) + data + bytes(-len(data) % 4)


def addr(n):
    return u32(18) + u32(1) + n.to_bytes(32, "big")


def instance_key(target):
    return encoded(u32(6) + u32(1) + bytes.fromhex(target) + u32(20) + u32(1))


STOCK = [100_000_000, 40 * 1024**2]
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


Entry = tuple[str, str, int | None]


@dataclass
class State:
    storage: list[Entry]
    code: list[tuple[str | None, int | None]]

    def check(self, label, instance):
        keys = set()
        for key, value, ttl in self.storage:
            require(key not in keys and ttl is not None, f"invalid storage: {label}")
            keys.add(key)
            xdr(key)
            data = xdr(value)
            if key == instance:
                require(data.startswith(u32(19)), f"wrong instance: {label}")
        require(instance is None or instance in keys, f"missing instance: {label}")
        require(self.code and len({h for h, _ in self.code}) == len(self.code), f"invalid code: {label}")
        for code, ttl in self.code:
            if code is not None:
                digest(code)
            require(ttl is not None, f"missing code TTL: {label}")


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

    def check(self, label, costs, limits, deployment=False):
        i = self.inputs
        digest(i.target)
        require(i.protocol == 30 and i.limits == limits, f"wrong host limits or protocol: {label}")
        require(len(costs) == 16 and costs[0] and costs[1] and costs[12], f"missing costs: {label}")
        args = xdr(i.args)
        require(len(args) >= 12 and args.startswith(vec()[:8]), f"missing argument vector: {label}")
        for mock in i.mocks:
            xdr(mock)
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
        for event in self.events:
            xdr(event)
        if self.upgrade is not None:
            digest(self.upgrade)
        instance = instance_key(i.target)
        self.before.check(label, None if deployment else instance)
        self.after.check(label, instance if self.success else None)
        if not self.success:
            require(self.before == self.after and not self.events and self.upgrade is None,
                    f"failed rollback: {label}")


@dataclass
class Decision:
    method: str
    implementation: str
    observation: Observation
    costs: list[int]
    recording_nonce: Entry | None


def check_pair(pair, label, *, deployment=False, upgrade=None, approved=False):
    limits = None if label[0] in ("import_ark_bn254", "fuzzing") else STOCK
    a, b = pair.soro, pair.sdk
    a.check(label, pair.costs.soro, limits, deployment)
    b.check(label, pair.costs.sdk, limits, deployment)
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


def deposit_instance():
    fields = dict(admin=addr(4), depth=u32(3) + u32(20), g16v=addr(5),
                  leaves=vec(COMMITMENT, COMMITMENT), root=ROOT, token=addr(3), vk=opaque(13, b"\0"))
    value = u32(19) + bytes(36) + u32(1) + u32(len(fields))
    value += b"".join(opaque(15, k.encode()) + v for k, v in fields.items())
    return instance_key(TARGET), encoded(value), 4095


def check_deposit(call, first):
    a, b, d = call.soro, call.sdk, call.decision
    auth = [(encoded(addr(6)[4:]), encoded(u32(0) + POOL[4:] + opaque(15, b"deposit")[4:]
                                          + DEPOSIT_ARGS[8:] + u32(0)))]
    require(a.before == first.soro.after and a.auth == b.auth == first.soro.auth == auth
            and a.before.code == a.after.code and not a.events and a.upgrade is None
            and b.exceeded[0], "wrong deposit effects or CPU exhaustion")
    # The exhausted SDK leaves exactly the same temporary recording nonce
    # as the successful transfer. It is reported separately from contract data.
    nonce = d.recording_nonce
    require(nonce is not None and nonce[1:] == (encoded(VOID), 6_311_999), "missing recording nonce")
    key = xdr(nonce[0])
    require(key[:-12] == u32(6) + addr(6)[4:] + u32(21) and key[-4:] == u32(0)
            and nonce not in a.before.storage, "wrong recording nonce")
    instance = deposit_instance()
    unchanged = {e for e in a.before.storage if e[0] != instance[0]}
    require(len(unchanged) == 2 and len(a.before.storage) == 3
            and set(a.after.storage) == unchanged | {nonce, instance}, "wrong second deposit storage")
    read = d.observation
    read.check(call.identity, d.costs, STOCK)
    require(d.method == "get_merkle_root" and d.implementation == call.implementations[0]
            and read.inputs == replace(a.inputs, args=encoded(vec()), mocks=[])
            and read.success and read.expected == read.outcome == encoded(ROOT) and read.before == read.after == a.after
            and not read.auth and not read.events and read.upgrade is None, "wrong root read")


def check_liquidity(call, read):
    a, b, d = call.soro, call.sdk, call.decision
    require(a.before == a.after == read.soro.before and not a.auth and not b.auth and not a.events
            and a.upgrade is None and not b.exceeded[0], "wrong calculator effects or budget")
    raised = [400_000_000, STOCK[1]]
    d.observation.check(call.identity, d.costs, raised)
    require(d.method == call.method and d.implementation == call.implementations[1]
            and d.recording_nonce is None and d.costs[0] > STOCK[0]
            and d.observation == replace(a, inputs=replace(a.inputs, limits=raised)),
            "wrong raised-limit reference")


def check_decision(key, trace):
    calls = {c.ordinal: c for c in trace}
    ledger, time = (0, 0) if key == DEPOSIT else (1, 1918465537)
    for i, call in calls.items():
        args, mocks, result = TRACES[key][i]
        reference = EXHAUSTED if i == key[2] else result
        require(call.soro.inputs == Inputs(TARGET, ledger, time, 30, STOCK, encoded(args),
                                           list(map(encoded, mocks))), f"wrong approved inputs: {call.identity}")
        require((call.soro.outcome, call.sdk.outcome) == (encoded(result), encoded(reference)),
                f"wrong approved results: {call.identity}")
    call = calls[key[2]]
    require(call.soro.expected == call.soro.outcome and call.sdk.expected == call.sdk.outcome,
            f"wrong decision expectations: {key}")
    if key == DEPOSIT:
        check_deposit(call, calls[1])
    else:
        check_liquidity(call, calls[4])
