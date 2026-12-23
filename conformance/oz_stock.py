"""Reconstruct registry stock cases and check the sealed journal offline."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys

import oz_upgrade as oz

SORO = "9a36598470c45fb03a8a2c8be2ca53a7ba4c8aa6af32b6cb43afd7784202f040"
PINS = {**oz.WASM, "soro": SORO}
DEPTHS = [(1, 0, 2), (24, 0, 1), (25, 0, 1), (26, 0, 1),
          (27, 0, 1), (28, 0, 1), (28, 0, 1 << 28), (28, 128, 1)]
INPUTS = [
    "f3b224f8162bf33a142aacd8e49199796fefd2181672dd783f0dfd12d793b223",
    "a02ff2d8fc80c5fdbc509599ce4af0e35ae5ee9c634608845ee4542a28f32521",
    "99d5842235b947b3728972d29aaa10419448a85e749bb293e10e20e3b81252c3",
    "bc3d6da9d44b1b7fc88ae4ebd4cebe6cdc5744c58ef78f2febe9b2e088f3774f",
]
KEYS = [
    "5d3e94d621c9283c9b96949d25ca1abb2b9cc5d2b24d929effc4f6b7ad48006b",
    "4df1937f429c44ef5cd1c4ad41c129b3ca06dd2f10e15c45cdd97672296082b2",
    "46eeae35d77e02338f3915c1cd272826ab3567aee8492cdb82dffec5da7bbc1f",
    "9e894ffded37718a1e201d812cf93ff5209d304d4dcd130dc6722ab56ae20c67",
]
PI_ARGS = {
    0: ("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "25f9a0ba15b788451a98c0cb9ed832785f09742aad22b27eaa436be599e8de68"),
    128: ("ad7facb2586fc6e966c004d7d1d16b024f5805ff7cb47c7a85dabd8b48892ca7",
          "af7a0211c96660bf25b7656ae88cc67bff31b0667fda1e9eee6d7fd226fe373e"),
}
PROOF = "7c9d4c23229cd1536a716369da380527ddb0c4fabe42ef96425b8e3bbcdf88bb"
APPROVED = (23, 28, 33, 38)
METHODS = ["__constructor", "register_verification_key", "get_verification_key",
           "verify_proof", "get_verification_key"]


def digest(data):
    return sha256(data).hexdigest()


def u(*values):
    return struct.pack(f">{len(values)}I", *values)


def opaque(b):
    return u(len(b)) + b + bytes(-len(b) % 4)


def blob(data):
    return u(13) + opaque(data)


def symbol(name):
    return u(15) + opaque(name.encode())


def vec(*args):
    return u(16, 1, len(args)) + b"".join(args)


def fields(**values):
    return u(17, 1, len(values)) + b"".join(symbol(k) + values[k] for k in sorted(values))


SOURCE = u(0, 0) + b"\xff" * 32
PREIMAGE = u(0) + SOURCE + bytes(31) + bytes([150])
TARGET = sha256(u(8) + bytes(32) + PREIMAGE).digest()
ADDRESS = u(1) + TARGET
ADMIN, MANAGER = [u(18, 1) + bytes([n]) * 32 for n in (1, 2)]
ROLE = symbol("manager")
ZERO = u(3, 0)
VOID = u(1)
FALSE = u(0, 0)
BUDGET = u(2, 7, 5)
LEDGER = dict(protocol=30, sequence=0, timestamp=0, network=[0] * 32,
              reserve=0, max_ttl=6_312_000, min_persistent=4096, min_temporary=16)


@lru_cache
def manifest():
    def fixture(file):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", "target/nethermind",
                                        "show", f"{oz.TAG}:circuits/simple_circuit/fixtures/{file}"])
    key = fixture("vk")
    proof = bytearray(fixture("non_zk.proof"))
    proof[1536:9984] = bytes(8448)
    proof[13440:14336] = bytes(896)
    oz.check((len(key), len(proof)) == (1760, 14592), "fixture lengths")
    plan = []
    for index, (log, count, offset) in enumerate(DEPTHS):
        label = f"depth-{log}-{count}-{offset}"
        vk = struct.pack(">4Q", 1 << log, log, count + 16, offset) + key[32:]
        pi = bytes(count * 32)
        oz.check(digest(proof) == PROOF and
                 (digest(pi), digest(vec(ZERO, blob(pi), blob(proof)))) == PI_ARGS[count],
                 "changed stock proof, public inputs or argument vector")
        if index >= 4:
            oz.check(digest(vk) == KEYS[index-4] and digest(vk + pi + proof) == INPUTS[index-4],
                     "changed stock fixture")
        for step, args in enumerate([(ADMIN, MANAGER), (ZERO, blob(vk), MANAGER), (ZERO,),
                                     (ZERO, blob(pi), blob(proof)), (ZERO,)]):
            plan.append((label + ("-after" if step == 4 else ""), step, vk, args))
    return plan


def effects(step, args, pin):
    auth, events = [], []
    if step == 0:
        auth = [[SOURCE.hex(), (u(2) + PREIMAGE + u(0) + pin + vec(*args)[8:] + u(0)).hex()]]
        topics = vec(symbol("role_granted"), ROLE, MANAGER)
        events = [vec(u(18) + ADDRESS, topics, fields(caller=ADMIN)).hex()]
    if step == 1:
        call = u(0) + ADDRESS + opaque(METHODS[1].encode()) + vec(*args)[8:] + u(0)
        auth = [[MANAGER[4:].hex(), call.hex()]]
        topics = vec(symbol("verification_key_registered"), ZERO)
        events = [vec(u(18) + ADDRESS, topics, fields(verification_key=args[1])).hex()]
    return auth, events


def diagnostics(method, data, outcome):
    entry = u(0, 0, 2, 0, 3) + symbol("fn_call") + blob(TARGET) + symbol(method) + data
    result = [dict(event=entry.hex(), failed=False)]
    origin = u(0, 1) + TARGET + u(2, 0, 2)
    if outcome == BUDGET:
        # A failed host invocation and its propagated error both carry the
        # budget code. The outer diagnostic also repeats the full arguments.
        op = b"bn254_g1_msm" if digest(data) == PI_ARGS[128][1] else b"bn254_multi_pairing_check"
        message = b"escalating error to VM trap from failed host function call: " + op
        error = symbol("error") + BUDGET
        trap = origin + error + u(14) + opaque(message)
        outer = u(0, 0, 2, 0, 2) + error + vec(
            u(14) + opaque(b"contract call failed"), symbol(method), data)
        result.extend([dict(event=trap.hex(), failed=True), dict(event=outer.hex(), failed=False)])
    else:
        returned = origin + symbol("fn_return") + symbol(method) + outcome
        result.append(dict(event=returned.hex(), failed=False))
    return result


def check_state(rows, step, vk, pin, read):
    # Match whole ledger entries, not a search for the key bytes within them.
    state = {}
    for row in rows:
        key = bytes.fromhex(row["key"])
        oz.check(key not in state, "duplicate key")
        state[key] = (read(row["entry"]) if row["entry"] else None,
                      row["live_until"], row["nonce"])
    code, ttl, nonce = state.pop(u(7) + pin)
    oz.check(ttl == 4095 and nonce is False and code[:8] == u(0, 7)
             and code.count(pin) == 1, "physical code")
    wasm = code.split(pin)[1]
    size = int.from_bytes(wasm[:4], "big")
    oz.check(wasm == opaque(wasm[4:4+size]) + u(0)
             and sha256(wasm[4:4+size]).digest() == pin, "physical module bytes")

    def data(key, value, end=4095, owner=ADDRESS, temporary=False):
        payload = owner + key + u(int(not temporary))
        encoded = u(0, 6, 0) + payload + value + u(0)
        oz.check(state.pop(u(6) + payload) == (encoded, end, temporary), "ledger data/TTL")

    if step >= 0:
        registered = step >= 1
        items = vec(symbol("Admin")) + ADMIN
        if registered:
            items += vec(symbol("VerificationKey"), ZERO) + blob(vk)
        data(u(20), u(19, 0) + pin + u(1, 1 + int(registered)) + items)
        data(vec(symbol("ExistingRoles")), vec(ROLE))
        data(vec(symbol("RoleAccountsCount"), ROLE), u(3, 1))
        data(vec(symbol("RoleAccounts"), fields(index=ZERO, role=ROLE)), MANAGER)
        data(vec(symbol("HasRole"), MANAGER, ROLE), ZERO, 1_555_200 if registered else 4095)
        if registered:
            # Recording auth first probes the manager's contract instance.
            # Pin both the cached miss and the seeded host's first nonce.
            oz.check(state.pop(u(6) + MANAGER[4:] + u(20, 1)) == (None, None, False),
                     "manager instance must be absent")
            data(u(21, 0x0146B070, 0xABDBCAC0), VOID, 6_311_999, MANAGER[4:], True)
    oz.check(not state, "unexpected ledger entries")


def check(rows, folder):
    @lru_cache
    def read(name):
        oz.check(len(name) == 64 and bytes.fromhex(name).hex() == name, "invalid blob id")
        path = folder / name
        oz.require_regular(path)
        data = path.read_bytes()
        oz.check(digest(data) == name, "changed blob")
        return data

    gaps = []
    prior = {}
    approved = []
    for n, (row, (label, step, vk, args)) in enumerate(zip(rows, manifest(), strict=True)):
        where = f"{label}/{METHODS[step]} #{n}"
        want = [VOID, VOID, blob(vk), FALSE, blob(vk)][step]
        dual = n in APPROVED
        if dual:
            oz.check(step == 3 and args[0] == ZERO and digest(vk + args[1][8:] + args[2][8:])
                     == INPUTS[APPROVED.index(n)], f"{where}: wrong exception input")
            approved.append(n)
        outcomes = [BUDGET, BUDGET, FALSE] if dual else [want] * 3
        oz.check(row["ordinal"] == n and row["suite"] == "registry_stock_depths"
                 and row["label"] == label and row["revision"] == oz.OZ
                 and row["reference"] == oz.CANONICAL and row["protocol"] == 28
                 and row["host"] == "30.0.1" and row["limits"] == [100_000_000, 40 << 20]
                 and row["expected"] == want.hex()
                 and row["expected_by_role"] == [v.hex() for v in outcomes]
                 and row["disposition"] == ("APPROVED_DIFFERENCE" if dual else "EXACT")
                 and row["findings"]["canonical"] == [], f"{where}: identity or disposition")
        for r, (role, pin), outcome in zip(row["roles"], PINS.items(), outcomes, strict=True):
            method = METHODS[step]
            oz.check(r["role"] == role and r["registry"] == r["implementation"] == pin
                     and r["ledger"] == LEDGER and r["target"] == TARGET.hex()
                     and r["method"] == method and r["deployment"] is (step == 0)
                     and r["upgrade"] is None and r["args"] == vec(*args).hex(),
                     f"{where}: wrong role or call")
            data = args[0] if len(args) == 1 else vec(*args)
            oz.check(r["diagnostics"] == diagnostics(method, data, outcome),
                     f"{where}: wrong delivered arguments or diagnostics")
            oz.check((r["auth"], r["events"]) == effects(step, args, bytes.fromhex(pin)),
                     f"{where}: changed auth or events")
            if step:
                oz.check(prior[role] == r["before"], f"{where}: state discontinuity")
            else:
                check_state(r["before"], -1, vk, bytes.fromhex(pin), read)
            check_state(r["after"], step, vk, bytes.fromhex(pin), read)
            prior[role] = r["after"]
            if step >= 2:
                oz.check(r["before"] == r["after"] and r["costs"][2:12] == [0, 2] + [0]*8
                         and r["costs"][13:] == [0]*3, f"{where}: read effect")
            if step == 3:
                pi, proof = [a[8:] for a in args[1:]]
                oz.check(r["verify"] == dict(circuit=0, pi_len=len(pi), pi=digest(pi),
                         proof_len=len(proof), proof=digest(proof), input=digest(data)),
                         f"{where}: proof identity")
            else:
                oz.check(r["verify"] is None, f"{where}: spurious proof")
            oz.check(len(r["frames"]) == int(step == 0), f"{where}: frame count")
            for f in r["frames"]:
                oz.check(f["method"] == method and f["input"] == data.hex() and f["depth"] == 1
                         and f["target"] == TARGET.hex() and f["failed"] is False
                         and f["caller"] is None and f["verify"] is None, f"{where}: wrong constructor")
            for item in [r, *r["frames"]]:
                costs = item["costs"]
                oz.check(len(costs) == 16 and all(type(c) is int for c in costs)
                         and costs[0] > 0 and costs[1] >= 0, f"{where}: incomplete costs")
            budget = outcome == BUDGET
            oz.check(r["exceeded"] == [budget, False, False, False]
                     and budget == (r["costs"][0] > 100_000_000)
                     and 0 < r["costs"][1] <= 40 << 20, f"{where}: budget flags")
            if r["outcome"] != outcome.hex() or r["success"] is not (not budget):
                gaps.append(f"{where} {role} {r['result']} success={r['success']}")
        _, ref, candidate = row["roles"]
        for a, b in zip([ref, *ref["frames"]], [candidate, *candidate["frames"]], strict=True):
            for k, (x, y) in enumerate(zip(a["costs"], b["costs"], strict=True)):
                if y > x:
                    gaps.append(f"{where} cost[{k}] +{y-x}")
        if step == 3:
            print(where, digest(vk + args[1][8:] + args[2][8:]),
                  [(r["role"], r["result"], r["success"], r["costs"]) for r in row["roles"]])
    oz.check(tuple(approved) == APPROVED, "missing approved observations")
    return gaps


if __name__ == "__main__":
    path, expected = Path(sys.argv[1]), sys.argv[2]
    oz.require_regular(path)
    raw = path.read_bytes()
    oz.check(digest(raw) == expected, "journal seal")
    differences = check([json.loads(line) for line in raw.splitlines()], path.parent)
    oz.check(not differences, "MISMATCH:\n" + "\n".join(differences))
    print("40 stock roots and 8 constructor frames: 44 EXACT, 4 APPROVED_DIFFERENCE")
