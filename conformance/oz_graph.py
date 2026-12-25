"""Independent XDR expectations for the fixed-OZ token/auditor graph."""
from base64 import b32encode
from binascii import crc_hqx
from hashlib import sha256
import json
from pathlib import Path
import sys

import oz_upgrade as oz
from oz_stock import (ADMIN, FALSE, LEDGER, MANAGER, PINS, PREIMAGE, SOURCE,
                      TARGET, VOID, ZERO, blob, digest, fields, opaque, symbol, u, vec)

TOKEN, AUDITOR = bytes(32), bytes([10]) * 32
USER, OTHER = (u(18, 0, 0) + bytes([n])*32 for n in (0, 1))
ISSUER = bytes([9])*32
SAC = sha256(u(8) + bytes(32) + u(1, 1) + b"USD\0" + u(0) + ISSUER).digest()
ACCOUNT = b"\x30" + ISSUER
NAME = u(14) + opaque(b"USD:" + b32encode(ACCOUNT + crc_hqx(ACCOUNT, 0).to_bytes(2, "little")))
FINAL = bytes.fromhex("01a4ddcd3239af5ea5e64cac4bb68d19a501e7f8a83a0be0808677c1305f09f9"
                      "28bec4b25b81d3f23801b4048d4fe3fd9a6344ff10fd518771b03ec72ebc4900")
KEYS = {0: "register", 1: "withdraw", 2: "transfer", 3: "spender_transfer",
        4: "set_spender", 100: "clawback"}
OZ_TRANSFER = [141808, 0, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
SORO_TRANSFER = [141808, 29934, 1, 2, 2, 116, 340, 240, 0, 0, 0, 0, 11303, 0, 0, 0]
CHILD = dict(index=2, counter=1, disposition="APPROVED_DIFFERENCE")


def clawback(row):
    """Bind the decision to the complete physical observations, not just a delta."""
    oz.check(row["suite"] == "oz_token_auditor_integration" and row["ordinal"] == 37
             and row["label"] == "claw-valid" and row.get("approved_child") == CHILD,
             "wrong memory decision scope")
    for role, peak, expected in zip(row["roles"], (5444903, 5450373, 3410434),
                                    (OZ_TRANSFER, OZ_TRANSFER, SORO_TRANSFER), strict=True):
        transfer = role["frames"][2]
        oz.check(role["costs"][1] == peak and transfer["costs"] == expected
                 and transfer["target"] == SAC.hex() and transfer["method"] == "transfer"
                 and transfer["depth"] == 1 and transfer["failed"] is False
                 and digest(bytes.fromhex(transfer["input"])) ==
                 "fe14b3c6c3bc5e69da98752efdb77cdd3e9ae82dc44c2d50360e143e3881442f",
                 "changed transfer or root peak")
    packed = json.dumps(row["roles"], separators=(",", ":"), sort_keys=True).encode()
    oz.check(digest(packed) == "366546d1bff9981ec5e9125a3864a8f68061bc23910c01d18feba2fd185008f5",
             "changed clawback fixture, state, effects or costs")


def address(target):
    return u(18, 1) + target


def amount(value):
    return u(10, 0, 0, 0, value)


def event(target, topic, *args, **data):
    return vec(address(target), vec(symbol(topic), *args), fields(**data))


def auth(target, method, args, *children):
    return (u(0, 1) + target + opaque(method.encode()) + vec(*args)[8:]
            + u(len(children)) + b"".join(children))


def fixtures():
    base = Path(__file__).with_name("oz-fixtures") / "proofs"
    cases = sorted([f"{case}_{profile}" for case in KEYS.values()
                    for profile in ("fixture", "token")] + ["register_operator"])
    inputs = {case: ((base/case/"public_inputs").read_bytes(), (base/case/"proof").read_bytes())
              for case in cases}
    packed = b"".join(case.encode() + b"\0" + pi + proof for case, (pi, proof) in inputs.items())
    oz.check(digest(packed) == "dcf9b79f403bf9acc0114f42bc1b14402ce1e187bf53e3beec90194160cef09f",
             "changed proof inputs: review derivation before running")
    return inputs


def manifest(expanded=True):
    inputs = fixtures()
    plan = []
    token = address(TOKEN)
    expiry = u(3, 1_000_000)
    reg, wd, op, transfer, delegate, spend = [inputs[k][0] for k in [
        "register_token", "withdraw_token", "register_operator", "transfer_token",
        "set_spender_token", "spender_transfer_token"]]
    point = blob(wd[160:224])

    def add(label, method, args, want=VOID, signer=None, events=(), children=(), target=TOKEN):
        plan.append((label, target, method, args, want, signer, events, children))

    def grant(target, role):
        return event(target, "role_granted", symbol(role), MANAGER, caller=ADMIN)

    def account(pi, s=bytes(64), r=bytes(64)):
        return fields(spending_public_key=blob(pi[:64]), viewing_public_key=blob(pi[64:128]),
                      auditor_id=ZERO, spendable_commitment=blob(s), receiving_commitment=blob(r))

    ctor = (ADMIN, MANAGER)
    add("integration-verifier", "__constructor", ctor, signer=SOURCE,
        events=[grant(TARGET, "manager")], children=[(TARGET, "__constructor", vec(*ctor))],
        target=TARGET)
    for index in (KEYS if expanded else (0, 1)):
        name = KEYS[index]
        vk = blob((oz.OUT / oz.CANONICAL / f"packages/confidential/circuits/vks/{name}.vk.bin").read_bytes())
        cid = u(3, index)
        add(f"verifier-register-vk-{index}", "register_verification_key", (cid, vk, MANAGER),
            signer=MANAGER[4:], events=[event(TARGET, "verification_key_registered", cid,
                                             verification_key=vk)], target=TARGET)
    add("auditor-install", "__constructor", ctor, target=AUDITOR, events=[grant(AUDITOR, "manager")])
    add("auditor-register", "register_key", (ZERO, point, MANAGER), signer=MANAGER[4:],
        events=[event(AUDITOR, "auditor_registered", ZERO, point=point)], target=AUDITOR)
    config = dict(policy=VOID, sac_passthrough=FALSE)
    add("token-install", "__constructor",
        (ADMIN, address(SAC), address(TARGET), address(AUDITOR), fields(**config)), events=[
            event(TOKEN, "underlying_asset_set", underlying_asset=address(SAC)),
            event(TOKEN, "verifier_set", verifier=address(TARGET)),
            event(TOKEN, "auditor_set", auditor=address(AUDITOR)),
            event(TOKEN, "address_as_field_set", address_as_field=blob(reg[128:160])),
            # SDK 28 contract events use sparse maps: a None policy is
            # omitted from the event, but present as Void in the argument.
            event(TOKEN, "compliance_config_changed", sac_passthrough=FALSE)])
    add("auditor-get-key", "get_key", (ZERO,), point, target=AUDITOR)
    auditor = (AUDITOR, "get_key", ZERO)

    def verify(cid, pi, proof):
        return TARGET, "verify_proof", vec(u(3, cid), blob(pi), blob(proof))

    def tamper(proof):
        return bytes([proof[0] ^ 1]) + proof[1:]

    def register(label, case, owner, fail=0):
        pi, proof = inputs[case]
        aid = u(3, 99) if fail == 3301 else ZERO
        if "tampered" in label:
            proof = tamper(proof)
        data = blob(fields(payload=fields(y=blob(pi[:64]), pvk=blob(pi[64:128])), proof=blob(proof)))
        actual = pi[:160] + (op if owner == OTHER else reg)[160:]
        frames = [(AUDITOR, "get_key", aid)]
        if fail != 3301:
            frames.append(verify(0, actual, proof))
        add(label, "register", (owner, aid, data), u(2, 0, fail) if fail else VOID,
            None if fail else owner[4:],
            [] if fail else [event(TOKEN, "register", owner, auditor_id=aid)], frames)

    register("token-register-tampered-proof", "register_token", USER, 3506)
    register("token-register-replay-other-account", "register_token", OTHER, 3506)
    register("token-register-missing-auditor", "register_token", USER, 3301)
    register("token-register-valid", "register_token", USER)

    def sac(value):
        a, b = (USER, token) if value == 1000 else (token, USER)
        return ((SAC, "transfer", vec(a, b, amount(value))),
                vec(address(SAC), vec(symbol("transfer"), a, b, NAME), amount(value)))

    move, moved = sac(1000)
    add("token-deposit", "deposit", (USER, USER, amount(1000)), signer=USER[4:],
        events=[moved, event(TOKEN, "deposit", USER, USER, amount=amount(1000))], children=[move])
    add("token-merge", "merge", (USER,), signer=USER[4:], events=[event(TOKEN, "merge", USER)])

    def submit(cid, method, prefix, args, names, topic, topics, extra):
        case = KEYS[cid] + "_token"
        pi, proof = inputs[case]
        at = prefix * 32
        payload = {}
        for name in names.split():
            size = 64 if name.startswith("c_") or name in ("r_e_point", "escrowed_dvk") else 32
            payload[name] = blob(pi[at:at+size])
            at += size
        oz.check(at == len(pi), "invalid operation layout")
        emitted = {k: v for k, v in payload.items() if not k.startswith("c_")
                   and k not in ("escrowed_dvk", "a_tilde", "a_tilde_new", "sigma_a")}
        for bad in (True, False):
            p = tamper(proof) if bad else proof
            data = blob(fields(payload=fields(**payload), proof=blob(p)))
            label = ("token-withdraw" if cid == 1 else case) + ("-tampered" if bad else "-valid")
            if cid == 1 and bad:
                label += "-proof"
            frames = [auditor] * (2 if cid in (2, 3) else 1) + [verify(cid, pi, p)]
            events = []
            if not bad:
                if cid == 1:
                    move, moved = sac(300)
                    frames.append(move)
                    events.append(moved)
                events.append(event(TOKEN, topic, *topics, **extra, **emitted))
            add(label, method, (*args, data), u(2, 0, 3506) if bad else VOID,
                None if bad else args[0][4:], events, frames)

    submit(1, "withdraw", 8, (USER, USER, amount(300)),
           "c_spend_new sigma b_tilde r_e_point b_tilde_aud_s r_tilde_aud_s",
           "withdraw", (USER, USER), dict(amount=amount(300)))
    add("sac-balance-user", "balance", (USER,), amount(300), target=SAC)
    add("sac-balance-token", "balance", (token,), amount(700), target=SAC)
    if not expanded:
        oz.check(len(plan) == 17 and sum(len(p[-1]) for p in plan) == 14, "two-key graph coverage")
        return plan
    add("after-withdraw", "confidential_balance", (USER,), account(reg, wd[256:320]))
    register("operator-register", "register_operator", OTHER)
    submit(2, "confidential_transfer", 11, (USER, OTHER),
           "c_spend_new c_transfer r_e_point v_tilde b_tilde sigma v_tilde_aud_r "
           "r_tilde_aud_r v_tilde_aud_s b_tilde_aud_s r_tilde_aud_s", "transfer", (USER, OTHER), {})
    submit(4, "set_spender", 10, (USER, OTHER, expiry),
           "c_spend_new c_a escrowed_dvk b_tilde a_tilde sigma sigma_a r_e_point "
           "v_tilde_aud_s b_tilde_aud_s r_tilde_aud_s r_a_tilde_aud_s", "set_spender",
           (USER, OTHER), dict(live_until_ledger=expiry))
    submit(3, "confidential_transfer_from", 11, (OTHER, USER, USER),
           "c_a_new c_transfer r_e_point v_tilde a_tilde_new sigma_a_new v_tilde_aud_r "
           "r_tilde_aud_r v_tilde_aud_s a_tilde_aud_s r_tilde_aud_s", "spender_transfer",
           (OTHER, USER, USER), {})
    add("operator-received", "confidential_balance", (OTHER,), account(op, r=transfer[416:480]))
    add("owner-received", "confidential_balance", (USER,), account(reg, delegate[320:384], spend[416:480]))
    add("delegation-after-spend", "get_spender_delegation", (USER, OTHER),
        fields(allowance_commitment=blob(spend[352:416]), a_tilde=blob(spend[576:608]),
               escrowed_dvk=blob(delegate[448:512]), allowance_salt=blob(spend[608:640]),
               live_until_ledger=expiry))
    for role in ("freezer", "clawback"):
        add("grant-" + role, "grant_role", (MANAGER, symbol(role), ADMIN),
            signer=ADMIN[4:], events=[grant(TOKEN, role)])
    pi, proof = inputs["clawback_token"]

    def claw(p):
        return USER, amount(200), USER, blob(fields(proof=blob(p))), MANAGER

    add("claw-unfrozen", "clawback", claw(proof), u(2, 0, 3604))
    add("freeze-owner", "freeze", (USER, MANAGER), signer=MANAGER[4:],
        events=[event(TOKEN, "frozen", USER)])
    add("claw-tampered", "clawback", claw(tamper(proof)), u(2, 0, 3506),
        children=[auditor, verify(100, pi, tamper(proof))])
    move, moved = sac(200)
    add("claw-valid", "clawback", claw(proof), signer=MANAGER[4:],
        events=[moved, event(TOKEN, "clawback", USER, amount=amount(200), destination=USER)],
        children=[auditor, verify(100, pi, proof), move])
    replay = FINAL + bytes(64) + pi[128:-32] + (1).to_bytes(32, "big")
    add("claw-replay", "clawback", claw(proof), u(2, 0, 3506),
        children=[auditor, verify(100, replay, proof)])
    add("claw-nonce", "clawback_nonce", (USER,), u(3, 1))
    add("owner-after-claw", "confidential_balance", (USER,), account(reg, FINAL))
    add("final-user", "balance", (USER,), amount(500), target=SAC)
    add("final-token", "balance", (token,), amount(500), target=SAC)
    oz.check(len(plan) == 43 and sum(len(p[-1]) for p in plan) == 39, "graph coverage")
    return plan


def check(rows, expanded=True):
    gaps = []
    suite = "oz_token_auditor_integration" if expanded else "oz_two_key_integration"
    plan = manifest(expanded)
    point, = [expected[4] for expected in plan if expected[0] == "auditor-get-key"]
    for i, (row, expected) in enumerate(zip(rows, plan, strict=True)):
        label, target, method, args, want, signer, events, children = expected
        dual = expanded and i == 37
        if dual:
            clawback(row)
        else:
            oz.check("approved_child" not in row, f"{label}: unexpected decision")
        success = not want.startswith(u(2))
        oz.check(row["label"] == label and row["ordinal"] == i and row["expected"] == want.hex()
                 and row["suite"] == suite and row["host"] == "30.0.1"
                 and row["revision"] == oz.OZ and row["protocol"] == 28 and row["reference"] == oz.CANONICAL
                 and row["limits"] == [100_000_000, 40 << 20]
                 and row["expected_by_role"] == [want.hex()] * 3
                 and row["disposition"] == "EXACT" and not row["findings"]["canonical"],
                 f"{label}: identity")
        for r, (role, pin) in zip(row["roles"], PINS.items(), strict=True):
            implementation = {TARGET: pin, AUDITOR: oz.CHILDREN["auditor"],
                              TOKEN: oz.CHILDREN["compliant-token"], SAC: None}[target]
            oz.check(r["role"] == role and r["registry"] == pin and r["target"] == target.hex()
                     and r["implementation"] == implementation and r["method"] == method
                     and r["args"] == vec(*args).hex() and r["success"] is success
                     and r["outcome"] == want.hex() and r["ledger"] == LEDGER and r["upgrade"] is None
                     and r["deployment"] is (method == "__constructor")
                     and r["exceeded"] == [False]*4, f"{label} {role}: invocation")
            oz.check(r["events"] == [e.hex() for e in events], f"{label} {role}: ordered events")
            expected_auth = []
            if signer:
                sub = [auth(SAC, "transfer", (USER, address(TOKEN), amount(1000)))] if method == "deposit" else []
                invocation = (u(2) + PREIMAGE + u(0) + bytes.fromhex(pin) + vec(*args)[8:] + u(0)
                              if signer == SOURCE else auth(target, method, args, *sub))
                expected_auth = [[signer.hex(), invocation.hex()]]
            oz.check(r["auth"] == expected_auth, f"{label} {role}: auth tree")
            root_data = args[0] if len(args) == 1 else vec(*args)
            entries = [(None, target, method, root_data)]
            if i != 0:
                entries.extend((TOKEN, *child) for child in children)
            # The host marks events from a rolled-back parent as failed even
            # when its child returned normally. Verify both the return value
            # and that flag; a false return is different from a child trap.
            trace = []

            def returned(contract, function, value):
                data = u(0, 1) + contract + u(2, 0, 2) + symbol("fn_return") + symbol(function) + value
                trace.append(dict(event=data.hex(), failed=not success))

            for caller, callee, name, data in entries:
                origin = u(0) if caller is None else u(1) + caller
                entry = u(0) + origin + u(2, 0, 3) + symbol("fn_call") + blob(callee) + symbol(name) + data
                trace.append(dict(event=entry.hex(), failed=caller is not None and not success))
                if caller is not None and label != "token-register-missing-auditor":
                    result = {"get_key": point, "verify_proof": u(0, int(success)), "transfer": VOID}
                    returned(callee, name, result[name])
            if success:
                returned(target, method, want)
            observed = []
            for diagnostic in r["diagnostics"]:
                data = bytes.fromhex(diagnostic["event"])
                topics = data[52:] if data[4:8] == u(1) else data[20:]
                if topics.startswith((symbol("fn_call"), symbol("fn_return"))):
                    observed.append(diagnostic)
            oz.check(observed == trace, f"{label} {role}: ordered calls and returns")
            for f, (callee, name, data) in zip(r["frames"], children, strict=True):
                oz.check(f["target"] == callee.hex() and f["method"] == name and f["depth"] == 1
                         and f["input"] == data.hex() and f["failed"] is (not success)
                         and f["caller"] == (None if i == 0 else TOKEN.hex()),
                         f"{label} {role}: frame {name}")
                if name == "verify_proof":
                    # ScVec header, U32 circuit and two fixed-alignment ScBytes.
                    cid = int.from_bytes(data[16:20], "big")
                    size = int.from_bytes(data[24:28], "big")
                    pi, proof = data[28:28+size], data[36+size:]
                    oz.check(f["verify"] == dict(circuit=cid, input=digest(data), pi=digest(pi),
                             proof=digest(proof), pi_len=len(pi), proof_len=14592),
                             f"{label} {role}: delivered verifier bytes")
                else:
                    oz.check(f["verify"] is None, f"{label}: unexpected verifier")
            for item in [r, *r["frames"]]:
                oz.check(len(item["costs"]) == 16 and all(type(v) is int for v in item["costs"])
                         and item["costs"][0] > 0, f"{label}: counters")
        _, ref, candidate = row["roles"]
        for j, (a, b) in enumerate(zip([ref, *ref["frames"]], [candidate, *candidate["frames"]], strict=True)):
            for k, (x, y) in enumerate(zip(a["costs"], b["costs"], strict=True)):
                if dual and j == 3 and k == 1:
                    oz.check((x, y) == (0, 29934), "changed memory outcomes")
                elif y > x:
                    gaps.append(f"{label} {'root' if j == 0 else j - 1} cost[{k}] +{y-x}")
    oz.check(not gaps, "MISMATCH:\n" + "\n".join(gaps))


if __name__ == "__main__":
    oz.check(sys.argv[3:] in ([], ["--two-key"]), "expected JOURNAL SHA256 [--two-key]")
    path = Path(sys.argv[1])
    oz.require_regular(path)
    raw = path.read_bytes()
    oz.check(digest(raw) == sys.argv[2], "journal seal")
    check([json.loads(line) for line in raw.splitlines()], expanded=len(sys.argv) == 3)
