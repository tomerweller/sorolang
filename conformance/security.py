"""Check each Stellar account safeguard independently of ordinary parity."""
from stock import DEPLOYER, INSTANCE, expected, run

PINS = ("3d0c182dced3e886856f7afdbe2034ebc309440a23edc34ee9bc44215ec65658",
        "c16f700f250991b7ca5315bf671e74927e319c1fb2f31a0ed8bda38ea54ff80f")

# SHA-256 of the XDR argument vector in account.test.soro, not of a label.
ARGS = {
    "empty": "83ffffbc9bed6f4cd2a861309babbb49d161a3479b92c4e85ca6355ac366aba1",
    "one": "1cdf80570c36ffbd0a9caf2efa3563258d37a52486ad888b2deec07e8f9efe11",
    "duplicate": "5f514744cfa7912aca242f0f7513a9db17b087a9be6ce7eb7426626d7eba1298",
    "two": "3eb097767621ccb3aba95558f58c1b86791cf38f0c126d1369ec96877d2f3e66",
    "unsigned_ping": "9d142ab5efedfb25f9cf69fad9f3dd5fa55377708d6988265e07b198abb0760b",
    "self": "0d89edb853743cc208274f9e924ca832d35ce2bbc388a29f039676d1add2c875",
    "repeated_signature": "cc599bdac7ec1ef863dd3f5a85da8ac83bd02359d4f4cca211d2c4a91599a140",
    "limit": "b2a79b0f148a287fe622fe71e0d48c9dec1afcdd50436c4e551c1628c18cf181",
    "burn60": "dcdd0f847e635135ccff5eb78cf2aae316adbd7464054a447fa5fe85473f2519",
    "twice": "69babbcc093eed657ff557d0d188f6fa769ea7c6d0ab28f73b979dd426aaa08b",
    "negative": "3048e73c9b880796fe1fe73e241e1699640a339aedb6bc75d0fdd410120696b9",
    "over": "130acd0d8e4328741759fd95b355cebc455d9c76d3bbebe21ecb0473e71b6e6a",
    "at_limit": "bc938dcfbb565b8e8d62d3fde295b999e48253ebde643401fd982d5fbab84adc",
    "unsigned_burn": "32b6d2a96c7bfda1011ec3c9886f440bec1f75f29a114b32915c817a2edb1868",
}
# Full CreateContractV2 authorizations (only the verified executable normalized).
CREATE = {
    "empty": "30c67cb1a2511aa172470126605ee7a9dc11d3d2d12d0962466fc8c4c9d311ed",
    "one": "9cf6aebc893baf5805a991983622d2733bacfe813bc6c8cc7699dcdea662d727",
    "duplicate": "0d6108bf58f5639aa2ef9f74cdcf5e6511c1f653f5f18a11af875ef372e47b09",
    "two": "3ca8d3b000c08e0c0e8fbe5eb7f4ae0fbdef7c5ab75772e739ce5e6b329051e5",
}
# Complete instance XDR: Signer entries, SignerCnt and (only for limited)
# SpendLimit(token 2)=100. The SDK's duplicate instance has one key but count 2.
INSTANCE_VALUE = {
    "empty": "0ad5663cc842fb16549912794929b7d5dd4282046c8747ec1ae56ddac0e34395",
    "one": "79c638d81fbafde2369e0a2558a1da4817ef641405894fa48cb340e8e7130073",
    "duplicate": "a81f664d71c1b4cc8512d95b2307260ef0de153120a2baa75af52b05baeff267",
    "two": "297e4d1d9dcdc5dde2459afc08e25a8eb7bb0eec77a0e211875c239514374228",
    "limited": "ac9aebc8cef6e822d8a69692f610100f5b70df3e97abe865ca4d6181b8bb3f0c",
}
STATE = {k: [[INSTANCE, v, 4095]] for k, v in INSTANCE_VALUE.items()}
STATE["limited"].append([  # recording-auth nonce and temporary expiry
    "c1bf33222fadb53a31205883a87fd4a91d7073f27b381e7e44100d6425b77934",
    "b40711a88c7039756fb8a73827eabe2c0fe5a0346ca7e0a104adc0fc764f528d", 6311999])
LIMIT_AUTH = [["e3783ff16c457d9f5ffdd6f616e95874889c40ba3e8a08daccce4be1f248f5b5",
               "4fc01a0519e283db3287c3a6ca779b6d9f3735b639a35d7fc5496576f216e649"]]

OK, DENIED, TRAP = "Void", "Error(Contract(1))", "Error(WasmVm(InvalidAction))"
CASES = {
    "local::empty_signer_set": [("empty", "Error(Context(InvalidAction))", OK)],
    "local::empty_signatures": [("one", OK, OK), ("unsigned_ping", DENIED, OK)],
    "local::distinct_signers": [
        ("duplicate", OK, OK), ("self", OK, DENIED),
        ("one", OK, OK), ("self", OK, OK),
        ("repeated_signature", "Error(Contract(3))", "Error(Contract(3))"),
        ("two", OK, OK), ("self", DENIED, DENIED)],
    "local::signed_limited_burn": [
        ("two", OK, OK), ("burn60", OK, OK), ("limit", OK, OK),
        ("burn60", OK, TRAP), ("twice", DENIED, TRAP),
        ("negative", "Error(Contract(2))", TRAP), ("over", DENIED, TRAP),
        ("at_limit", OK, TRAP)],
    "local::limited_burn_requires_a_signature": [
        ("two", OK, OK), ("limit", OK, OK), ("unsigned_burn", DENIED, TRAP),
        ("burn60", OK, TRAP), ("twice", DENIED, TRAP),
        ("duplicate", OK, OK), ("self", OK, DENIED)],
}


def manifest(case):
    states = [[], []]
    for i, (key, a, b) in enumerate(CASES[case]):
        pair = []
        for side, result in enumerate((a, b)):
            before = after = states[side]
            auth = []
            operation = "__check_auth"
            if key in CREATE:
                operation = "__constructor"
                before = after = []
                if result == OK:
                    after = STATE["one" if key == "duplicate" and side == 0 else key]
                    auth = [[DEPLOYER, CREATE[key]]]
            elif key == "limit":
                operation, after, auth = "add_limit", STATE["limited"], LIMIT_AUTH
            states[side] = after
            pair.append(expected(result, before, after, auth))
        yield case, i, operation, ARGS[key], *pair


if __name__ == "__main__":
    failed = [case for case in CASES if not run(
        "account", PINS, manifest(case), "stock::account_security",
        ACCOUNT_CASE=case, ACCOUNT_CASES=",".join(CASES))]
    if failed:
        raise SystemExit(f"Account MISMATCH: {failed}")
