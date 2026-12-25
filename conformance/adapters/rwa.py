"""Exercise the RWA package's storage tests through Soro WASM clients."""
import re


def rwa_tests(tree, crate, src, run, root):
    # The package tests start without a verifier, policy, or constructor
    # events. Unlike the example, the base package accepts muxed transfers.
    code = src.read_text()
    code = re.sub(r"    init\(name:.*?\n    }", """
    init(admin: Address) {
        token.init()
        roles.init(admin, [] as [Address], [] as [Symbol], [] as [Address])
    }
    pub fn get_free_tokens(a: Address) -> i128 { return balance(a) - get_frozen_tokens(a) }
    pub fn set_onchain_id(a: Address) {
        write identity = a
        emit(topics: ['token_onchain_id_updated', a])
    }
    instance ceiling: i128 key ['Cap']
    pub fn set_cap(limit: i128) { write ceiling = limit }
    pub view fn cap() -> i128 { return read ceiling else trap }
    """, code, count=1, flags=re.S)
    refusal = "check muxed_id(to) == none else IdentityVerificationFailed"
    if code.count(refusal) != 1:
        raise SystemExit("rwa_token: the muxed address check changed; update this adapter")
    code = code.replace(refusal, "")
    code = code.replace("fn create(to: Address, amount: i128) {", """fn create(to: Address, amount: i128) {
        check !exists ceiling || total_supply() + amount <= cap() else FungibleTokenError.ExceededCap""")
    test_src = crate / "package.soro"
    test_src.write_text(code)
    run(root / "target/debug/soro", "build", test_src, "--protocol", "28")

    text = (tree / "packages/tokens/src/rwa/test.rs").read_text()
    text = text.replace("use crate::{", "use stellar_tokens::{")
    # Retain the test bodies for both native wrapper contracts, replacing
    # their registrations with the corresponding WASM configurations.
    text = re.sub(r"#\[contract\]\s*struct NoOmnibusToken;.*?(?=#\[test\])", "", text, flags=re.S)
    text = re.sub(r"#\[contract\]\s*struct CappedRWAContract;.*?(?=#\[test\])", "", text, flags=re.S)
    text = text.replace("extern crate std;", """extern crate std;
mod package { soroban_sdk::contractimport!(file = "package.wasm"); }
use soroban_sdk::Symbol;
use crate::contract::{RWATokenContract, RWATokenContractClient};
""")
    text = re.sub(r"let token = e.register\(NoOmnibusToken, \(\)\);.*?let client = NoOmnibusTokenClient::new\(&e, &token\);", """
    let holder = Address::generate(&e);
    let verifier = e.register(MockIdentityVerifier, ());
    let compliance = e.register(MockCompliance, ());
    let token = e.register(RWATokenContract, (String::from_str(&e, "RWA"), String::from_str(&e, "RWA"),
        holder.clone(), holder.clone(), compliance, verifier));
    let client = RWATokenContractClient::new(&e, &token);
    client.mint(&holder, &100, &holder);
    """, text, flags=re.S)
    setup = """
    e.mock_all_auths_allowing_non_root_auth();
    let frame = e.register(MockRWAContract, ());
    let address = e.register(package::WASM, (frame.clone(),));
    e.as_contract(&address, || {
        e.storage().persistent().set(&(Symbol::new(&e, "HasRole"), frame.clone(), symbol_short!("manager")), &0u32);
    });
    let rwa = package::Client::new(&e, &address);"""
    text = text.replace("e.as_contract(&address, ||", "e.as_contract(&frame, ||")
    text = text.replace("let address = e.register(MockRWAContract, ());", setup)
    text = re.sub(r"let address = e.register\(CappedRWAContract,.*?let operator = Address::generate\(&e\);", setup + """
    let operator = frame.clone();
    rwa.set_identity_verifier(&identity_verifier, &operator);
    rwa.set_compliance(&compliance, &operator);
    rwa.set_cap(&300);
    let client = rwa;""", text, flags=re.S)
    text = re.sub(r"(e.storage\(\).instance\(\).set\(&RWAStorageKey::Version, .*?;)", r"e.as_contract(&address, || { \1 });", text)
    for helper in ("setup_all_contracts", "set_and_return_compliance", "set_and_return_identity_verifier"):
        text = text.replace(f"fn {helper}(e: &Env)", f"fn {helper}(e: &Env, rwa: &package::Client, frame: &Address)")
        text = text.replace(f"{helper}(&e)", f"{helper}(&e, &rwa, &frame)")
        text = text.replace(f"{helper}(e)", f"{helper}(e, rwa, frame)")
    text = text.replace("pausable::pause(&e)", "rwa.pause(&frame)")
    text = text.replace("Capped::set_cap(&e, ", "rwa.set_cap(&")
    text = re.sub(r"<(?:Capped)?RWA as \w+>::|CappedRWA::", "RWA::", text)
    # Preserve nested vec! expressions and MuxedAddress constructors while
    # borrowing scalar arguments for the generated SDK client.
    def adapt(match):
        name, args = match.groups()
        args = args.strip().strip(",").strip()
        if name == "transfer":
            args = args.replace("&MuxedAddress::", "MuxedAddress::")
        if not name.startswith("batch_"):
            args = re.sub(r", (-?\d+|true|false)(?=,|$)", r", &\1", args)
        if name in {"mint", "burn", "forced_transfer", "recover_balance", "set_address_frozen",
                    "freeze_partial_tokens", "unfreeze_partial_tokens", "set_compliance", "set_identity_verifier"} \
                or name.startswith("batch_") and name != "batch_transfer":
            args += ", &frame"
        return f"rwa.{name}({args})"

    text = re.sub(r"RWA::(\w+)\(\s*&?e\b((?:[^();]|\([^()]*\)|\([^()]*\([^()]*\)[^()]*\))*)\)", adapt, text)
    (crate / "src/package_rwa.rs").write_text(text)
    with (crate / "src/lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)] mod package_rwa;\n")
