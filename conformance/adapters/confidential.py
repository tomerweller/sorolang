"""Replay the confidential package's token and compliance test hosts."""
import re
import subprocess


def confidential_tests(tree, src, root, run):
    package = tree / "packages/confidential"
    # The package's TokenHost starts with no compliance config and requires
    # admin auth directly. BareContract tests invoke individual initializers.
    code = re.sub(r"    module roles.*?    export AccessControl from roles\n", "",
                  src.read_text(), flags=re.S)
    code = code.replace("init(admin: Address, underlying_asset: Address, verifier: Address, auditor: Address, compliance: ComplianceConfig)",
                        "init(underlying_asset: Address, verifier: Address, auditor: Address)")
    code = re.sub(r"        roles.init.*?\n        configure\(compliance\)\n", "", code)
    code = re.sub(r"        check is_some\(has_role.*?\n", "", code)
    code = re.sub(r"    fn (on_\w+|set_\w+)\(", r"    pub fn \1(", code)
    code = code.replace("    view fn address_field", "    pub view fn address_field")
    for name, body in [("host", code), ("bare", re.sub(r"    init\(.*?\n    }", "", code, count=1, flags=re.S))]:
        path = package / f"{name}.soro"
        path.write_text(body)
        run(root / "target/debug/soro", "build", path, "--protocol", "28")

    def wasm(name):
        return f'include_bytes!(r"{package}/{name}.wasm").as_slice()'

    path = package / "src/test.rs"
    text = path.read_text().replace("e.register(TokenContract,", f'e.register({wasm("host")},')
    text = text.replace("e.register(BareContract,", f'e.register({wasm("bare")},')
    text = text.replace("e.as_contract(&bare, || {", "e.as_contract(&e.register(BareContract, ()), || {")
    text = text.replace("h.e.as_contract(&h.token_addr, || {", "h.e.as_contract(&h.e.register(BareContract, ()), || {")
    text = re.sub(r"token_storage::(set_\w+)\(&([h.]*e)(?:, &(\w+))?\);",
                  lambda m: f'ops::Client::new(&{m[2]}, &{"bare" if m[2] == "e" else "h.token_addr"}).{m[1]}('
                            + (f"&{m[3]}" if m[3] else "") + ");", text)
    text = text.replace("token_storage::address_to_field(&e, ",
                        f'ops::Client::new(&e, &e.register({wasm("bare")}, ())).address_field(')
    bindings = '\nmod ops { soroban_sdk::contractimport!(file = "host.wasm"); }\n'
    path.write_text(text + bindings)

    path = package / "src/compliance/test.rs"
    text = path.read_text().replace("e.register(TokenHost,", f'e.register({wasm("host")},')
    # Keep fixture writes and SDK reads on the account under test. Calls to
    # WASM need a different outer frame (the host disallows reentry).
    text = text.replace("e.mock_all_auths();", "e.mock_all_auths_allowing_non_root_auth();")
    text = text.replace("h.e.as_contract(&h.host, ||", "h.e.as_contract(&h.e.register(Frame, ()), ||")
    text = text.replace(
        "h.e.as_contract(&h.e.register(Frame, ()), || register_minimal_account", "h.e.as_contract(&h.host, || register_minimal_account")
    text = re.sub(r"(h\.e\.storage\(\)\s*\.(?:persistent|instance)\(\)\s*\.(?:set|remove)\(.*?\));",
                  r"h.e.as_contract(&h.host, || \1);", text, flags=re.S)
    text = re.sub(r"(crate::storage::get_\w+\(&h\.e[^;]*\));", r"h.e.as_contract(&h.host, || \1);", text)
    text = re.sub(r"assert!\(!(h\s*\.e\s*\.storage\(\).*?)\);", r"assert!(!h.e.as_contract(&h.host, || \1));", text, flags=re.S)
    client = "ConfidentialComplianceClient::new(&h.e, &h.host)"
    text = re.sub(r"\b(unfreeze|freeze)\(&h.e, (&?\w+)\)", rf"{client}.\1(\2, &h.admin)", text)
    text = re.sub(r"\bset_compliance_config\(\s*&h.e,\s*(&(?:ComplianceConfig \{[^}]+\}|base_config\(\)|new_config)),?\s*\)", rf"{client}.set_compliance_config(\1, &h.admin)", text)
    text = text.replace("is_frozen(&h.e, ", client + ".is_frozen(")
    text = text.replace("compliance_config(&h.e)", client + ".compliance_config()")
    hooks = {"register": ("register", 1), "merge": ("owner", 1), "revoke_spender": ("owner", 1),
             "deposit": ("move", 2), "transfer": ("move", 2), "withdraw": ("move", 2),
             "set_spender": ("set_spender", 2), "spender_transfer": ("spender_transfer", 3)}

    def forward(match):
        method, count = hooks[match[1]]
        accounts = [a.strip() for a in match[2].split(",")][:count]
        return f'ops::Client::new(&h.e, &h.host).on_{method}({", ".join(accounts)});'

    text = re.sub(r"ComplianceHooks::on_(\w+)\(\s*&h.e,(.*?)\);", forward, text, flags=re.S)
    path.write_text(text + bindings + "\n#[contract] struct Frame;\n")
    # The ten verifier helpers run separately through the actual registry
    # in oz_replay.py; this workspace has the token-specific mock adapter.
    return run("cargo", "test", "--locked", "--manifest-path", package / "Cargo.toml",
               "--lib", "--", "test::", "compliance::test::", "--include-ignored", "--skip", "auditor::",
               "--skip", "verifier::", stdout=subprocess.PIPE).stdout
