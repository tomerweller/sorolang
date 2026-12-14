"""Run the private smart-account storage suites with the SDK's original types."""
import re
import subprocess


def account_storage_tests(package, helper, run, root):
    # These suites call storage functions directly, without the trait's self
    # authorization. Keep production auth in the separate signed-entry suite.
    code = helper.read_text().replace("        auth self\n", "")
    code = code.replace("pub fn __check_auth(", "pub fn do_check_auth(")
    code = code.replace("view fn validate_ids(", "pub view fn validate_signers_and_policies(")
    code = code.replace("validate_ids(", "validate_signers_and_policies(")
    code = code.replace("fn authenticate(", "fn check_signature(").replace(", authenticate)", ", check_signature)")
    code = code.rstrip()[:-1] + """
    pub fn validate_no_canonical_duplicates(signers: Vec<Signer>) {
        checks.validate_unique(signers)
    }
    pub fn get_validated_context_by_id(context: Context, signers: Vec<Signer>, id: u32) -> Tuple<ContextRule,Context,Vec<Signer>> {
        let start = Plan(ids: vec(id), supplied: signers, allowed: empty_vec::<Signer>(), contexts: empty_vec::<Validated>())
        let v = get(resolve(start, context, 0).contexts, 0)
        return tuple(v.rule, v.context, v.matched)
    }
    pub fn authenticate(preimage: AuthDigestPreimage, signer: Signer, sig: Bytes) {
        let signatures = put(empty_map::<Signer,Bytes>(), signer, sig)
        let a = Authentication(preimage: preimage, signatures: signatures, allowed: vec(signer), contexts: empty_vec::<Context>())
        let checked = check_signature(a, signer, 0)
    }
}
"""
    storage = helper.with_name("storage.soro")
    storage.write_text(code)
    run(root / "target/debug/soro", "build", storage, "--protocol", "28")
    folder = package / "src/smart_account/test"
    api = (folder.parent / "storage.rs").read_text()
    # Generate forwarding functions from the pinned signatures. The surrounding
    # mock contract keeps the original event scope and avoids WASM reentry.
    for module in ["signers_and_policies", "context_rules"]:
        path = folder / (module + ".rs")
        text = path.read_text()
        imports = re.search(r"storage::\{([^}]+)\}", text)[1]
        names = re.findall(r"\b[a-z_]+\b", imports)
        text = text.replace(imports, re.sub(r"\b[a-z_]+\s*,", "", imports))
        text = text.replace("e.register(MockContract, ())",
                            f'e.register(include_bytes!(r"{storage.with_suffix(".wasm")}").as_slice(), ())')
        text = text.replace("e.mock_all_auths();", "e.mock_all_auths_allowing_non_root_auth();")
        text = re.sub(r"e\.as_contract\((&?address|account|&account_b),", r"in_frame(&e, \1,", text)
        text = re.sub(r"(e\.storage\(\)\.instance\(\)\.set\(&SmartAccountStorageKey::\w+, &u32::MAX\);)",
                      r"e.as_contract(&address, || { \1 });", text)
        text = re.sub(r"(e\.storage\(\)\.persistent\(\)\.get\(&(?:count_key|SmartAccountStorageKey::\w+\(id\))\)\.unwrap\(\))",
                      r"e.as_contract(&address, || \1)", text)
        text += """
fn in_frame<T>(e: &Env, account: &Address, f: impl FnOnce() -> T) -> T {
    let frame = e.register(MockContract, ());
    e.as_contract(&frame, || {
        e.storage().instance().set(&symbol_short!("target"), account);
        f()
    })
}
"""
        for name in names:
            signature = re.search(rf"pub fn {name}\(([^)]*)\)([^{{]*)\{{", api)
            args = re.findall(r"\b(\w+): ", signature[1])[1:]
            if name == "do_check_auth":
                args[0] += ".to_bytes()"
            params = "(" + ", ".join(args) + ",).into_val(e)" if args else "Vec::new(e)"
            sig = signature[0].replace("pub fn", "fn").replace("&Hash<", "&soroban_sdk::crypto::Hash<")
            sig = sig.replace("SmartAccountError", "crate::smart_account::SmartAccountError")
            result = "Ok(())" if name == "do_check_auth" else "result"
            ty = ": ()" if name == "do_check_auth" else ""
            text += f"""
{sig}
    use soroban_sdk::IntoVal;
    let target: Address = e.storage().instance().get(&symbol_short!("target")).unwrap();
    let result{ty} = e.invoke_contract(&target, &soroban_sdk::Symbol::new(e, "{name}"), {params});
    {result}
}}
"""
        path.write_text(text)
    result = run("cargo", "test", "--locked", "--manifest-path", package / "Cargo.toml",
               "--lib", "--", "smart_account::test::context_rules::", "smart_account::test::signers_and_policies::",
               "--include-ignored", stdout=subprocess.PIPE)
    return result.stdout
