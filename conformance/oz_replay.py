"""Run the pinned registry's SDK and package tests in isolated OZ trees."""
from hashlib import sha256
import re
import subprocess

import oz_upgrade as oz
from adapters import sdk30
from suites import attempt, passed_tests

EXAMPLE = "examples/confidential/verifier"
PACKAGE = "packages/confidential"
EXAMPLE_TEST = "e88b053d907098fd9218044fdd57350d6703b9c68958e8fb3eac46ee386b9985"
PACKAGE_TEST = "7332a3c34e3cd7e11326d068882d5389ccebccdf0a6fa53980339555f89a3f0b"


def read_tests(path, pin):
    raw = path.read_bytes()
    oz.check(sha256(raw).hexdigest() == pin, f"changed upstream test source {path}")
    return raw.decode()


def package_adapter(text, wasm):
    # Keep the outer MockContract frame and use it as the manager. Its direct
    # calls satisfy real invoker authorization; no extra auth mocking is needed.
    frame = "let address = e.register(MockContract, ());"
    oz.check(text.count(frame) == 10, "missing helper frame")
    text = text.replace(frame, frame + f'''
    let registry = e.register(include_bytes!(r"{wasm}").as_slice(), (&address, &address));
    let client = crate::verifier::ConfidentialVerifierClient::new(&e, &registry);''')
    text, writes = re.subn(
        r"((?:register|update)_verification_key)\(&e, ([^,]+), (.+?)\);",
        r"client.\1(&\2, \3, &address);", text)
    text, reads = re.subn(r"get_verification_key\(&e, ([^)]+)\)",
                          r"client.get_verification_key(&\1)", text)
    text, proofs = re.subn(r"verify_proof\(&e, ([^,]+), ",
                           r"client.verify_proof(&\1, ", text)
    oz.check((writes, reads, proofs) == (11, 4, 2), "helper call inventory changed")
    # The storage-key test deliberately reads the raw instance slot.
    text, slots = re.subn(r"(let stored: Bytes = )(e\s*\.storage\(\).*?\.unwrap\(\));",
                          r"\1e.as_contract(&registry, || \2);", text, flags=re.S)
    oz.check(slots == 1, "missing direct key assertion")
    return text


def expectations(text, prefix):
    tests = re.findall(r'#\[test\]\n( *#\[should_panic.*\]\n)?fn (\w+)\(\)', text)
    return sorted(prefix + name + (" - should panic" if panic else "") for panic, name in tests)


def execute(tree, role, run, wasm=None):
    example = tree / EXAMPLE / "src/test.rs"
    package = tree / PACKAGE / "src/verifier/test.rs"
    sdk = read_tests(example, EXAMPLE_TEST)
    helpers = read_tests(package, PACKAGE_TEST)
    inventory = []
    failures = []
    try:
        if wasm:
            target = "e.register(ConfidentialVerifierContract, (admin, manager))"
            oz.check(sdk.count(target) == 1, "missing SDK registration")
            example.write_text(sdk.replace(
                target, f'e.register(include_bytes!(r"{wasm}").as_slice(), (admin, manager))'))
            package.write_text(package_adapter(helpers, wasm))
        for crate, text, prefix, count in [
            (EXAMPLE, sdk, "test::", 5),
            (PACKAGE, helpers, "verifier::test::", 10),
        ]:
            with attempt(failures, crate):
                result = run("cargo", "test", "--locked", "--manifest-path", tree / crate / "Cargo.toml",
                             "--lib", "--", prefix, "--include-ignored", "--test-threads=1",
                             stdout=subprocess.PIPE)
                names = sorted(passed_tests(result.stdout, filtered=True))
                oz.check(len(names) == count and names == expectations(text, prefix),
                         f"{role} {crate}: missing or changed tests: {names}")
                print(f"REGISTRY {role} {crate} {len(names)}: {', '.join(names)}", flush=True)
                inventory.extend(("package::" if crate == PACKAGE else "") + name for name in names)
    finally:
        if wasm:
            example.write_text(sdk)
            package.write_text(helpers)
    if failures:
        raise ExceptionGroup(f"incomplete {role} registry tests", failures)
    return sorted(inventory)


def prepare_registry(tree):
    # This copy must be fresh. In particular the compliant-token fixture
    # adapter changes the package tests in the shared SDK replay workspace.
    original = (tree / "Cargo.lock").read_bytes()
    oz.check(sha256(original).hexdigest() == oz.LOCKS[oz.HISTORICAL], "wrong source lock")
    lock, _ = oz.upgraded(original)
    (tree / "Cargo.lock").write_bytes(lock)
    oz.verify_lock(tree / "Cargo.lock", oz.CANONICAL)


def replay_registry(tree, src, reference, run):
    oz.verify_lock(tree / "Cargo.lock", oz.CANONICAL)
    failures = []
    native = None
    with sdk30.test_host(tree, "oz"):
        with attempt(failures, "native"):
            native = execute(tree, "native", run)
        for role, wasm in [(oz.CANONICAL, oz.canonical_reference()),
                           ("sdk30", reference), ("soro", src.with_suffix(".wasm"))]:
            with attempt(failures, role):
                inventory = execute(tree, role, run, wasm)
                if native is not None:
                    oz.check(inventory == native, f"{role} test inventory mismatch")
    oz.verify_lock(tree / "Cargo.lock", oz.CANONICAL)
    if failures:
        raise ExceptionGroup("failed registry replays", failures)
    print(f"PASS {EXAMPLE} {len(native)}: {', '.join(native)}", flush=True)
    return native
