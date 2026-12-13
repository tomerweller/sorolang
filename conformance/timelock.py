"""Run the package timelock tests through the example's WASM client."""

import re


def timelock_tests(tree, crate):
    source = (tree / "packages/governance/src/timelock/test.rs").read_text()
    source = re.sub(r"use crate::timelock::\{[^}]+\};", """
use stellar_governance::timelock::{Operation, OperationState, TimelockStorageKey};
use soroban_sdk::{Address, testutils::Address as _};
use crate::{TimelockController, TimelockControllerClient};
""", source)
    # The package starts with uninitialized delay storage. Give the client
    # the roles needed to exercise the same operations through public calls.
    source = source.replace("let e = Env::default();", """
    let e = Env::default();
    e.mock_all_auths_allowing_non_root_auth();
    let admin = Address::generate(&e);
    let controller = e.register(TimelockController, (
        0u32, vec![&e, admin.clone()], soroban_sdk::Vec::<Address>::new(&e), Some(admin.clone())
    ));
    e.as_contract(&controller, || e.storage().instance().remove(&TimelockStorageKey::MinDelay));
    let client = TimelockControllerClient::new(&e, &controller);""")
    source = source.replace("get_min_delay(&e)", "client.get_min_delay()")
    source = re.sub(r"set_min_delay\(&e, (\d+)\)", r"client.update_delay(&\1, &admin)", source)
    source = source.replace("cancel_operation(&e, &id)", "client.cancel(&id, &admin)")
    source = re.sub(r"(get_operation_state|get_operation_ledger)\(&e, ", r"client.\1(", source)
    for method, condition in {
        "operation_exists": "!= OperationState::Unset",
        "is_operation_ready": "== OperationState::Ready",
        "is_operation_done": "== OperationState::Done",
    }.items():
        source = re.sub(rf"{method}\(&e, (&\w+)\)", rf"(client.get_operation_state(\1) {condition})", source)
    source = source.replace("is_operation_pending(&e, &id)",
        "matches!(client.get_operation_state(&id), OperationState::Waiting | OperationState::Ready)")

    def operation(match):
        method, op, delay = match.groups()
        params = [f"&{op}.{field}" for field in ("target", "function", "args", "predecessor", "salt")]
        if method == "schedule":
            params.extend([f"&{delay}", "&admin"])
        elif method == "execute":
            params.append("&None")
        else:
            method = "hash_operation"
        return f"client.{method}({', '.join(params)})"

    source = re.sub(r"(hash|schedule|execute)_operation\(&e, &(\w+)(?:, (\d+))?\)", operation, source)
    (crate / "src/package_timelock.rs").write_text(source)
    with (crate / "src/lib.rs").open("a") as lib:
        lib.write("\n#[cfg(test)] mod package_timelock;\n")
