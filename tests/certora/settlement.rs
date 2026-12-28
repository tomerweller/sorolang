//! Check the transfer sequence used by each Swap leg against the compiled
//! PausableToken. The caller control checks the same arguments on both assets.
use super::*;
use soroban_env_common::{Error, Symbol, Val};
use wasm_encoder::ValType::{I32, I64};

#[test]
#[ignore = "requires Certora Prover"]
fn compiled_token_leg() {
    let root = Path::new("examples/openzeppelin/fungible_pausable");
    let wasm = Source::new(
        include_str!("../../examples/openzeppelin/fungible_pausable/fungible_pausable.soro"),
        root,
    )
    .compile()
    .unwrap();
    let host = |m: &str, n: &str, arity| (m.into(), n.into(), vec![I64; arity], vec![I64]);
    let imports = [
        ("env".into(), "CERTORA_assume_c".into(), vec![I32], vec![]),
        ("env".into(), "CERTORA_assert_c".into(), vec![I32], vec![]),
        host("env", "CERTORA_SOROBAN_digest_cmp", 2),
        host("env", "CERTORA_SOROBAN_is_auth", 1),
        host("env", "CERTORA_SOROBAN_expect_error", 1),
        host("v", "_", 0),
        host("v", "6", 2),
        host("l", "_", 3),
    ];
    let symbol =
        |s| I::I64Const(Val::from(Symbol::try_from_small_str(s).unwrap()).get_payload() as i64);
    let bundle = soro::certora::instrument_sunbeam(&wasm, &imports, |entries, ids| {
        let [assume, assert, cmp, permitted, expect, empty, push, put] =
            *<&[u32; 8]>::try_from(ids).unwrap();
        ["leg", "short", "reach_leg", "reach_short"]
            .into_iter()
            .map(|name| {
                let short = name.ends_with("short");
                // seller, buyer, escrow, offer, due; locals 5..7 are tagged amounts.
                let mut f = Function::new([(3, I64)]);
                let mut emit = |ops: &[I]| {
                    for op in ops {
                        f.instruction(op);
                    }
                };
                // Witness the host test's positive refund. Only the existential
                // checks use concrete amounts; safety includes exact fills.
                if name.starts_with("reach_") {
                    let (offer, due) = if short { (5001, 4500) } else { (1000, 950) };
                    for (param, value) in [(3, offer), (4, due)] {
                        emit(&[
                            I::LocalGet(param),
                            I::I32Const(value),
                            I::I32Eq,
                            I::Call(assume),
                        ]);
                    }
                }
                for i in 0..3 {
                    emit(&[
                        I::LocalGet(i),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(77),
                        I::I64Eq,
                        I::Call(assume),
                    ]);
                    for j in 0..i {
                        emit(&[
                            I::LocalGet(i),
                            I::LocalGet(j),
                            I::Call(cmp),
                            I::I32WrapI64,
                            I::Call(assume),
                        ]);
                    }
                }
                for i in [0, 2] {
                    emit(&[
                        I::LocalGet(i),
                        I::Call(permitted),
                        I::I32WrapI64,
                        I::Call(assume),
                    ]);
                }
                emit(&[
                    I::LocalGet(3),
                    I::LocalGet(4),
                    I::I32GeU,
                    I::Call(assume),
                    I::LocalGet(4),
                    I::I32Const(0),
                    I::I32GtU,
                    I::Call(assume),
                ]);
                for i in [3, 4] {
                    emit(&[
                        I::LocalGet(i),
                        I::I64ExtendI32U,
                        I::I64Const(8),
                        I::I64Shl,
                        I::I64Const(11),
                        I::I64Or,
                        I::LocalSet(i + 2),
                    ]);
                }
                emit(&[
                    I::LocalGet(5),
                    I::LocalGet(6),
                    I::I64Sub,
                    I::I64Const(11),
                    I::I64Add,
                    I::LocalSet(7),
                ]);
                // Independent instance and persistent storage setup, using the
                // contract's public key encodings rather than its balance getter.
                emit(&[
                    I::Call(empty),
                    symbol("Paused"),
                    I::Call(push),
                    I::I64Const(0),
                    I::I64Const(2),
                    I::Call(put),
                    I::Drop,
                ]);
                for i in 0..3 {
                    emit(&[
                        I::Call(empty),
                        symbol("Balance"),
                        I::Call(push),
                        I::LocalGet(i),
                        I::Call(push),
                    ]);
                    if i == 0 {
                        emit(&[I::LocalGet(5)]);
                        if short {
                            emit(&[I::I64Const(256), I::I64Sub]);
                        }
                    } else {
                        emit(&[I::I64Const(11)]);
                    }
                    emit(&[I::I64Const(1), I::Call(put), I::Drop]);
                }
                if short {
                    if name == "reach_short" {
                        emit(&[I::I32Const(0), I::Call(assert)]);
                    }
                    let insufficient = Error::from_contract_error(100);
                    emit(&[
                        I::I64Const(insufficient.to_val().get_payload() as i64),
                        I::Call(expect),
                        I::Drop,
                    ]);
                }
                for (from, to, amount) in [(0, 2, 5), (2, 1, 6), (2, 0, 7)] {
                    emit(&[
                        I::LocalGet(from),
                        I::LocalGet(to),
                        I::LocalGet(amount),
                        I::Call(entries["transfer"]),
                        I::Drop,
                    ]);
                    if short {
                        break;
                    }
                }
                if short || name == "reach_leg" {
                    emit(&[I::I32Const(0), I::Call(assert)]);
                } else {
                    for (account, amount) in [
                        (0, I::LocalGet(7)),
                        (1, I::LocalGet(6)),
                        (2, I::I64Const(11)),
                    ] {
                        emit(&[
                            I::LocalGet(account),
                            I::Call(entries["balance"]),
                            amount,
                            I::I64Eq,
                            I::Call(assert),
                        ]);
                    }
                }
                emit(&[I::End]);
                (name.into(), vec![I64, I64, I64, I32, I32], f)
            })
            .collect()
    })
    .unwrap();
    let opts = ProveOptions {
        timeout_secs: 150,
        ..Default::default()
    };
    prove_harness(&bundle, &["leg", "short"], &opts).unwrap();
    let reach = prove_harness(&bundle, &["reach_leg", "reach_short"], &opts).unwrap_err();
    for rule in ["reach_leg", "reach_short"] {
        assert!(
            reach.contains(&format!(
                "{rule} ({rule}) failed: expected SUCCESS, got FAIL"
            )),
            "{reach}"
        );
    }
}

/// Run the actual caller and two independently deployed token instances in one
/// linked execution. Neither the transfer journal nor a rewritten call site
/// participates in these proofs.
#[test]
#[ignore = "requires Certora Prover and the linked Soroban verifier"]
fn linked_swap() {
    use sha2::{Digest, Sha256};
    use std::fs;

    let prover = soro::certora::find_jar(None)
        .unwrap()
        .canonicalize()
        .unwrap();
    let (digest, name) = include_str!("linked.sha256")
        .trim()
        .split_once("  ")
        .unwrap();
    let linked = prover.with_file_name(name);
    let mut report = serde_json::json!({
        "domain":"distinct deployments; authorized senders; positive u32 offers >= positive u32 dues; unpaused",
        "host":30
    });
    for (jar, digest) in [
        (
            &prover,
            "2e1b48a010798d99f11dce939fec36764588e08b7ba31dadadbc4ee8de71cfe1",
        ),
        (&linked, digest),
    ] {
        let mut h = Sha256::new();
        std::io::copy(&mut fs::File::open(jar).unwrap(), &mut h).unwrap();
        assert_eq!(format!("{:x}", h.finalize()), digest, "{}", jar.display());
        report["tools"][jar.file_name().unwrap().to_str().unwrap()] = digest.into();
    }
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let scratch = Scratch(
        (0..)
            .find_map(|n| {
                let path =
                    std::env::temp_dir().join(format!("soro-linked-{}-{n}", std::process::id()));
                match fs::create_dir(&path) {
                    Ok(()) => Some(path),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => None,
                    Err(e) => panic!("{e}"),
                }
            })
            .unwrap(),
    );
    let root = scratch.0.as_path();
    let swap = include_str!("../../examples/swap/swap.soro");
    let token =
        include_str!("../../examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let compile_swap = |src| {
        Source::new(src, Path::new("examples/swap"))
            .compile()
            .unwrap()
    };
    let release = Source::new(token, Path::new("examples/openzeppelin/fungible_pausable"))
        .compile()
        .unwrap();
    let last = "settle(token_b, b, a, amount_b, min_b_for_a)";
    assert_eq!(swap.matches(last).count(), 1);
    let late = swap.replace(
        last,
        &format!("{last}\n        check amount_a == 0i128 else TooLittleA"),
    );
    let wrong_recipient = swap.replace(last, "settle(token_b, b, b, amount_b, min_b_for_a)");

    // Compile the same token package locally before introducing a credit bug
    // into the second deployment only. Check that relocation is byte-neutral.
    for name in [
        "fungible_mint.soro",
        "fungible_burn.soro",
        "fungible_errors.soro",
    ] {
        fs::copy(
            Path::new("packages/openzeppelin").join(name),
            root.join(name),
        )
        .unwrap();
    }
    let local = token.replace("\"openzeppelin/", "\"./");
    let ledger = include_str!("../../packages/openzeppelin/fungible.soro");
    let compile_token = |module: &str| {
        fs::write(root.join("fungible.soro"), module).unwrap();
        Source::new(&local, root).compile().unwrap()
    };
    assert_eq!(compile_token(ledger), release);
    assert_eq!(ledger.matches("credit(dest, amount)").count(), 1);
    let overcredit =
        compile_token(&ledger.replace("credit(dest, amount)", "credit(dest, amount + 1i128)"));
    // The first transfer on token B debits and credits, then aborts. This
    // exercises both the failing child frame and its caller's prior writes.
    let child = compile_token(&ledger.replace(
        "credit(dest, amount)",
        "credit(dest, amount)\n        check amount == 0i128 else LessThanZero",
    ));
    // Preserve the ordered principals and count. Move the refund request
    // (501) to the preceding payment (4500) on the second deployment.
    let request = "auth from\n        debit(from, amount)";
    let displaced = compile_token(&ledger.replacen(request,
        "if amount != 501i128 { auth from }\n        if amount == 4500i128 { auth from }\n        debit(from, amount)", 1));
    // A refund credits the seller's present zero balance. Skip only that
    // extension, leaving the lifetime established at collection intact.
    let omitted = compile_token(&ledger.replace(
        "credit(dest, amount)",
        "write balances[dest] = add(read balances[dest] ?? 0i128, amount)",
    ));
    let java = || {
        let mut cmd = Command::new("timeout");
        cmd.args(["-k", "5", "90", "java", "-cp"])
            .arg(std::env::join_paths([&prover, &linked]).unwrap());
        cmd
    };
    for tool in ["java", "z3"] {
        let version = Command::new(tool).arg("--version").output().unwrap();
        assert!(version.status.success());
        report["tools"][tool] = String::from_utf8(version.stdout).unwrap().into();
    }
    let controls = java().arg("linked.Controls").output().unwrap();
    assert!(controls.status.success(), "{controls:?}");
    let log = String::from_utf8(controls.stdout).unwrap();
    assert!(log.contains("VERIFIED branch: 3 feasible paths, 3 assertions"));
    report["controls"] = log.into();
    let mut java = java();
    java.arg("tests/certora/LinkedSwap.java");
    let caller = compile_swap(swap);
    let late = compile_swap(&late);
    host_replay(&caller, &release, &late, &child);
    for (name, wasm) in [
        ("swap", caller),
        ("token", release),
        ("late", late),
        ("recipient", compile_swap(&wrong_recipient)),
        ("overcredit", overcredit),
        ("child", child),
        ("displaced", displaced),
        ("omitted", omitted),
    ] {
        let file = root.join(format!("{name}.wasm"));
        println!("{name}: {:x}", Sha256::digest(&wasm));
        report["modules"][name] = format!("{:x}", Sha256::digest(&wasm)).into();
        fs::write(&file, wasm).unwrap();
        java.arg(file);
    }
    let output = java.output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    print!("{stdout}");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut lines = stdout.lines();
    for (rule, assertions) in [("settled", 120), ("short", 64), ("late", 99), ("child", 69)] {
        assert_eq!(
            lines.next().unwrap(),
            format!("VERIFIED {rule}: 1 feasible paths, {assertions} assertions")
        );
        report["results"][rule] = serde_json::json!({"paths":1,"assertions":assertions});
    }
    for (mutant, property) in [
        ("displaced", "transfer auth "),
        ("omitted", "extension "),
        ("caller", "balance 1:"),
        ("callee", "balance 1:"),
    ] {
        let witness = lines
            .next()
            .unwrap()
            .strip_prefix(&format!("REFUTED {mutant}: {property}"))
            .unwrap();
        for i in 0..4 {
            assert!(witness.contains(&format!("((arg{i} #x")));
        }
        report["counterexamples"][mutant] = witness.into();
    }
    assert_eq!(lines.next(), None);
    report["host_replays"] = serde_json::json!(["refund", "exact", "short", "late", "child"]);
    if let Some(path) = std::env::var_os("SORO_LINKED_REPORT") {
        fs::write(path, serde_json::to_vec_pretty(&report).unwrap()).unwrap();
    }
}

#[path = "host_replay.rs"]
mod replay;
use replay::host_replay;
