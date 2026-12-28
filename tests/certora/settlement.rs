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
