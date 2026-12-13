//! Optional executable parity. Run with Lean 4.36 on PATH and --ignored.
use soroban_sdk::{
    Address, Env, IntoVal, Symbol,
    testutils::{Address as _, Events as _},
    token,
};
use std::{
    io::Write,
    process::{Command, Stdio},
};

fn compare(src: &str, vector: &str, observed: &[i128]) {
    let mut model = soro::emit_lean(src).unwrap();
    model += "\n";
    model += vector;
    let mut lean = Command::new("lean")
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    lean.stdin
        .take()
        .unwrap()
        .write_all(model.as_bytes())
        .unwrap();
    let out = lean.wait_with_output().unwrap();
    let actual = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{actual}");
    assert_eq!(actual.trim(), format!("{observed:?}"));
}

#[test]
#[ignore = "requires Lean 4"]
fn tallies() {
    let src = include_str!("../examples/tallies.soro");
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let id = e.register(soro::compile(src).unwrap().as_slice(), ());
    let inc =
        |v: u32| e.invoke_contract::<u32>(&id, &Symbol::new(&e, "increment"), (&a, v).into_val(&e));
    let first = inc(2);
    let first_auth = e.auths().len();
    let second = inc(40);
    let auth = first_auth + e.auths().len();
    let rejected = e
        .try_invoke_contract::<u32, soroban_sdk::Error>(
            &id,
            &Symbol::new(&e, "increment"),
            (&a, u32::MAX).into_val(&e),
        )
        .is_err();
    compare(
        src,
        r#"
def trace : SoroM (List Int) := do
  let x ← entry_increment "a" 2
  let y ← entry_increment "a" 40
  let fail := match (entry_increment "a" 4294967295).run (← get) with
    | .error .arithmetic => 1
    | _ => 0
  return [x,y,(← get).auth.length,fail]
#eval match trace.run {allowed := ["a"]} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[first.into(), second.into(), auth as i128, rejected as i128],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn swap() {
    let src = include_str!("../examples/swap.soro");
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let b = Address::generate(&e);
    let x = e.register_stellar_asset_contract_v2(a.clone()).address();
    let y = e.register_stellar_asset_contract_v2(b.clone()).address();
    let tx = token::StellarAssetClient::new(&e, &x);
    let ty = token::StellarAssetClient::new(&e, &y);
    tx.mint(&a, &1000);
    ty.mint(&b, &5000);
    let id = e.register(soro::compile(src).unwrap().as_slice(), ());
    e.invoke_contract::<()>(
        &id,
        &Symbol::new(&e, "swap"),
        (&a, &b, &x, &y, 1000i128, 4500i128, 5000i128, 950i128).into_val(&e),
    );
    let roots = e.auths().len() as i128;
    let transfers = e.events().all().events().len() as i128;
    compare(
        src,
        r#"
def initial : State := {
  allowed := ["a","b"]
  funds := fun t u => if t == "x" && u == "a" then 1000 else if t == "y" && u == "b" then 5000 else 0
}
#eval match (entry_swap "a" "b" "x" "y" 1000 4500 5000 950).run initial with
  | .ok (_,s) => ([s.auth.length, s.transfers.length, s.funds "x" "a", s.funds "x" "b", s.funds "y" "a", s.funds "y" "b"] : List Int)
  | _ => []
"#,
        &[
            roots,
            transfers,
            tx.balance(&a),
            tx.balance(&b),
            ty.balance(&a),
            ty.balance(&b),
        ],
    );
}

#[test]
#[ignore = "requires Lean 4"]
fn harbor() {
    let src = include_str!("../examples/harbor.soro");
    let e = Env::default();
    e.mock_all_auths();
    let a = Address::generate(&e);
    let b = Address::generate(&e);
    let id = e.register(soro::compile(src).unwrap().as_slice(), (&a, 1000i128));
    let tok = token::TokenClient::new(&e, &id);
    e.invoke_contract::<()>(&id, &Symbol::new(&e, "pause"), soroban_sdk::vec![&e]);
    tok.approve(&a, &b, &100, &1000);
    let rejected = tok.try_transfer_from(&b, &a, &b, &5).is_err();
    e.invoke_contract::<()>(&id, &Symbol::new(&e, "unpause"), soroban_sdk::vec![&e]);
    tok.transfer_from(&b, &a, &b, &5);
    compare(
        src,
        r#"
def trace : SoroM (List Int) := do
  entry___constructor "a" 1000
  entry_pause
  entry_approve "a" "b" 100 1000
  let denied := match (entry_transfer_from "b" "a" "b" 5).run (← get) with
    | .error (.contract .err_Paused) => 1
    | _ => 0
  entry_unpause
  entry_transfer_from "b" "a" "b" 5
  return [denied,← entry_balance "a",← entry_balance "b",← entry_allowance "a" "b"]
#eval match trace.run {allowed := ["a","b"]} with
  | .ok (xs,_) => xs
  | _ => []
"#,
        &[
            rejected as i128,
            tok.balance(&a),
            tok.balance(&b),
            tok.allowance(&a, &b),
        ],
    );
}
