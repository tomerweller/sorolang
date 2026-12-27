use soroban_env_host::xdr::{
    AccountId, AlphaNum4, AlphaNum12, Asset, AssetCode4, AssetCode12, ClaimableBalanceId,
    ContractId, Hash, Limits, MuxedContract, MuxedEd25519Account, PoolId, PublicKey, ScAddress,
    ScVal, Uint256, WriteXdr,
};
use std::{fs, process::Command};

#[path = "host28/vectors.rs"]
mod vectors;
use vectors::{C, G, M, W};

#[test]
fn muxed_record_crosses_the_abi() {
    let source = format!(
        r#"contract Recipients {{
        struct Recipient {{ to: MuxedAddress }}
        pub fn echo(r: Recipient) -> Recipient {{ return r }}
        pub fn encode(r: Recipient) -> String {{ return strkey(r.to) }}
    }}
    test "muxed recipients" {{
        let r = Recipient(to: muxed_address("{W}"))
        assert encode(Recipient(to: address("{G}"))) == "{G}"
        assert encode(Recipient(to: address("{C}"))) == "{C}"
        assert echo(r) == r
        assert encode(r) == "{W}"
        assert encode(Recipient(to: muxed_address("{M}"))) == "{M}"
    }}"#
    );
    assert_eq!(soro::run_tests(&source).unwrap(), 1);
}

#[test]
fn address_overloads_report_expected_arguments() {
    for (expr, message) in [
        (
            "address(1)",
            "address expects one of MuxedAddress, String, Bytes; got u32",
        ),
        (
            "muxed_address(self, 2u64)",
            "muxed_address expects one argument, got 2",
        ),
        ("strkey()", "strkey expects one argument, got 0"),
        (
            "strkey(false)",
            "strkey expects one of Address, MuxedAddress; got bool",
        ),
    ] {
        let err = soro::compile(&format!(
            "contract Example {{ pub fn f() {{ _ = {expr} }} }}"
        ))
        .unwrap_err();
        assert!(err.contains(message), "{err}");
    }
}

fn contract_strkey(bytes: [u8; 32]) -> String {
    ContractId(Hash(bytes)).to_string()
}

fn account_strkey(bytes: [u8; 32]) -> String {
    AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(bytes))).to_string()
}

fn muxed_account_strkey(bytes: [u8; 32], id: u64) -> String {
    MuxedEd25519Account {
        id,
        ed25519: Uint256(bytes),
    }
    .to_string()
}

fn muxed_contract_strkey(bytes: [u8; 32], id: u64) -> String {
    MuxedContract {
        id,
        contract_id: ContractId(Hash(bytes)),
    }
    .to_string()
}

fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn flip_last_char(s: &str) -> String {
    let mut out = s.to_owned();
    let last = out.pop().unwrap();
    out.push(if last == 'A' { 'B' } else { 'A' });
    out
}

#[test]
fn test_address_account_and_muxed_address_helpers_roundtrip_and_reject_malformed() {
    let mut one = [0u8; 32];
    one[31] = 1;
    let c_one = contract_strkey(one);
    let g_one = account_strkey(one);
    let c = contract_strkey([0x11; 32]);
    let g = account_strkey([0x22; 32]);
    let m = muxed_account_strkey([0x22; 32], 42);
    let w = muxed_contract_strkey([0x11; 32], 99);
    let lp = PoolId(Hash([0x33; 32])).to_string();
    let cb = ClaimableBalanceId::ClaimableBalanceIdTypeV0(Hash([0x44; 32])).to_string();
    let lp_xdr = hex_bytes(
        &ScVal::Address(ScAddress::LiquidityPool(PoolId(Hash([0x33; 32]))))
            .to_xdr(Limits::none())
            .unwrap(),
    );

    let pass = format!(
        r#"contract C {{ pub fn ok() -> bool {{ return true }} }}
        test "valid strkeys and typed bindings" {{
            assert address(1) == address("{c_one}")
            assert account(1) == address("{g_one}")
            assert address(1) != account(1)
            let a1: Address = address("{g}")
            let a2: Address = address("{c}")
            let m1: MuxedAddress = muxed_address("{g}")
            let m2: MuxedAddress = muxed_address("{c}")
            let m3: MuxedAddress = muxed_address("{m}")
            let m4: MuxedAddress = muxed_address("{w}")
            assert a1 == m1
            assert a2 == m2
            assert muxed_address(a1, 42u64) == m3
            assert muxed_address(a2, 99u64) == m4
            assert ok()
        }}"#
    );
    assert_eq!(soro::run_tests(&pass).unwrap(), 1);

    let raw_hex = "01".repeat(32);
    let bad_g = flip_last_char(&g);
    let bad_c = flip_last_char(&c);
    let bad_m = flip_last_char(&m);
    let bad_w = flip_last_char(&w);
    let lower_g = g.to_ascii_lowercase();

    for (stmt, expected) in [
        (
            format!(r#"_ = address("{raw_hex}")"#),
            "invalid Stellar address StrKey",
        ),
        (
            format!(r#"_ = address("{bad_g}")"#),
            "invalid Stellar address StrKey",
        ),
        (
            format!(r#"_ = address("{bad_c}")"#),
            "invalid Stellar address StrKey",
        ),
        (
            format!(r#"_ = address("{lower_g}")"#),
            "invalid Stellar address StrKey",
        ),
        (
            r#"_ = address("")"#.to_owned(),
            "invalid Stellar address StrKey",
        ),
        (format!(r#"_ = address("{m}")"#), "use muxed_address(...)"),
        (format!(r#"_ = address("{w}")"#), "use muxed_address(...)"),
        (
            format!(r#"_ = address("{lp}")"#),
            "unsupported Stellar StrKey",
        ),
        (
            format!(r#"_ = address("{cb}")"#),
            "unsupported Stellar StrKey",
        ),
        (
            format!(r#"_ = muxed_address("{raw_hex}")"#),
            "invalid Stellar muxed address StrKey",
        ),
        (
            format!(r#"_ = muxed_address("{bad_m}")"#),
            "invalid Stellar muxed address StrKey",
        ),
        (
            format!(r#"_ = muxed_address("{bad_w}")"#),
            "invalid Stellar muxed address StrKey",
        ),
        (
            format!(r#"_ = muxed_address("{lp}")"#),
            "unsupported Stellar StrKey",
        ),
        (
            format!(r#"_ = muxed_address("{cb}")"#),
            "unsupported Stellar StrKey",
        ),
        (
            format!(r#"_ = muxed_address(muxed_address("{m}"), 1u64)"#),
            "expects an unmuxed G... account or C... contract address",
        ),
        (
            format!(r#"let a: Address = muxed_address("{m}")"#),
            "expected Address, found MuxedAccount(",
        ),
        (
            format!(r#"let a: Address = muxed_address("{w}")"#),
            "expected Address, found MuxedContract(",
        ),
        (
            format!(r#"let a: Address = env::xdr("{lp_xdr}")"#),
            "expected Address, found LiquidityPool(",
        ),
        (
            format!(r#"let m: MuxedAddress = env::xdr("{lp_xdr}")"#),
            "expected MuxedAddress, found LiquidityPool(",
        ),
    ] {
        let src = format!(
            "contract C {{ pub fn ok() -> bool {{ return true }} }}\ntest \"bad\" {{ {stmt}; assert ok() }}"
        );
        let err = soro::run_tests(&src).unwrap_err();
        assert!(err.contains(expected), "{stmt}: {err}");
    }
}

#[test]
fn muxed_contract_strkey_is_gated_to_protocol_30() {
    let dir = std::env::temp_dir().join(format!("soro-strkey-proto-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let main = dir.join("main.soro");
    let companion = dir.join("main.test.soro");
    fs::write(&main, "contract C { pub fn ok() -> bool { return true } }").unwrap();

    let m = muxed_account_strkey([0x22; 32], 7);
    let w = muxed_contract_strkey([0x11; 32], 7);

    // Protocol 28 accepts M... and muxed_address(account, id) but rejects W... and muxed_address(contract, id).
    fs::write(
        &companion,
        format!(
            "protocol 28\ntest \"muxed account\" {{
                assert muxed_address(\"{m}\") == muxed_address(address(\"{}\"), 7u64)
                assert ok()
            }}",
            account_strkey([0x22; 32])
        ),
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);

    for expr in [
        format!("muxed_address(\"{w}\")"),
        "muxed_address(address(1), 7u64)".to_owned(),
    ] {
        fs::write(
            &companion,
            format!("protocol 28\ntest \"reject w\" {{ _ = {expr}; assert ok() }}"),
        )
        .unwrap();
        let err = soro::run_test_file(&main).unwrap_err();
        assert!(err.contains("requires protocol 30"), "{expr}: {err}");
    }

    // Protocol 30 accepts both forms.
    fs::write(
        &companion,
        format!(
            "protocol 30\ntest \"accept w\" {{
                assert muxed_address(\"{w}\") == muxed_address(address(\"{}\"), 7u64)
                assert ok()
            }}",
            contract_strkey([0x11; 32])
        ),
    )
    .unwrap();
    assert_eq!(soro::run_test_file(&main).unwrap(), 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn contract_only_helpers_reject_accounts_and_muxed_addresses_with_strkey_diagnostics() {
    let contract = "contract C {
        interface Peer { fn ping() }
        pub fn ok() -> bool { return true }
    }";
    let cases = [
        ("account(1)", "found Account(G"),
        ("muxed_address(account(1), 5u64)", "found MuxedAccount(M"),
        ("muxed_address(address(1), 5u64)", "found MuxedContract(W"),
    ];
    for (id_expr, found_fragment) in cases {
        for (stmt, helper_label) in [
            (format!("env::target({id_expr})"), "env::target"),
            (format!("env::init_at({id_expr})"), "env::init_at"),
            (format!(r#"env::deploy({id_expr}, "self")"#), "env::deploy"),
            (
                format!("env::mock({id_expr}, 'ping', [], unit)"),
                "env::mock",
            ),
            (
                format!("env::adversary({id_expr}, 'noop')"),
                "env::adversary",
            ),
            (
                format!("env::invoke_at({id_expr}, 'ping')"),
                "env::invoke_at",
            ),
            (format!("call Peer({id_expr}).ping()"), "call"),
            (
                format!("mock call Peer({id_expr}).ping() => unit"),
                "mock call",
            ),
        ] {
            let src = format!("{contract}\ntest \"misuse\" {{ {stmt}; assert ok() }}");
            let err = soro::run_tests(&src).unwrap_err();
            assert!(
                err.contains(helper_label)
                    && err.contains("requires a contract address (C...)")
                    && err.contains(found_fragment),
                "{stmt}: {err}"
            );
        }
    }
}

#[test]
fn contract_side_strkey_builtins_roundtrip_and_trap_on_malformed() {
    let g = account_strkey([0x22; 32]);
    let c = contract_strkey([0x11; 32]);
    let m = muxed_account_strkey([0x22; 32], 42);
    let w = muxed_contract_strkey([0x11; 32], 99);
    let bad_g = flip_last_char(&g);
    let lp = PoolId(Hash([0x33; 32])).to_string();
    let g_hex = hex_bytes(g.as_bytes());
    let c_hex = hex_bytes(c.as_bytes());
    let m_hex = hex_bytes(m.as_bytes());
    let w_hex = hex_bytes(w.as_bytes());

    let src = format!(
        r#"contract Strkeys {{
            pub view fn parse_addr_str(s: String) -> Address {{ return address(s) }}
            pub view fn parse_addr_bytes(b: Bytes) -> Address {{ return address(b) }}
            pub view fn parse_muxed_str(s: String) -> MuxedAddress {{ return muxed_address(s) }}
            pub view fn parse_muxed_bytes(b: Bytes) -> MuxedAddress {{ return muxed_address(b) }}
            pub view fn widen(a: Address) -> MuxedAddress {{ return muxed_address(a) }}
            pub view fn to_addr_strkey(a: Address) -> String {{ return strkey(a) }}
            pub view fn to_muxed_strkey(m: MuxedAddress) -> String {{ return strkey(m) }}
            pub view fn base_of(m: MuxedAddress) -> Address {{ return address(m) }}
            pub view fn id_of(m: MuxedAddress) -> u64? {{ return muxed_id(m) }}
        }}
        test "contract strkey roundtrips" {{
            let g = address("{g}")
            let c = address("{c}")
            let m = muxed_address("{m}")
            let w = muxed_address("{w}")

            assert parse_addr_str("{g}") == g
            assert parse_addr_str("{c}") == c
            assert parse_addr_bytes(hex("{g_hex}")) == g
            assert parse_addr_bytes(hex("{c_hex}")) == c

            assert parse_muxed_str("{g}") == g
            assert parse_muxed_str("{c}") == c
            assert parse_muxed_str("{m}") == m
            assert parse_muxed_str("{w}") == w
            assert parse_muxed_bytes(hex("{m_hex}")) == m
            assert parse_muxed_bytes(hex("{w_hex}")) == w

            assert widen(g) == g
            assert widen(c) == c

            assert to_addr_strkey(g) == "{g}"
            assert to_addr_strkey(c) == "{c}"
            assert to_muxed_strkey(g) == "{g}"
            assert to_muxed_strkey(c) == "{c}"
            assert to_muxed_strkey(m) == "{m}"
            assert to_muxed_strkey(w) == "{w}"

            assert base_of(m) == g
            assert id_of(m) == 42u64
            assert base_of(w) == c
            assert id_of(w) == 99u64
            assert id_of(g) == unit
            assert id_of(c) == unit

            _ = fails(parse_addr_str("{bad_g}"))
            _ = fails(parse_addr_str("{m}"))
            _ = fails(parse_addr_str("{w}"))
            _ = fails(parse_addr_str("not-a-strkey"))
            _ = fails(parse_addr_bytes(hex("deadbeef")))
            _ = fails(parse_muxed_str("{bad_g}"))
            _ = fails(parse_muxed_str("{lp}"))
            _ = fails(parse_muxed_bytes(hex("deadbeef")))
        }}"#
    );
    assert_eq!(soro::run_tests(&src).unwrap(), 1);
    soro::compile_for_protocol(&src, 28).unwrap();
    soro::compile_for_protocol(&src, 30).unwrap();
}

#[test]
fn readable_strkey_diagnostics_and_replays_for_assertions_mocks_and_differential() {
    let g = account_strkey([0x22; 32]);
    let c = contract_strkey([0x11; 32]);
    let m = muxed_account_strkey([0x22; 32], 42);
    let w = muxed_contract_strkey([0x11; 32], 99);

    // Recursive StrKey formatting in assertion failures (composites).
    let assert_src = format!(
        r#"contract C {{ pub fn ok() -> bool {{ return true }} }}
        test "composite assert" {{
            assert ['who': [address("{g}"), muxed_address("{m}"), muxed_address("{w}")]]
                == ['who': [address("{c}")]]
        }}"#
    );
    let err = soro::run_tests(&assert_src).unwrap_err();
    assert!(err.contains(&format!("Account({g})")), "{err}");
    assert!(err.contains(&format!("MuxedAccount({m})")), "{err}");
    assert!(err.contains(&format!("MuxedContract({w})")), "{err}");
    assert!(err.contains(&format!("Contract({c})")), "{err}");

    // Readable StrKey in unexpected mock call diagnostics.
    let mock_src = format!(
        r#"contract Caller {{
            interface Peer {{ fn notify(who: Address) }}
            pub fn run(peer: Address, who: Address) {{ call Peer(peer).notify(who) }}
        }}
        test "mock diag" {{
            let peer = address(1)
            mock(peer, 'other', [], unit)
            run(peer, address("{g}"))
            assert true
        }}"#
    );
    let err = soro::run_tests(&mock_src).unwrap_err();
    assert!(err.contains("unexpected mock call"), "{err}");
    assert!(err.contains(&format!("Account({g})")), "{err}");

    // Readable StrKey in differential mismatch diagnostic and counterexample replay.
    let dir = std::env::temp_dir().join(format!("soro-strkey-diff-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let candidate = r#"contract Example {
        pub fn target(x: MuxedAddress) -> MuxedAddress { return x }
    }"#;
    let reference = format!(
        r#"contract Example {{
            pub fn target(x: MuxedAddress) -> MuxedAddress {{ return muxed_address("{g}") }}
        }}"#
    );
    fs::write(dir.join("main.soro"), candidate).unwrap();
    fs::write(
        dir.join("reference.wasm"),
        soro::compile(&reference).unwrap(),
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_soro"))
        .current_dir(&dir)
        .args(["verify", "--quick", "--reference", "reference.wasm"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let report: serde_json::Value = serde_json::from_slice(
        &fs::read(dir.join("target/verification/Example/report.json")).unwrap(),
    )
    .unwrap();
    let msg = report["errors"][0].as_str().unwrap();
    assert!(msg.contains(&format!("Account({g})")), "{msg}");
    let replay =
        fs::read_to_string(dir.join("target/verification/Example/counterexample.test.soro"))
            .unwrap();
    assert!(
        replay.contains(&format!("env::address(\"{g}\")")),
        "{replay}"
    );
    assert!(
        soro::run_tests(&format!("{candidate}\n{replay}")).is_err(),
        "{replay}"
    );
    assert_eq!(
        soro::run_tests(&format!("{reference}\n{replay}")).unwrap(),
        1
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn token_event_observation_accepts_muxed_contract_transfers() {
    let token = include_str!("../examples/openzeppelin/fungible_pausable/fungible_pausable.soro");
    let test = r#"
    test "muxed contract and account token transfers" {
        let owner = account(1)
        let contract_recipient = address(2)
        let account_recipient = account(2)
        let muxed_c = muxed_address(contract_recipient, 77u64)
        let muxed_g = muxed_address(account_recipient, 88u64)
        init("Token", "TOK", owner, 1000i128)
        mock auth
        transfer(owner, muxed_c, 25i128)
        assert balance(contract_recipient) == 25i128
        transfer(owner, muxed_g, 10i128)
        assert balance(account_recipient) == 10i128
        transfer(owner, account_recipient, 5i128)
        assert balance(account_recipient) == 15i128
    }"#;
    assert_eq!(soro::run_tests(&format!("{token}\n{test}")).unwrap(), 1);
}

#[test]
fn asset_helper_matches_xdr_and_validates_code_and_issuer() {
    let issuer4_id = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([0x55; 32])));
    let issuer12_id = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([0x66; 32])));
    let issuer = issuer4_id.to_string();
    let issuer12 = issuer12_id.to_string();
    let asset4 = Asset::CreditAlphanum4(AlphaNum4 {
        asset_code: AssetCode4(*b"aaa\0"),
        issuer: issuer4_id,
    });
    let asset12 = Asset::CreditAlphanum12(AlphaNum12 {
        asset_code: AssetCode12(*b"LONGASSET123"),
        issuer: issuer12_id,
    });
    let xdr4 = hex_bytes(&asset4.to_xdr(Limits::none()).unwrap());
    let xdr12 = hex_bytes(&asset12.to_xdr(Limits::none()).unwrap());

    let src = format!(
        r#"contract C {{ pub fn ok() -> bool {{ return true }} }}
        test "credit assets match xdr" {{
            let a = asset("aaa", "{issuer}", 7)
            let b = asset("LONGASSET123", "{issuer12}")
            reset()
            assert a == asset(hex("{xdr4}"), 7)
            assert b == asset(hex("{xdr12}"))
            assert ok()
        }}"#
    );
    assert_eq!(soro::run_tests(&src).unwrap(), 1);

    let contract_id = contract_strkey([0x11; 32]);
    let bad_issuer = flip_last_char(&issuer);
    for (expr, expected) in [
        (format!(r#"asset("", "{issuer}")"#), "invalid asset code"),
        (
            format!(r#"asset("ABCDEFGHIJKLM", "{issuer}")"#),
            "invalid asset code",
        ),
        (
            format!(r#"asset("US-DC", "{issuer}")"#),
            "invalid asset code",
        ),
        (
            format!(r#"asset("aaa", "{contract_id}")"#),
            "invalid asset issuer StrKey",
        ),
        (
            format!(r#"asset("aaa", "{bad_issuer}")"#),
            "invalid asset issuer StrKey",
        ),
        (
            format!(r#"asset("aaa", "{issuer}", 1, 2)"#),
            "expected issuer flags",
        ),
    ] {
        let src = format!(
            "contract C {{ pub fn ok() -> bool {{ return true }} }}\ntest \"bad asset\" {{ _ = {expr}; assert ok() }}"
        );
        let err = soro::run_tests(&src).unwrap_err();
        assert!(err.contains(expected), "{expr}: {err}");
    }
}
