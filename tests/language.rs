use soroban_env_host::{AddressObject, Env, EnvBase, Host, HostError, Symbol, TryFromVal, Val};

struct Contract(Host, AddressObject);
impl Contract {
    fn new(src: &str) -> Self {
        let host = Host::test_host_with_recording_footprint();
        let wasm = soro::compile(src).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let id = host.register_test_contract_wasm(&wasm);
        Self(host, id)
    }
    fn call(&self, name: &str, args: &[Val]) -> Result<Val, HostError> {
        self.0.call(
            self.1,
            Symbol::try_from_val(&self.0, &name).unwrap(),
            self.0.vec_new_from_slice(args)?,
        )
    }
    fn number(&self, name: &str, args: &[Val]) -> u32 {
        u32::try_from_val(&self.0, &self.call(name, args).unwrap()).unwrap()
    }
}

#[test]
fn inferred_tuple_arity_matches_declared_tuples() {
    let c = Contract::new(
        "contract Tuples {
            pub fn read() -> u32 {
                let first = (3,)
                let last = (1,2,3,4,5,6,7,8,9,10,11,12)
                return first[0] + last[11]
            }
        }",
    );
    assert_eq!(c.number("read", &[]), 15);
    assert!(soro::compile("contract C { pub fn f() { let x = () } }").is_err());
    let src = "contract C { pub fn f() { let x = (1,2,3,4,5,6,7,8,9,10,11,12,13) } }";
    assert!(
        soro::compile(src)
            .unwrap_err()
            .contains("tuple requires 1 to 12 elements")
    );
}

#[test]
fn numeric_storage_keys_are_bare_u32s() {
    let c = Contract::new(
        "contract Keys {
            persistent number: u32 key 4294967295
            persistent text: u32 key '4294967295'
            pub fn save() -> u32 {
                write number = 7
                write text = 8
                return read number else trap
            }
        }",
    );
    assert_eq!(c.number("save", &[]), 7);
    use soroban_env_host::xdr::{LedgerKey, ScVal};
    assert!(
        c.0.get_stored_entries()
            .unwrap()
            .iter()
            .any(|(key, entry)| {
                matches!(&**key, LedgerKey::ContractData(k) if k.key == ScVal::U32(u32::MAX))
                    && entry.is_some()
            })
    );
    for fields in [
        "instance a: u32 key 4294967296",
        "instance a: u32 key ':invalid'",
        "persistent a[id: u32]: u32 key 1",
        "instance a: u32 key 1 instance b: u32 key 01",
        "persistent a[timestamp: u64]: u32 key timestamp persistent b[timestamp: u64]: u32 key timestamp",
        "persistent a[id: u32]: u32 key id",
        "persistent a[user: Address, time: u64]: u32 key [user]",
        "temporary a[timestamp: u64]: u32 key \"feed\"",
    ] {
        assert!(soro::compile(&format!("contract Keys {{ {fields} pub fn run() {{}} }}")).is_err());
    }
}

#[test]
fn storage_keys_reserve_names_per_class_across_declarations_and_fixtures() {
    for (first, second) in [
        ("a: u32", "b: u32 key 'a'"),
        ("a: u32", "b[n: u32]: u32 key ['a', n]"),
        ("a[n: u32]: u32 key ['K', n]", "b: u32 key 'K'"),
        (
            "a[n: u32]: u32 key ['K', n]",
            "b[x: Address]: u32 key ['K', x]",
        ),
        ("a[x: Address]: u32 key [x]", "b[y: Address]: u32 key [y]"),
        ("a[x: u128]: u32 key x", "b[y: u128]: u32 key y"),
        ("a: u32 key 007", "b: u32 key 7"),
    ] {
        let contract = format!("contract C {{ persistent {first} pub fn f() {{}}");
        let source = format!("{contract} persistent {second} }}");
        assert!(
            soro::compile(&source)
                .unwrap_err()
                .contains("duplicate storage name or key"),
            "{source}"
        );
        let suite = format!("{contract} }} fixture extra {{ persistent {second} }}");
        assert!(
            soro::run_tests(&suite)
                .unwrap_err()
                .contains("duplicate storage name or key in fixture"),
            "{suite}"
        );
        soro::compile(&format!("{contract} temporary {second} }}")).unwrap();
    }
}

#[test]
fn storage_helpers_and_wasm_agree_on_distinct_ledger_keys() {
    let suite = r#"contract Keys {
        persistent shared: u32
        temporary short: u32 key 'shared'
        instance local: u32 key 'shared'
        persistent wrapped: u32 key ['shared']
        persistent text: u32 key "!Address\n\""
        persistent number: u32 key 007
        persistent owner[x: Address]: u32 key x
        persistent account[x: Address]: u32 key [x]
        persistent timestamp[t: u64]: u32 key t
        persistent amount[n: u128]: u32 key n
        persistent grant[x: Address, n: u32]: u32 key ['Grant', x, n]
        pub fn update(a: Address) -> u32 {
            write wrapped = 4
            write text = 5
            write number = 6
            write owner[a] = 7
            write account[a] = 8
            write timestamp[7u64] = 9
            write amount[7u128] = 10
            write grant[a, 7] = 11
            return (read shared else trap) * 100 + (read short else trap) * 10 + (read local else trap)
        }
    }
    test "keys" {
        init()
        let user = address(1)
        setup shared = 1
        setup short = 2
        setup local = 3
        assert update(user) == 123
        assert inspect(wrapped) == 4 && env::read('Persistent', ['shared']) == 4
        assert inspect(text) == 5 && env::read('Persistent', "!Address\n\"") == 5
        assert inspect(number) == 6 && env::read('Persistent', 7) == 6
        assert owner[user] == 7 && env::read('Persistent', user) == 7
        assert account[user] == 8 && env::read('Persistent', [user]) == 8
        assert timestamp[7u64] == 9 && env::read('Persistent', 7u64) == 9
        assert amount[7u128] == 10 && env::read('Persistent', 7u128) == 10
        assert grant[user, 7] == 11 && env::read('Persistent', ['Grant', user, 7]) == 11
    }"#;
    assert_eq!(soro::run_tests(suite).unwrap(), 1);
    let lock = |text: &str| {
        soro::Source::new(text, std::path::Path::new("."))
            .guarantees()
            .unwrap()
            .render_lock()
    };
    let original = lock(suite);
    assert_eq!(original, lock(&suite.replace("key 007", "key 7")));
    for (from, to) in [
        ("key 007", "key 008"),
        (r#"key "!Address\n\"""#, r#"key "!Address""#),
        ("key ['shared']", "key ['other']"),
        ("key [x]", "key ['Account', x]"),
        ("key x", "key ['Owner', x]"),
        ("key t", "key ['Time', t]"),
        ("key n", "key ['Amount', n]"),
        ("persistent number", "temporary number"),
    ] {
        assert_ne!(original, lock(&suite.replace(from, to)), "{to}");
    }
}

#[test]
fn logical_shifts_cross_limbs_and_trap_on_overshift() {
    let c = Contract::new(
        r#"contract Shift {
        pub view fn roundtrip(n: u32) -> u32 {
            let one = from_be(bytes(hex("0000000000000000000000000000000000000000000000000000000000000001")))
            return to_be(shr256(shl256(one,n),n))[31]
        }
    }"#,
    );
    for n in [0u32, 63, 64, 127, 128, 255] {
        assert_eq!(c.number("roundtrip", &[n.into()]), 1);
    }
    assert!(c.call("roundtrip", &[256u32.into()]).is_err());
}

#[test]
fn sdk_storage_key_shapes() {
    use soroban_env_host::xdr::{LedgerKey, ScVal};
    let c = Contract::new(
        r#"contract Keys {
        persistent text: u32 key "feed"
        persistent symbol: u32 key 'feed'
        persistent prices[timestamp: u64]: u32 key timestamp
        persistent by_user[account: Address]: u32 key account
        persistent wrapped[account: Address]: u32 key [account]
        persistent amounts[owner: Address, id: u32]: u32 key ['Grant', owner, id]
        persistent counter: u32
        pub fn save() {
            write text = 1
            write symbol = 2
            write prices[123u64] = 3
            write by_user[self] = 4
            write wrapped[self] = 5
            write amounts[self, 7] = 6
            write counter = 7
        }
    }"#,
    );
    c.call("save", &[]).unwrap();
    let mut shapes = [false; 7];
    for (key, value) in c.0.get_stored_entries().unwrap() {
        if let LedgerKey::ContractData(k) = &*key
            && value.is_some()
        {
            match &k.key {
                ScVal::String(s) if s.to_string() == "feed" => shapes[0] = true,
                ScVal::Symbol(s) if s.to_string() == "feed" => shapes[1] = true,
                ScVal::U64(123) => shapes[2] = true,
                ScVal::Address(_) => shapes[3] = true,
                ScVal::Vec(Some(v)) if matches!(v.as_slice(), [ScVal::Address(_)]) => {
                    shapes[4] = true
                }
                ScVal::Vec(Some(v)) if matches!(v.as_slice(), [ScVal::Symbol(tag), ScVal::Address(_), ScVal::U32(7)] if tag.to_string() == "Grant") => {
                    shapes[5] = true
                }
                ScVal::Symbol(s) if s.to_string() == "counter" => shapes[6] = true,
                _ => {}
            }
        }
    }
    assert_eq!(shapes, [true; 7]);
}

#[test]
fn byte_folds_preserve_outer_buffers_and_affine_negation_checks_y() {
    let c = Contract::new(
        r#"contract BytesProbe {
        view fn sum(n:u32, byte:u32, i:u32) -> u32 { return n + byte }
        view fn step(n:u32, byte:u32, i:u32) -> u32 {
            return n + byte + fold(bytes("ab"), 0, sum)
        }
        pub view fn nested(data:Bytes) -> u32 { return fold(data, 0, step) }
        pub view fn negate(point:Bytes64) -> Bytes64 { return g1_neg(point) }
    }"#,
    );
    let input = (0..=255).chain([17]).collect::<Vec<u8>>();
    let bytes = |data: &[u8]| Val::from(c.0.bytes_new_from_slice(data).unwrap());
    assert_eq!(
        c.number("nested", &[bytes(&input)]),
        input.iter().map(|b| u32::from(*b) + 195).sum::<u32>()
    );
    let mut point = [0u8; 64];
    let neg = |p: &[u8; 64]| {
        let value = c.call("negate", &[bytes(p)])?;
        let mut result = [0u8; 64];
        c.0.bytes_copy_to_slice(value.try_into().unwrap(), 0.into(), &mut result)?;
        Ok::<_, HostError>(result)
    };
    assert_eq!(neg(&point).unwrap(), point);
    point[63] = 1;
    let mut inverse = neg(&point).unwrap();
    assert_eq!(neg(&inverse).unwrap(), point);
    inverse[63] += 1; // y = p, not a canonical coordinate.
    assert!(neg(&inverse).is_err());
    inverse[63] += 1;
    assert!(neg(&inverse).is_err());
}

#[test]
fn full_width_products_match_an_independent_i256_oracle() {
    use soroban_env_common::I256;
    let src = "contract Products {
        pub fn div(x:i128,y:i128,d:i128)->i128 { return mul_div(x,y,d) }
        pub fn rem(x:i128,y:i128,d:i128)->i128 { return mul_rem(x,y,d) }
    }";
    let mut seed = 17u128;
    let mut sample = || {
        seed = seed
            .wrapping_mul(0x2360ed051fc65da44385df649fccf645)
            .wrapping_add(1);
        seed as i128
    };
    for shift in [0, 32, 64, 96, 126] {
        for _ in 0..8 {
            let c = Contract::new(src);
            for _ in 0..8 {
                let (x, y, d) = (sample(), sample(), (sample() >> shift) | 1);
                let product = I256::new(x) * I256::new(y);
                let args = [x, y, d].map(|n| Val::try_from_val(&c.0, &n).unwrap());
                for (name, value) in [
                    ("div", product / I256::new(d)),
                    ("rem", product.rem_euclid(I256::new(d))),
                ] {
                    let result = c
                        .call(name, &args)
                        .ok()
                        .map(|v| i128::try_from_val(&c.0, &v).unwrap());
                    assert_eq!(result, i128::try_from(value).ok(), "{name}({x},{y},{d})");
                }
            }
        }
    }
}

#[test]
fn fixed_point_products_use_both_halves_before_narrowing() {
    let src = "contract C {
        pub fn div(x:i128,y:i128,d:i128)->i128 { return mul_div(x,y,d) }
        pub fn rem(x:i128,y:i128,d:i128)->i128 { return mul_rem(x,y,d) }
    }";
    let (min, max) = (i128::MIN, i128::MAX);
    for (x, y, d, quotient, remainder) in [
        // The leading-digit estimate is 2^32 - 6, requiring all four
        // corrections. The large operand forces the full product path.
        ((1 << 64) - 1, 1, (1 << 32) + 2, Some((1 << 32) - 2), 3),
        // Immediate operands with a quotient just outside 55 bits, and
        // one whose unsigned 64-bit product has its sign bit set.
        (1 << 30, 1 << 25, 1, Some(1 << 55), 0),
        (
            (1 << 32) - 1,
            (1 << 32) - 1,
            1,
            Some((1 << 64) - (1 << 33) + 1),
            0,
        ),
        (min, min, min, Some(min), 0),
        (min, min, max, None, 1),
        (max, max, min, Some(1 - max), 1),
        (min, max, -max, None, 0),
        (min, max, max, Some(min), 0),
        (-max, max, min, Some(max - 1), max),
        (max, max, 2, None, 1),
    ] {
        let c = Contract::new(src);
        let args = [x, y, d].map(|n| Val::try_from_val(&c.0, &n).unwrap());
        for (name, expected) in [("div", quotient), ("rem", Some(remainder))] {
            let result = c
                .call(name, &args)
                .ok()
                .map(|v| i128::try_from_val(&c.0, &v).unwrap());
            assert_eq!(result, expected, "{name}({x},{y},{d})");
        }
    }
}

#[test]
fn shared_fixed_point_helpers_preserve_wide_products_and_signs() {
    // Exercise the same shared helpers as arithmetic-heavy contracts.
    let mut src = String::from("contract Math {");
    for i in 0..8 {
        for (name, expr) in [
            ("div", "mul_div(x,y,d)"),
            ("rem", "mul_rem(x,y,d)"),
            ("mul", "x*y"),
            ("add", "x+y"),
            ("sub", "x-y"),
            ("quot", "x/y"),
        ] {
            src.push_str(&format!(
                "pub fn {name}{i}(x:i128,y:i128,d:i128) -> i128 {{ return {expr} }}"
            ));
        }
    }
    src.push('}');
    let max = (1_i128 << 55) - 1;
    let edges = [
        (max, max, max - 1),
        (max, max, 1),
        (max, 513, 512),
        (max, 512, 1),
        (1 << 32, 1 << 31, 1),
        (max + 1, max, 7),
        (-max - 1, -1, 2),
        (-103, 7, 3),
        (103, -7, -3),
        (0, 0, 0),
        (i128::MAX, 1, 1),
        (i128::MIN, -1, 2),
    ];
    // Vary chunk widths and include products whose high bits would be
    // discarded by an unchecked i64 multiply. These all fit the i128 oracle.
    let mut seed = 17_u64;
    let mut sample = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        i128::from(seed >> 9)
    };
    let generated = (0..128).map(|i| (sample(), sample() >> (i % 48), sample() >> (i % 54)));
    let mut c = Contract::new(&src);
    for (i, (x, y, d)) in edges.into_iter().chain(generated).enumerate() {
        if i != 0 && i % 8 == 0 {
            c = Contract::new(&src);
        }
        let args = [x, y, d].map(|n| Val::try_from_val(&c.0, &n).unwrap());
        let product = x.checked_mul(y);
        for (name, expected) in [
            ("mul0", product),
            ("add0", x.checked_add(y)),
            ("sub0", x.checked_sub(y)),
            ("quot0", x.checked_div(y)),
            (
                "div0",
                match product {
                    Some(v) => v.checked_div(d),
                    None => {
                        assert_eq!((x, y, d), (i128::MIN, -1, 2));
                        Some(1 << 126)
                    }
                },
            ),
            ("rem0", product.map_or(Some(0), |v| v.checked_rem_euclid(d))),
        ] {
            let result = c
                .call(name, &args)
                .ok()
                .map(|v| i128::try_from_val(&c.0, &v).unwrap());
            assert_eq!(result, expected, "{name}({x},{y},{d})");
        }
    }
}

#[test]
fn webauthn_only_accepts_unique_top_level_client_fields() {
    let src =
        include_str!("../examples/openzeppelin/multisig_smart_account/webauthn_verifier.soro")
            .replace(
                "    use \"openzeppelin/webauthn_verifier\"",
                include_str!("../packages/openzeppelin/webauthn_verifier.soro"),
            )
            .replace("view fn verify_client(", "pub view fn verify_client(");
    let challenge = "A".repeat(43);
    let fields = format!(r#""type":"webauthn.get","challenge":"{challenge}""#);
    let verify = |json: String| {
        let c = Contract::new(&src);
        let data = c.0.bytes_new_from_slice(json.as_bytes()).unwrap();
        let payload = c.0.bytes_new_from_slice(&[0; 32]).unwrap();
        c.call("verify_client", &[data.into(), payload.into()])
    };
    verify(format!(
        r#"{{"ext":[{{"type":"nested"}},null,-1.2e+3,true,"a\"b"],{fields}}}"#
    ))
    .unwrap();
    for invalid in [
        format!(r#"{{"nested":{{{fields}}}}}"#),
        format!(r#"{{{fields},"challenge":"{challenge}"}}"#),
        format!(r#"{{{fields},"type":"webauthn.get"}}"#),
        format!(r#"{{{fields},"ext":[1,]}}"#),
        format!(r#"{{{fields},"ext":01}}"#),
        format!(r#"{{{fields}}}{{}}"#),
        format!(r#"{{{fields}"#),
    ] {
        let err = verify(invalid.clone()).unwrap_err();
        assert_eq!(
            err.error,
            soroban_env_host::Error::from_contract_error(3112),
            "{invalid}"
        );
    }
}

#[test]
fn nested_map_read_rejects_wrong_leaf_type() {
    let c = Contract::new(
        "contract Nested {
            pub fn read(rows: [[bool: u32]]) -> u32 {
                return rows[0][true] ?? 7
            }
        }",
    );
    let rows = |value: Val| {
        let row =
            c.0.map_put(c.0.map_new().unwrap(), true.into(), value)
                .unwrap();
        c.0.vec_new_from_slice(&[row.into()]).unwrap().into()
    };
    assert_eq!(c.number("read", &[rows(42u32.into())]), 42);
    assert!(c.call("read", &[rows(false.into())]).is_err());
}

#[test]
fn map_lookups_validate_host_values_and_static_types() {
    let src = "contract C {
        pub fn read(m: [bool: u32]) -> u32 { return m[true] ?? 7 }
        pub fn deleted(m: [bool: u32]) -> u32 { return erase(m, true)[true] ?? 7 }
    }";
    let c = Contract::new(src);
    let empty = c.0.map_new().unwrap();
    assert_eq!(c.number("read", &[empty.into()]), 7);
    let valid = c.0.map_put(empty, true.into(), 42u32.into()).unwrap();
    assert_eq!(c.number("read", &[valid.into()]), 42);
    assert_eq!(c.number("deleted", &[valid.into()]), 7);
    assert!(c.call("deleted", &[empty.into()]).is_err());
    let malformed = c.0.map_put(empty, true.into(), false.into()).unwrap();
    assert!(c.call("read", &[malformed.into()]).is_err());
    for invalid in [
        src.replace("[true] ?? 7", "[1] ?? 7"),
        src.replace("erase(m, true)", "erase(m, 1)"),
        src.replace("[true] ?? 7", "[true] ?? false"),
        src.replace("bool: u32", "Unknown: u32"),
    ] {
        assert!(soro::compile(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn tuple_projection_checks_host_shape_and_generic_decode() {
    let src = "contract C {
        pub view fn read(t: (bool, u32)) -> u32 { return t[1] }
        pub view fn nested(ts: [(bool, u32)]) -> u32 { return ts[0][1] }
        pub view fn raw(v: Any) -> u32 {
            return (v as [u32])[0]
        }
    }";
    let c = Contract::new(src);
    let vector = |xs: &[Val]| Val::from(c.0.vec_new_from_slice(xs).unwrap());
    assert_eq!(c.number("read", &[vector(&[true.into(), 7u32.into()])]), 7);
    assert_eq!(c.number("raw", &[vector(&[9u32.into()])]), 9);
    assert!(
        c.call("read", &[vector(&[1u32.into(), 7u32.into()])])
            .is_err()
    );
    assert!(c.call("read", &[vector(&[true.into()])]).is_err());
    let valid = vector(&[true.into(), 7u32.into()]);
    let malformed = vector(&[1u32.into(), 7u32.into()]);
    assert_eq!(c.number("nested", &[vector(&[valid])]), 7);
    assert!(c.call("nested", &[vector(&[malformed])]).is_err());
    assert!(c.call("raw", &[vector(&[false.into()])]).is_err());
    assert!(soro::compile(&src.replace("t[1]", "t[2]")).is_err());
}

#[test]
fn conditional_statements_scope_bindings_and_check_both_branches() {
    let src = "contract C {
        instance x: u32
        pub fn choose(b: bool) -> u32 {
            if b { let n = 7; write x = n } else { let n = 3; if !b { write x = n } }
            return read x ?? 0
        }
    }";
    let c = Contract::new(src);
    assert_eq!(c.number("choose", &[true.into()]), 7);
    assert_eq!(c.number("choose", &[false.into()]), 3);
    assert!(soro::compile(&src.replace("read x ?? 0", "n")).is_err());
    assert!(soro::compile(&src.replace("pub fn", "pub view fn")).is_err());
    assert!(soro::compile(&src.replace("let n = 3", "let n = false")).is_err());
}

#[test]
fn nested_returns_require_all_paths_and_stop_at_the_join() {
    let src = "contract C {
        pub fn choose(n: u32) -> u32 {
            if n == 0 { return 10 }
            else if n == 1 { let v = 11; return v }
            else { let v = 12; return v }
        }
    }";
    let c = Contract::new(src);
    for n in 0..=2u32 {
        assert_eq!(c.number("choose", &[n.into()]), 10 + n);
    }
    for (body, expected) in [
        ("", "missing return"),
        ("else {}", "missing return"),
        ("else { return v }", "unknown value `v`"),
        ("else { return 12 }; return 13", "unreachable statement"),
    ] {
        let error = soro::compile(&src.replace("else { let v = 12; return v }", body)).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
}

#[test]
fn local_records_cannot_escape_through_a_conditional_event() {
    let src = "contract C {
        local struct State { n: u32 }
        pub fn send(b: bool) {
            if b {} else { if !b { emit(topics: [], data: State(n: 1)) } }
        }
    }";
    let error = soro::compile(src).unwrap_err();
    assert!(
        error.contains("local record cannot cross a host boundary"),
        "{error}"
    );
}

#[test]
fn expanded_tuple_limit_counts_source_separators() {
    let tuple = |field: &str, count| format!("({})", vec![field; count].join(", "));
    // Each row takes 49 bytes, each group 510, and the outer tuple 4096.
    let row = format!("(Address, {})", ["u32"; 8].join(", "));
    let ty = tuple(&tuple(&row, 10), 8);
    let check = |ty: &str| soro::compile(&format!("contract C {{ pub fn f(x: {ty}) {{}} }}"));
    assert_eq!(ty.len(), 4096);
    check(&ty).unwrap();
    let larger = ty.replacen("Address", "Bytes128", 1);
    assert_eq!(larger.len(), 4097);
    assert!(
        check(&larger)
            .unwrap_err()
            .contains("expanded type exceeds 4096 bytes")
    );
}

#[test]
fn inferred_collections_cannot_bypass_type_limits_across_bindings() {
    let infer = |levels: usize, width: usize| {
        let mut src = String::from("contract C { pub fn f() { let x0 = 1;");
        for i in 0..levels {
            let args = vec![format!("x{i}"); width].join(",");
            src.push_str(&format!("let x{} = ({args});", i + 1));
        }
        soro::compile(&format!("{src} }} }}"))
    };
    infer(7, 2).unwrap();
    assert!(infer(17, 2).unwrap_err().contains("nested too deeply"));
    assert!(infer(4, 12).unwrap_err().contains("expanded type exceeds"));

    let mut ty = "u32".to_string();
    for _ in 0..3 {
        ty = format!("({})", vec![ty; 12].join(","));
    }
    let src = format!("contract C {{ pub fn f(x:{ty}) {{}} }}");
    assert!(
        soro::compile(&src)
            .unwrap_err()
            .contains("expanded type exceeds")
    );
}

#[test]
fn nested_maps_check_inner_types() {
    let src = "contract C {
        pub view fn names(m: [Symbol: String]?) -> [Symbol: String]? { return m }
        pub view fn read() -> u32 {
            let empty: [u32: u32] = [:]
            let nested: [u32: [u32: u32]] = [2: empty.with(1, 42)]
            return (nested[2] ?? empty)[1] ?? 0
        }
    }";
    assert_eq!(Contract::new(src).number("read", &[]), 42);
    soro::emit_certora(src).unwrap();
    assert!(soro::compile(&src.replace("[u32: [u32: u32]]", "[u32: [u32: u64]]")).is_err());
    assert!(soro::compile(&src.replace("Symbol: String", "Symbol: Unknown")).is_err());
}

#[test]
fn typed_maps_preserve_vector_values_and_key_order() {
    let src = "contract C {
        pub fn read() -> u32 {
            let m: [u32: [u32]] = [9: [42]]
            let ordered = m.with(2, [17])
            return (ordered[keys(ordered)[0]] ?? [0])[0]
        }
    }";
    assert_eq!(Contract::new(src).number("read", &[]), 17);
    for ty in ["Unknown: [u32]", "u32: [Unknown]", "u32: [bool]"] {
        assert!(soro::compile(&src.replace("u32: [u32]", ty)).is_err());
    }
}

#[test]
fn unsigned_arithmetic_chains_return_immediate_words_when_possible() {
    let c =
        Contract::new("contract Words { pub fn sub(a: u64, b: u64) -> u64 { return a-b-0u64 } }");
    for difference in [0, (1 << 56) - 1, 1 << 56, u64::MAX] {
        let args = [u64::MAX, u64::MAX - difference].map(|n| Val::try_from_val(&c.0, &n).unwrap());
        let result = c.call("sub", &args).unwrap();
        assert_eq!(u64::try_from_val(&c.0, &result).unwrap(), difference);
        assert_eq!(result.is_object(), difference >= 1 << 56);
    }
}

#[test]
fn checked_word_and_wide_arithmetic_matches_rust() {
    use soroban_env_common::{I256, U256};
    macro_rules! compare {
        ($ty:ty, $name:literal, $cases:expr) => {{
            let cases: &[$ty] = &$cases;
            let src = "contract Numbers {
                pub fn add(x:T,y:T)->T { return x+y }
                pub fn sub(x:T,y:T)->T { return x-y }
                pub fn mul(x:T,y:T)->T { return x*y }
                pub fn div(x:T,y:T)->T { return x/y }
                pub fn rem(x:T,y:T)->T { return x%y }
            }"
            .replace('T', $name);
            for &x in cases {
                let c = Contract::new(&src);
                for &y in cases {
                    let args = [x, y].map(|n| Val::try_from_val(&c.0, &n).unwrap());
                    for (name, expected) in [
                        ("add", x.checked_add(y)),
                        ("sub", x.checked_sub(y)),
                        ("mul", x.checked_mul(y)),
                        ("div", x.checked_div(y)),
                        ("rem", (y != 0).then(|| x.wrapping_rem(y))),
                    ] {
                        let actual = c
                            .call(name, &args)
                            .ok()
                            .map(|v| <$ty>::try_from_val(&c.0, &v).unwrap());
                        assert_eq!(actual, expected, "{} {x} {name} {y}", $name);
                    }
                }
            }
        }};
    }
    compare!(
        i64,
        "i64",
        [i64::MIN, -(1 << 55) - 1, -7, -1, 0, 1, 3, 1 << 55, i64::MAX]
    );
    compare!(
        u64,
        "u64",
        [0, 1, 2, 1 << 32, (1 << 56) - 1, 1 << 56, u64::MAX]
    );
    compare!(
        i128,
        "i128",
        [
            i128::MIN,
            i128::MIN + 1,
            -(1 << 96),
            -(1 << 64),
            -7,
            -1,
            0,
            1,
            3,
            7,
            (1 << 55) - 1,
            1 << 55,
            (1 << 64) - 1,
            1 << 64,
            1 << 96,
            i128::MAX
        ]
    );
    compare!(
        I256,
        "i256",
        [
            I256::MIN,
            I256::new(i128::MIN),
            I256::new(-7),
            I256::new(-1),
            I256::ZERO,
            I256::ONE,
            I256::new(3),
            I256::MAX
        ]
    );
    compare!(
        U256,
        "u256",
        [
            U256::ZERO,
            U256::ONE,
            U256::new(2),
            U256::new(u128::MAX),
            U256::ONE << 128,
            U256::MAX
        ]
    );
}

#[test]
fn wide_literals_conversions_and_recoverable_calls() {
    let src = r#"contract Widths {
        interface Peer { fn price() -> u256 }
        pub fn price_of(a:Address) -> u256? { return try call Peer(a).price() }
        pub fn widen(n:i64) -> i128 { return n as i128 }
        pub fn negate(n:i256) -> i256 { return -n }
        pub fn max() -> u256 { return 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffu256 }
        pub fn unsigned(n:u256) -> u128 { return n as u128 }
        pub fn signed(n:i256) -> i128 { return n as i128 }
        pub fn short(n:i128) -> i32 { return n as i32 }
        pub fn long(n:i128) -> i64 { return n as i64 }
        pub fn bits(n:u32, count:u32) -> u32 { return bit_xor(shift_left(n,count),bit_not(n)) }
    }"#;
    let c = Contract::new(src);
    for n in [
        i128::MIN,
        i64::MIN as i128 - 1,
        i64::MIN as i128,
        i32::MIN as i128,
        -1,
        0,
        i32::MAX as i128,
        i64::MAX as i128,
        i64::MAX as i128 + 1,
        i128::MAX,
    ] {
        let args = [Val::try_from_val(&c.0, &n).unwrap()];
        assert_eq!(
            c.call("short", &args)
                .ok()
                .map(|v| i32::try_from_val(&c.0, &v).unwrap()),
            i32::try_from(n).ok()
        );
        assert_eq!(
            c.call("long", &args)
                .ok()
                .map(|v| i64::try_from_val(&c.0, &v).unwrap()),
            i64::try_from(n).ok()
        );
    }
    assert!(c.call("bits", &[1u32.into(), 32u32.into()]).is_err());
    let large = soroban_env_common::U256::ONE << 128u32;
    let small = soroban_env_common::I256::new(i128::MIN) - 1;
    assert!(
        c.call("unsigned", &[Val::try_from_val(&c.0, &large).unwrap()])
            .is_err()
    );
    assert!(
        c.call("signed", &[Val::try_from_val(&c.0, &small).unwrap()])
            .is_err()
    );
    assert!(soro::compile("contract Bad { const NEG = -1u64 }").is_err());
    let tests = r#"test "literal and test evaluator widths" {
        let maxval = 115792089237316195423570985008687907853269984665640564039457584007913129639935u256
        assert max() == maxval
        assert signed(-0x80000000000000000000000000000000i256) == -170141183460469231731687303715884105728i128
        assert unsigned(maxval / 0x100000000000000000000000000000000u256) == 340282366920938463463374607431768211455u128
        assert negate(-10i256) == 3i256 * 4i256 - 2i256
        assert widen(-9223372036854775807i64 - 1i64) == -9223372036854775808i128
        assert bits(0,31) == 4294967295
        assert bits(3,31) == 2147483644
        let peer = env::address(1)
        env::mock(peer,'price',[],maxval)
        assert price_of(peer) == maxval
        env::mock(peer,'price',[],env::error(17))
        assert price_of(peer) == unit
    }"#;
    soro::run_tests(&format!("{src}\n{tests}")).unwrap();
    for bad in [
        "0x8000000000000000000000000000000000000000000000000000000000000000i256",
        "0x10000000000000000000000000000000000000000000000000000000000000000u256",
    ] {
        let t = &bad[bad.len() - 4..];
        assert!(
            soro::compile(&format!(
                "contract Bad {{ pub fn n() -> {t} {{ return {bad} }} }}"
            ))
            .is_err()
        );
    }
}

#[test]
fn bounded_iteration_stops_before_the_first_rejected_step() {
    let src = r#"contract Bounded {
        instance calls: u32
        fn keep(n:u32,i:u32) -> bool {
            write calls = (read calls ?? 0)+1
            return n < 3
        }
        fn step(n:u32,i:u32) -> u32 { return n+1 }
        pub fn run(limit:u32) -> u32 { return repeat_while(limit,0,keep,step) }
        pub view fn count() -> u32 { return read calls ?? 0 }
    }"#;
    let c = Contract::new(src);
    assert_eq!(c.number("run", &[0u32.into()]), 0);
    assert_eq!(c.number("count", &[]), 0);
    assert_eq!(c.number("run", &[2u32.into()]), 2);
    assert_eq!(c.number("count", &[]), 2);
    assert_eq!(c.number("run", &[u32::MAX.into()]), 3);
    assert_eq!(c.number("count", &[]), 6);
    assert!(soro::compile(&src.replace("pub fn run", "pub view fn run")).is_err());
    assert!(soro::compile(&src.replace("keep,step", "step,step")).is_err());
}

#[test]
fn unsigned_domain_errors_are_independent_of_other_host_imports() {
    use soroban_env_host::xdr::{ScErrorCode, ScErrorType};
    for extra in [
        "",
        "pub fn diff(x:u256,y:u256)->u256 { return x-y }",
        "pub fn quotient(x:u256,y:u256)->u256 { return x/y }",
        "pub fn remainder(x:u256,y:u256)->u256 { return x%y }",
        "pub fn quotient(x:i256,y:i256)->i256 { return x/y }",
    ] {
        let c = Contract::new(&format!(
            "contract Arithmetic {{
                pub fn sub(x:u128,y:u128)->u128 {{ return x-y }}
                pub fn div(x:u128,y:u128)->u128 {{ return x/y }}
                pub fn rem(x:u128,y:u128)->u128 {{ return x%y }}
                {extra}
            }}"
        ));
        for n in [1, u128::MAX] {
            for (name, values) in [("sub", [0, n]), ("div", [n, 0]), ("rem", [n, 0])] {
                let args = values.map(|v| Val::try_from_val(&c.0, &v).unwrap());
                let err = c.call(name, &args).unwrap_err().error;
                assert!(
                    err.is_type(ScErrorType::Object) && err.is_code(ScErrorCode::ArithDomain),
                    "{name}{values:?} with {extra:?}: {err:?}"
                );
            }
        }
    }
}

#[test]
fn signed_products_and_remainders_keep_their_own_sign_rules() {
    for extra in ["", "pub fn div(x:i128,y:i128)->i128 { return x/y }"] {
        let c = Contract::new(&format!(
            "contract Arithmetic {{
                pub fn mul(x:i128,y:i128)->i128 {{ return x*y }}
                pub fn rem(x:i128,y:i128)->i128 {{ return x%y }}
                {extra}
            }}"
        ));
        for x in [7_i128, -7, 1 << 90, -(1 << 90), i128::MIN] {
            for y in [-3, -1, 3] {
                let args = [x, y].map(|n| Val::try_from_val(&c.0, &n).unwrap());
                for (name, expected) in
                    [("mul", x.checked_mul(y)), ("rem", Some(x.wrapping_rem(y)))]
                {
                    let actual = c
                        .call(name, &args)
                        .ok()
                        .map(|v| i128::try_from_val(&c.0, &v).unwrap());
                    assert_eq!(actual, expected, "{name}({x},{y}) with {extra:?}");
                }
            }
        }
    }
}

#[test]
fn signed_arithmetic_with_widened_prices() {
    let c = Contract::new(
        "contract Prices {
        pub fn mul(x:i128,y:u32)->i128 { return x*y as i128 }
        pub fn div(x:i128,y:u32)->i128 { return x/y as i128 }
        pub fn rem(x:i128,y:u32)->i128 { return x%y as i128 }
    }",
    );
    for x in [
        i128::MIN,
        -(1 << 96),
        -9,
        0,
        1,
        (1 << 95) - 1,
        1 << 96,
        i128::MAX,
    ] {
        for y in [0u32, 1, 3, 1 << 31, u32::MAX] {
            let args = [Val::try_from_val(&c.0, &x).unwrap(), y.into()];
            let y = i128::from(y);
            for (name, expected) in [
                ("mul", x.checked_mul(y)),
                ("div", x.checked_div(y)),
                ("rem", x.checked_rem(y)),
            ] {
                let result = c
                    .call(name, &args)
                    .ok()
                    .map(|v| i128::try_from_val(&c.0, &v).unwrap());
                assert_eq!(result, expected, "{name}({x},{y})");
            }
        }
    }
}

#[test]
fn fixed_point_zero_divisors_are_independent_of_other_products() {
    use soroban_env_host::xdr::{ScErrorCode, ScErrorType};
    for count in [1, 6] {
        let mut src = String::from("contract Prices {");
        for i in 0..count {
            for name in ["mul_div", "mul_rem"] {
                src.push_str(&format!(
                    "pub fn {name}{i}(x:i128,y:i128,d:i128)->i128 {{ return {name}(x,y,d) }}"
                ));
            }
        }
        src.push('}');
        let c = Contract::new(&src);
        for x in [-1, 0, 1, (1 << 55) - 1, i128::MAX] {
            let args = [x, 1, 0].map(|v| Val::try_from_val(&c.0, &v).unwrap());
            for name in ["mul_div0", "mul_rem0"] {
                let err = c.call(name, &args).unwrap_err().error;
                assert!(
                    err.is_type(ScErrorType::Object) && err.is_code(ScErrorCode::ArithDomain),
                    "{name}({x},1,0) with {count} pairs: {err:?}"
                );
            }
        }
    }
}

#[test]
fn signed_zero_divisors_are_independent_of_other_arithmetic() {
    use soroban_env_host::xdr::{ScErrorCode, ScErrorType};
    let source = "contract Numbers {
        pub fn div(x:i128,y:i128)->i128 { return x/y }
        pub fn rem(x:i128,y:i128)->i128 { return x%y }
        OTHER
    }";
    // Check both immediate and object dividends, with and without multiplication.
    for extra in ["", "pub fn more(x:i128)->i128 { return x/x/x/x/x/x/x/x }"] {
        let reference = Contract::new(&source.replace("OTHER", extra));
        let native = Contract::new(&source.replace(
            "OTHER",
            &format!("{extra} pub fn other(x:i128,y:i128)->i128 {{ return (x+y)*(x-y) }}"),
        ));
        for name in ["div", "rem"] {
            for n in [-1, 0, 1, 1 << 55, i128::MIN] {
                let error = |c: &Contract| {
                    let args = [n, 0].map(|v| Val::try_from_val(&c.0, &v).unwrap());
                    c.call(name, &args).unwrap_err().error
                };
                let trap = error(&native);
                assert!(
                    trap.is_type(ScErrorType::Object) && trap.is_code(ScErrorCode::ArithDomain),
                    "{name}({n},0) with {extra:?}: {trap:?}"
                );
                assert_eq!(trap, error(&reference));
            }
        }
    }
}

#[test]
fn unsigned_128_checked_operations_cross_both_limb_boundaries() {
    let src = "contract Unsigned {
        pub fn add(a:u128,b:u128)->u128 { return a+b }
        pub fn sub(a:u128,b:u128)->u128 { return a-b }
        pub fn mul(a:u128,b:u128)->u128 { return a*b }
        pub fn div(a:u128,b:u128)->u128 { return a/b }
        pub fn cast(a:i128)->u128 { return a as u128 }
        pub fn signed(a:u128)->i128 { return a as i128 }
        pub fn index(a:i128)->u32 { return a as u32 }
        pub fn via_object()->u32 { return 7u128 as i128 as u32 }
        pub fn max()->u128 { return 340282366920938463463374607431768211455u128 }
    }";
    let read = |c: &Contract, name, args: &[Val]| {
        c.call(name, args)
            .ok()
            .map(|v| u128::try_from_val(&c.0, &v).unwrap())
    };
    let c = Contract::new(src);
    assert_eq!(read(&c, "max", &[]), Some(u128::MAX));
    assert_eq!(c.number("via_object", &[]), 7);
    let cases = [
        0u128,
        1,
        2,
        (1 << 56) - 1,
        1 << 56,
        (1 << 64) - 1,
        1 << 64,
        1 << 127,
        u128::MAX,
    ];
    for a in cases {
        // Keep each batch within an independent host budget.
        let c = Contract::new(src);
        for b in cases {
            let args = [
                Val::try_from_val(&c.0, &a).unwrap(),
                Val::try_from_val(&c.0, &b).unwrap(),
            ];
            for (op, expected) in [
                ("add", a.checked_add(b)),
                ("sub", a.checked_sub(b)),
                ("mul", a.checked_mul(b)),
                ("div", a.checked_div(b)),
            ] {
                assert_eq!(read(&c, op, &args), expected, "{a} {op} {b}");
            }
        }
    }
    for n in [
        0u128,
        (1 << 55) - 1,
        1 << 55,
        (1 << 56) - 1,
        1 << 56,
        (1 << 127) - 1,
        1 << 127,
        u128::MAX,
    ] {
        let result = c.call("signed", &[Val::try_from_val(&c.0, &n).unwrap()]);
        assert_eq!(
            result.ok().map(|v| i128::try_from_val(&c.0, &v).unwrap()),
            i128::try_from(n).ok()
        );
    }
    for n in [i128::MIN, -1, 0, 1, (1 << 32) - 1, 1 << 32, i128::MAX] {
        let result = c.call("index", &[Val::try_from_val(&c.0, &n).unwrap()]);
        assert_eq!(
            result.ok().map(|v| u32::try_from_val(&c.0, &v).unwrap()),
            u32::try_from(n).ok()
        );
        assert_eq!(
            read(&c, "cast", &[Val::try_from_val(&c.0, &n).unwrap()]),
            u128::try_from(n).ok()
        );
    }
}

#[test]
fn signed_operations_match_checked_rust() {
    let c = Contract::new(
        "contract Signed {
        pub fn add(a:i32,b:i32)->i32 { return a+b }
        pub fn sub(a:i32,b:i32)->i32 { return a-b }
        pub fn mul(a:i32,b:i32)->i32 { return a*b }
        pub fn div(a:i32,b:i32)->i32 { return a/b }
        pub fn lt(a:i32,b:i32)->bool { return a<b }
    }",
    );
    for (a, b) in [
        (i32::MIN, -1),
        (i32::MIN, 1),
        (i32::MAX, 1),
        (-7, 3),
        (1, 0),
        (0, -7),
        (i32::MAX, i32::MAX),
    ] {
        let args = [a.into(), b.into()];
        for (name, expected) in [
            ("add", a.checked_add(b)),
            ("sub", a.checked_sub(b)),
            ("mul", a.checked_mul(b)),
            ("div", a.checked_div(b)),
        ] {
            let got = c
                .call(name, &args)
                .ok()
                .map(|v| i32::try_from_val(&c.0, &v).unwrap());
            assert_eq!(got, expected, "{name}({a},{b})");
        }
        assert_eq!(
            bool::try_from_val(&c.0, &c.call("lt", &args).unwrap()).unwrap(),
            a < b
        );
    }
}

#[test]
fn union_match_checks_exhaustiveness_and_payload_shape() {
    let src = "contract C {
        union U { Empty, Value(u32) }
        pub fn classify(x: U) -> u32 { return match x { Empty => 0, Value(n) => n } }
        pub fn roundtrip(n: u32) -> u32 { return classify(if n == 0 { U.Empty } else { U.Value(n) }) }
    }";
    for invalid in [
        src.replace(", Value(n) => n", ""),
        src.replacen("Value(n)", "Value(n, m)", 1),
        src.replacen("Value(n)", "Value(x)", 1),
        src.replace("Empty => 0", "Empty => n"),
        src.replace("Empty => 0", "Empty(n) => n"),
        src.replace("union U", "union Outcome"),
        src.replace("U.Value(n)", "U.Value(false)"),
        src.replace("U.Value(n)", "U.Value"),
        src.replace("U.Empty", "U.Empty(n)"),
    ] {
        assert!(soro::compile(&invalid).is_err(), "{invalid}");
    }
    let c = Contract::new(src);
    for n in [0u32, 42] {
        assert_eq!(c.number("roundtrip", &[n.into()]), n);
    }
    let classify = |name: &str, fields: &[Val]| {
        let mut data = vec![Symbol::try_from_val(&c.0, &name).unwrap().into()];
        data.extend_from_slice(fields);
        c.call("classify", &[c.0.vec_new_from_slice(&data).unwrap().into()])
    };
    assert_eq!(
        u32::try_from_val(&c.0, &classify("Value", &[42u32.into()]).unwrap()).unwrap(),
        42
    );
    assert!(classify("Empty", &[]).is_ok());
    assert!(classify("Empty", &[0u32.into()]).is_err());
    assert!(classify("Value", &[]).is_err());
    assert!(classify("Value", &[42i32.into()]).is_err());
    assert!(classify("Unknown", &[]).is_err());
}

#[test]
fn tuple_struct_fields_use_checked_literal_indices() {
    let src = "contract C {
        struct Entry(u32, bool)
        pub fn read(n: u32) -> u32 {
            let entry = Entry(n, true)
            return if entry[1] { entry[0] } else { 0 }
        }
    }";
    assert_eq!(Contract::new(src).number("read", &[42u32.into()]), 42);
    for invalid in [
        src.replace("Entry(n, true)", "Entry(true, n)"),
        src.replace("Entry(n, true)", "Entry(n)"),
        src.replace("entry[0]", "entry[2]"),
        src.replace("entry[0]", "entry[n]"),
        src.replace("entry[0]", "entry[1]"),
    ] {
        assert!(soro::compile(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn numeric_variants_reject_unknown_discriminants() {
    let c = Contract::new(include_str!(
        "../examples/soroban-examples/other_custom_types/other_custom_types.soro"
    ));
    for value in 11..=13u32 {
        assert_eq!(c.number("card", &[value.into()]), value);
    }
    assert!(c.call("card", &[14u32.into()]).is_err());
    assert!(c.call("card", &[11i32.into()]).is_err());
    assert!(soro::compile("contract C { enum E: u32 { A=0, B=0 } pub fn f() {} }").is_err());
    assert!(soro::compile("contract C { union U { A(Missing) } pub fn f() {} }").is_err());
}

#[test]
fn buffered_range_keeps_outer_values_across_nested_allocations() {
    let c = Contract::new(
        "contract Range {
        view fn add(n:u32,i:u32)->u32 { return n+i }
        view fn nested(n:u32,i:u32)->u32 { return buffered_range(3,n+i,add) }
        view fn digit(n:u32,i:u32)->u32 { return n*10+i }
        pub view fn digits(n:u32)->u32 { return buffered_range(n,7,digit) }
        pub view fn plus(n:u32,start:u32)->u32 { return buffered_range(n,start,add) }
        pub view fn sum(n:u32)->u32 { return buffered_range(n,0,nested) }
    }",
    );
    assert_eq!(c.number("sum", &[0u32.into()]), 0);
    assert_eq!(c.number("sum", &[4u32.into()]), 18);
    assert_eq!(c.number("digits", &[0u32.into()]), 7);
    assert_eq!(c.number("digits", &[3u32.into()]), 7012);
    assert_eq!(c.number("digits", &[4u32.into()]), 70123);
    assert_eq!(c.number("plus", &[5u32.into(), 17u32.into()]), 27);
    assert!(c.call("plus", &[2u32.into(), u32::MAX.into()]).is_err());
}

#[test]
fn buffered_range_preserves_local_records_across_page_growth() {
    let c = Contract::new(
        "contract Range {
        local struct State { seed:u32, total:u32 }
        view fn add(n:u32,i:u32)->u32 { return n+i }
        view fn step(s:State,i:u32)->State {
            let subtotal = buffered_range(16385, i, add)
            return State(seed:s.seed, total:s.total+subtotal)
        }
        pub view fn run()->u32 {
            let start = State(seed:17,total:3)
            let end = buffered_range(5,start,step)
            return start.total + end.seed + end.total
        }
    }",
    );
    assert_eq!(c.number("run", &[]), 3 + 17 + 3 + 5 * 134225920 + 10);
}

#[test]
fn repeat_is_zero_based_and_checked() {
    let c = Contract::new(
        "contract Range {
        view fn step(n:u32,i:u32)->u32 { return n+i }
        pub view fn sum(n:u32,start:u32)->u32 { return repeat(n,start,step) }
    }",
    );
    assert_eq!(c.number("sum", &[0u32.into(), 7u32.into()]), 7);
    assert_eq!(c.number("sum", &[4u32.into(), 7u32.into()]), 13);
    assert!(c.call("sum", &[2u32.into(), u32::MAX.into()]).is_err());
}

#[test]
fn eth_words_wrap_and_reject_truncated_input() {
    let c = Contract::new(include_str!(
        "../examples/soroban-examples/eth_abi/eth_abi.soro"
    ));
    let mut input = [0xff; 96];
    input[64..].fill(0);
    input[95] = 2;
    let invoke = |bytes: &[u8]| c.call("exec", &[c.0.bytes_new_from_slice(bytes).unwrap().into()]);
    let result = invoke(&input).unwrap();
    let mut out = [0; 64];
    c.0.bytes_copy_to_slice(result.try_into().unwrap(), 0u32.into(), &mut out)
        .unwrap();
    assert_eq!(&out[..32], &input[..32]);
    assert_eq!(&out[32..63], &[0; 31]);
    assert_eq!(out[63], 1);
    assert_eq!(
        invoke(&input[..95]).unwrap_err().error,
        soroban_env_host::Error::from_contract_error(1)
    );
}

#[test]
fn block_comments_preserve_literals_division_and_offsets() {
    let src = r#"/* 文 /* nested */ } */
contract Demo {
    pub fn text() -> String { return "/* literal */" }
    pub fn ratio() -> u32 { return 12/**/ / /* divisor */ 3 }
}"#;
    assert_eq!(Contract::new(src).number("ratio", &[]), 4);
    let plain = r#"contract Demo {
        pub fn text() -> String { return "/* literal */" }
        pub fn ratio() -> u32 { return 12 / 3 }
    }"#;
    assert_eq!(soro::compile(src), soro::compile(plain));
    assert!(
        soro::compile("contract C {} /* /* */")
            .unwrap_err()
            .contains("unterminated block comment")
    );
}

#[test]
fn abi_conflicts_and_reserved_bindings_are_diagnostics() {
    for src in [
        "contract Bad { pub fn memory() -> String { return \"hi\" } }",
        "contract Bad { authorize() {} }",
        "contract Bad { struct Context { amount: i128 } authorize(p: Bytes32, s: Bytes64, c: [Context]) {} }",
        "contract Bad { pub fn lie(self: Address) { auth self } }",
        "contract Bad { pub fn f() { let ledger_sequence = 0 } }",
    ] {
        assert!(soro::analyze(src).is_err());
        assert!(soro::compile(src).is_err());
    }
}

#[test]
fn adjacent_extension_preserves_decoding_failure_and_key_identity() {
    let src = r#"contract History {
        errors { Missing = 7 }
        persistent rows[id: u32]: u128 key ['TotalSupplyCheckpoint', id]
        instance cursor: u32
        fn next() -> u32 {
            let n = (read cursor ?? 0) + 1
            write cursor = n
            return n
        }
        pub fn required(i: u32) -> u128 {
            let value = read rows[i] else Missing
            extend rows[i] to 900 threshold 500
            return value
        }
        pub fn maybe(i: u32) -> u128? {
            let value = read rows[i]
            extend rows[i] to 1000 threshold 500
            return value
        }
        pub fn advance() -> u128 {
            let value = read rows[next()] else Missing
            extend rows[next()] to 800 threshold 500
            return value
        }
        pub fn scoped(left: bool) {
            if left {
                let i = 1
                let value = read rows[i]
                extend rows[i] to 1100 threshold 1000
            } else {
                let i = 2
                let value = read rows[i]
                extend rows[i] to 1200 threshold 1000
            }
        }
    }
    test "read and extend" {
        env::ttl_limits(500, 100, 15000)
        env::init()
        let first = ['TotalSupplyCheckpoint', 1]
        let second = ['TotalSupplyCheckpoint', 2]
        let third = ['TotalSupplyCheckpoint', 3]
        env::store('Persistent', first, 11u128)
        env::store('Persistent', second, 22u128)
        env::store('Persistent', third, 340282366920938463463374607431768211455u128)
        assert advance() == 11u128
        assert env::ttl('Persistent', first) == 499
        assert env::ttl('Persistent', second) == 800
        assert required(1) == 11u128
        assert env::ttl('Persistent', first) == 900
        assert maybe(3) == 340282366920938463463374607431768211455u128
        assert env::ttl('Persistent', third) == 1000
        assert scoped(false) == unit
        assert env::ttl('Persistent', first) == 900
        assert env::ttl('Persistent', second) == 1200
        assert scoped(true) == unit
        assert env::ttl('Persistent', first) == 1100
        assert env::fails(required(4)) == env::error(7)
        _ = env::fails(maybe(4))
        let bad = ['TotalSupplyCheckpoint', 5]
        env::store('Persistent', bad, true)
        _ = env::fails(required(5))
        _ = env::fails(maybe(5))
        assert env::ttl('Persistent', bad) == 499
    }"#;
    soro::run_tests(src).unwrap();
}

#[test]
fn adjacent_extension_saves_host_cpu_and_memory() {
    let src = "contract History {
        errors { Missing = 7 }
        persistent rows[account: u32, index: u32]: u32 key ['DelegateCheckpoint', account, index]
        pub fn seed() { write rows[1,2] = 42 }
        pub fn renew(i: u32, j: u32, k: u32) -> u32 {
            let value = read rows[i,j] else Missing
            extend rows[i,j] to 900 threshold 500
            return value
        }
    }";
    let measure = |source| {
        let c = Contract::new(source);
        c.call("seed", &[]).unwrap();
        let budget = c.0.budget_cloned();
        budget.reset_default().unwrap();
        assert_eq!(
            c.number("renew", &[1u32.into(), 2u32.into(), 2u32.into()]),
            42
        );
        (
            budget.get_cpu_insns_consumed().unwrap(),
            budget.get_mem_bytes_consumed().unwrap(),
        )
    };
    let saved = measure(src);
    // Same runtime key, but its equality is unknown to the compiler.
    let rebuilt = measure(&src.replace("extend rows[i,j]", "extend rows[i,k]"));
    assert!(
        saved.0 < rebuilt.0 && saved.1 < rebuilt.1,
        "{saved:?} vs {rebuilt:?}"
    );
}

#[test]
fn records_errors_and_ttl() {
    let src = include_str!("../examples/records/records.soro");
    let c = Contract::new(src);
    let id = 1u32.into();
    let err = c.call("amount", &[id]).unwrap_err();
    assert_eq!(err.error, soroban_env_host::Error::from_contract_error(1));
    c.call("save", &[id, 12u32.into()]).unwrap();
    assert_eq!(c.number("amount", &[id]), 12);
    let err = c.call("save", &[id, 0u32.into()]).unwrap_err();
    assert_eq!(err.error, soroban_env_host::Error::from_contract_error(2));
    assert_eq!(c.number("amount", &[id]), 12);
    c.call("remove", &[id]).unwrap();
    assert!(c.call("amount", &[id]).is_err());
    assert!(
        soro::compile(&src.replace(", Closed => 0", ""))
            .unwrap_err()
            .contains("missing variants")
    );
    assert!(soro::analyze(src).unwrap().contains("ttl:entries"));
}

#[test]
fn transitive_effects_and_termination() {
    let src = "contract C { instance x: u32 fn put() { write x = 1 } pub fn go() { put() } }";
    assert!(soro::analyze(src).unwrap().contains("go: write:x"));
    assert!(soro::compile(&src.replace("pub fn", "pub view fn")).is_err());
    for call in ["go()", "put()"] {
        assert!(
            soro::compile(&src.replace("write x = 1", call))
                .unwrap_err()
                .contains("recursive")
        );
    }
}

#[test]
fn membership_evaluates_each_operand_once_in_source_order() {
    let suite = r#"contract Membership {
        instance n: u32
        event Step('step') single { id: u32 }
        pub fn item() -> u32 { emit Step(1); write n = 1; return 1 }
        pub fn items() -> [u32] { emit Step(2); return [read n ?? 0] }
        pub fn scores() -> [u32: bool] { emit Step(3); return [(read n ?? 0): true] }
        pub fn vector() -> bool { return item() in items() }
        pub fn map() -> bool { return item() in scores() }
        pub fn nested() -> bool { return (item() in items()) in [item() in scores()] }
        pub fn explicit_vector() -> bool { return (let all = items(); item() in all) }
        pub fn explicit_map() -> bool { return (let all = scores(); item() in all) }
    }
    test "vector" {
        assert vector()
        assert events == [Step(1), Step(2)]
    }
    test "map" {
        assert map()
        assert events == [Step(1), Step(3)]
    }
    test "nested" {
        assert nested()
        assert events == [Step(1), Step(2), Step(1), Step(3)]
    }
    test "test expressions" {
        assert item() in items()
        setup n = 0
        assert item() in scores()
    }
    test "explicit vector" {
        assert !explicit_vector()
        assert events == [Step(2), Step(1)]
    }
    test "explicit map" {
        assert !explicit_map()
        assert events == [Step(3), Step(1)]
    }"#;
    let formatted = soro::format_source(suite).unwrap();
    assert_eq!(soro::run_tests(&formatted).unwrap(), 6);
}

#[test]
fn membership_with_local_or_immediate_operands_needs_no_extra_wasm() {
    let compile = |expr: &str| {
        soro::compile(&format!(
            "contract Membership {{
                pub view fn hit(key: u64, keys: [u64], scores: [u64: bool]) -> bool {{
                    return {expr}
                }}
            }}"
        ))
        .unwrap()
    };
    for (item, collection) in [
        ("keys[0]", "scores"),
        ("key", "keys.append(1)"),
        ("1", "scores.with(key, true)"),
        ("'a'", "['a']"),
        ("'a'", "['a': false]"),
        ("none", "[some(5)]"),
    ] {
        assert_eq!(
            compile(&format!("{item} in {collection}")),
            compile(&format!("(let all = {collection}; {item} in all)")),
            "{item} in {collection}"
        );
    }
}

#[test]
fn membership_propagates_the_first_failure() {
    let suite = r#"contract Membership {
        errors { First = 11, Second = 22 }
        fn item() -> u32 { check false else First; return 0 }
        fn items() -> [u32] { check false else Second; return [] }
        fn scores() -> [u32: bool] { check false else Second; return [:] }
        pub fn vector() -> bool { return item() in items() }
        pub fn map() -> bool { return item() in scores() }
        pub fn bounds() -> bool { return item() in [[0][1]] }
        pub fn out_of_bounds() -> u32 { return [0][1] }
        pub fn left_bounds() -> bool { return [0][1] in scores() }
        pub fn explicit_vector() -> bool { return (let all = items(); item() in all) }
        pub fn explicit_map() -> bool { return (let all = scores(); item() in all) }
        pub fn index() -> u32? { return index_of(items(), item()) }
    }
    test "first failure" {
        assert vector() fails First
        assert map() fails First
        assert bounds() fails First
        assert env::fails(left_bounds()) == env::fails(out_of_bounds())
        assert explicit_vector() fails Second
        assert explicit_map() fails Second
        assert index() fails Second
    }"#;
    assert_eq!(soro::run_tests(suite).unwrap(), 1);
}

#[test]
fn left_to_right_failure_and_lazy_branches() {
    let c = Contract::new(
        "contract C {
        errors { First = 11, Second = 22 }
        fn a() -> u32 { check false else First; return 0 }
        fn b() -> u32 { check false else Second; return 0 }
        pub fn go(skip: bool) -> u32 { return if skip { 1 } else { a() + b() } }
    }",
    );
    assert_eq!(c.number("go", &[true.into()]), 1);
    assert_eq!(
        c.call("go", &[false.into()]).unwrap_err().error,
        soroban_env_host::Error::from_contract_error(11)
    );
}

#[test]
fn authorization_is_scoped_and_state_is_per_address() {
    use soroban_env_host::xdr::{ScVal, SorobanAuthorizedFunction};
    for scoped in [false, true] {
        let mut src = include_str!("../examples/tallies/tallies.soro").to_owned();
        if scoped {
            src = src.replace("auth user", "auth user for (value)")
        }
        let c = Contract::new(&src);
        let other =
            c.0.register_test_contract_wasm(&soro::constant_contract("other", 1).unwrap());
        let user: Val = other.into();
        let args = [user, 7u32.into()];
        c.0.set_authorization_entries(vec![]).unwrap();
        assert!(c.call("increment", &args).is_err());
        assert_eq!(c.number("total", &[user]), 0);
        c.0.switch_to_recording_auth(false).unwrap();
        assert_eq!(c.number("increment", &args), 7);
        let auth = c.0.get_recorded_auth_payloads().unwrap();
        assert_eq!(auth.len(), 1);
        let SorobanAuthorizedFunction::ContractFn(f) = &auth[0].invocation.function else {
            panic!()
        };
        assert_eq!(f.args.len(), if scoped { 1 } else { 2 });
        assert_eq!(f.args.last(), Some(&ScVal::U32(7)));
        assert_eq!(c.number("total", &[user]), 7);
        assert_eq!(c.number("total", &[c.1.into()]), 0);
    }
}

#[test]
fn counter_persists_across_invocations() {
    let c = Contract::new(include_str!(
        "../examples/soroban-examples/counter/counter.soro"
    ));
    for i in 1..=5 {
        assert_eq!(c.number("increment", &[]), i)
    }
}

#[test]
fn checked_arithmetic_and_private_calls() {
    let c = Contract::new(include_str!("../examples/math/math.soro"));
    assert_eq!(c.number("sum", &[2u32.into(), 20u32.into()]), 42);
    assert_eq!(c.number("sum", &[u32::MAX.into(), 0u32.into()]), u32::MAX);
    assert!(c.call("sum", &[u32::MAX.into(), 1u32.into()]).is_err());
    assert!(c.call("sum", &[0u32.into(), u32::MAX.into()]).is_err());
    assert!(c.call("sum", &[true.into(), 0u32.into()]).is_err());
    assert!(c.call("double", &[1u32.into()]).is_err());
}

#[test]
fn reports_source_errors() {
    for (body, err) in [
        ("return true", "expected u32"),
        ("return 4294967296", "invalid u32"),
        ("return z", "unknown value"),
        ("let x = 1", "missing return"),
    ] {
        let msg = soro::compile(&format!(
            "contract Test {{\n pub fn f() -> u32 {{ {body} }} }}"
        ))
        .unwrap_err();
        assert!(msg.starts_with("2:") && msg.contains(err), "{msg}");
    }
}

#[test]
fn symbol_ordering_unit_comparisons_empty_string_and_tuple_enum_validation() {
    // Empty string literal with no other literals must still emit WASM memory.
    let empty = Contract::new(r#"contract Empty { pub view fn s() -> String { return "" } }"#);
    assert!(empty.call("s", &[]).is_ok());

    // SymbolSmall ordering matches Soroban ASCII lexicographical order, Unit comparisons work,
    // local shadowing an enum reads the record field, and else-if postfix `.field` binds outside.
    let src = r#"contract Audit {
        enum Color { Red, Blue }
        struct Paint { Red: Color, v: u32 }
        struct Pair(u32, bool)
        pub view fn sym_lt(a: Symbol, b: Symbol) -> bool { return a < b }
        pub view fn unit_eq() -> bool { return unit == unit && !(unit < unit) && unit <= unit }
        pub view fn shadow(Color: Paint) -> Color { return Color.Red }
        pub view fn else_if_field(a: bool, b: bool) -> u32 {
            return if a { Paint(Red: Color.Red, v: 1) }
                else if b { Paint(Red: Color.Blue, v: 2) }
                else { Paint(Red: Color.Red, v: 3) }.v
        }
        pub view fn first(p: Pair) -> u32 { return p[0] }
        pub view fn tag(c: Color) -> u32 { return match c { Red => 1, Blue => 2 } }
        pub fn scoped_auth(who: Address, n: i32) {
            auth who for (n, -1i32, true, 'ok', "hi")
        }
    }"#;
    let c = Contract::new(src);
    let pairs = [
        ("", "a"),
        ("a", "aa"),
        ("b", "aa"),
        ("_", "0"),
        ("_", "A"),
        ("_", "a"),
        ("0", "A"),
        ("Z", "_"),
        ("b", "long_symbol_name"),
        ("long_symbol_name", "z"),
        ("abc", "abc"),
    ];
    for (x, y) in pairs {
        let sx = Symbol::try_from_val(&c.0, &x).unwrap().into();
        let sy = Symbol::try_from_val(&c.0, &y).unwrap().into();
        let got = bool::try_from_val(&c.0, &c.call("sym_lt", &[sx, sy]).unwrap()).unwrap();
        assert_eq!(got, x < y, "{x:?} < {y:?}");
    }
    assert!(bool::try_from_val(&c.0, &c.call("unit_eq", &[]).unwrap()).unwrap());
    assert_eq!(c.number("else_if_field", &[true.into(), false.into()]), 1);
    assert_eq!(c.number("else_if_field", &[false.into(), true.into()]), 2);
    assert_eq!(c.number("else_if_field", &[false.into(), false.into()]), 3);
    let blue =
        c.0.vec_new_from_slice(&[Symbol::try_from_val(&c.0, &"Blue").unwrap().into()])
            .unwrap();
    let vals = vec![blue.into(), 9u32.into()];
    let paint = c.0.map_new_from_slices(&["Red", "v"], &vals).unwrap();
    let shadowed = c.call("shadow", &[paint.into()]).unwrap();
    assert_eq!(c.number("tag", &[shadowed]), 2);

    // Named tuple struct projection must validate arity and sibling field types.
    let good_pair = c.0.vec_new_from_slice(&[7u32.into(), true.into()]).unwrap();
    assert_eq!(c.number("first", &[good_pair.into()]), 7);
    let bad_len =
        c.0.vec_new_from_slice(&[7u32.into(), true.into(), 9u32.into()])
            .unwrap();
    assert!(c.call("first", &[bad_len.into()]).is_err());
    let bad_sibling =
        c.0.vec_new_from_slice(&[7u32.into(), 99u32.into()])
            .unwrap();
    assert!(c.call("first", &[bad_sibling.into()]).is_err());

    // Unit enum match must reject extra vector elements.
    let bad_enum =
        c.0.vec_new_from_slice(&[
            Symbol::try_from_val(&c.0, &"Red").unwrap().into(),
            1u32.into(),
        ])
        .unwrap();
    assert!(c.call("tag", &[bad_enum.into()]).is_err());

    // Negative compiler checks for audit fixes.
    for invalid in [
        "contract C { instance x: u32?; pub view fn f() -> u32?? { return read x } }",
        "contract C { instance x: Unit; pub view fn f() -> Unit? { return read x } }",
        "contract C { fn g() {} pub view fn f() -> bool { return g() == g() } }",
        "contract C { pub view fn f(a: Any, b: Any) -> bool { return a < b } }",
        "contract C { fn g() {} pub fn f() { emit(topics: [g()]) } }",
        "contract C { fn g() {} pub fn f() { log(\"m\", g()) } }",
        "contract C { fn g() {} pub view fn f() -> Bytes { return interop::to_xdr(g()) } }",
        "contract C { pub view fn f() -> Bytes1 { return hex(\"\\\"ff\\\"\") } }",
        "contract C { struct Vec { x: u32 } pub view fn f() -> u32 { return 1 } }",
        "contract C { struct Option { x: u32 } pub view fn f() -> u32 { return 1 } }",
        "contract C { struct Tuple { x: u32 } pub view fn f() -> u32 { return 1 } }",
        "contract C { pub view fn f() -> u32 { return 0_x10 } }",
        "contract C { pub view fn f() -> u32 { return 1_u_3_2 } }",
        "contract C { pub view fn f() -> Symbol { return 'bad-sym!' } }",
        "contract C { init view () {} pub view fn f() -> u32 { return 1 } }",
        "contract C { group G { missing } pub view fn f() -> u32 { return 1 } }",
        "contract C { pub fn f() { emit(topics: ) } }",
        "contract C { union U { Big(u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32) } pub view fn f(u: U) -> u32 { return 0 } }",
    ] {
        assert!(soro::compile(invalid).is_err(), "{invalid}");
    }
}
