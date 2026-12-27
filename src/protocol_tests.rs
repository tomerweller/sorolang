use crate::Source;
use soroban_env_host::{Env, EnvBase, Host, Symbol, TryFromVal, Val, xdr::ScVal};
use std::path::Path;
use wasmparser::{Parser, Payload};

#[test]
fn paired_wasm_pins_match_production_sources() {
    use sha2::{Digest, Sha256};
    let pins = include_str!("../conformance/paired-soro.txt")
        .lines()
        .filter(|s| !s.starts_with('#'))
        .map(|s| s.split_once('\t').unwrap())
        .collect::<std::collections::BTreeMap<_, _>>();
    for line in [
        include_str!("../conformance/amm-tests.txt"),
        include_str!("../conformance/protocol-tests.txt"),
    ]
    .iter()
    .flat_map(|s| s.lines())
    {
        let fields: Vec<_> = line.split('\t').collect();
        let name = fields[0];
        let file = Path::new("examples").join(fields[1]);
        let (protocol, expected) = pins[name].split_once('\t').unwrap();
        let protocol = protocol.parse().unwrap();
        let wasm = compile_in(
            file.parent().unwrap(),
            &std::fs::read_to_string(&file).unwrap(),
            protocol,
        )
        .unwrap();
        imports(&wasm, protocol);
        assert_eq!(
            format!("{:x}", Sha256::digest(wasm)),
            expected,
            "{name} at protocol {protocol}"
        );
    }
}

// Replay targets are internal; don't expand the public set of build protocols.
fn compile(src: &str, protocol: u32) -> Result<Vec<u8>, String> {
    compile_in(Path::new("."), src, protocol)
}

fn compile_in(dir: &Path, src: &str, protocol: u32) -> Result<Vec<u8>, String> {
    Source::new(src, dir).process(|ir| crate::backend::emit(ir, protocol))
}

fn imports(wasm: &[u8], protocol: u32) -> Vec<&'static str> {
    wasmparser::validate(wasm).unwrap();
    let mut names = vec![];
    let mut version = None;
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.unwrap() {
            Payload::ImportSection(s) => {
                for entry in s.into_imports() {
                    let i = entry.unwrap();
                    names.push(soro_compiler::abi::host_name(i.module, i.name).unwrap());
                }
            }
            Payload::CustomSection(s) if s.name() == "contractenvmetav0" => {
                version = Some(s.data());
            }
            _ => {}
        }
    }
    assert_eq!(
        version.unwrap(),
        [0u32, protocol, 0].map(u32::to_be_bytes).concat()
    );
    names
}

#[test]
fn square_root_needs_no_wide_host_arithmetic() {
    let src = "contract C { pub fn root(x:i128)->i128 { return sqrt(x) } }";
    for protocol in [20, 28, 30] {
        let wasm = compile(src, protocol).unwrap();
        let names = imports(&wasm, protocol);
        assert!(!names.iter().any(|name| name.contains("256")), "{names:?}");
    }
}

#[test]
fn tuple_fields_are_validated_once_at_entry() {
    let wasm = compile(
        "contract C { pub view fn sum(t: (u32, u32, u32, u32)) -> u32 {
            return t[0] + t[1] + t[2] + t[3]
        } }",
        30,
    )
    .unwrap();
    let hosts = imports(&wasm, 30);
    let mut calls = vec![];
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CodeSectionEntry(body) = payload.unwrap() {
            for op in body.get_operators_reader().unwrap() {
                if let wasmparser::Operator::Call { function_index } = op.unwrap()
                    && let Some(name) = hosts.get(function_index as usize)
                {
                    calls.push(*name);
                }
            }
        }
    }
    assert_eq!(calls.iter().filter(|&&n| n == "vec_len").count(), 1);
    // Four validations and four projections.
    assert_eq!(calls.iter().filter(|&&n| n == "vec_get").count(), 8);
}

#[test]
fn repeated_keys_preserve_inlined_argument_effects() {
    let src = r#"contract Rows {
        errors { Denied = 1 }
        persistent rows[x: u32, y: u32]: u32 key ['DelegateCheckpoint', x, y]
        fn guard(ok: bool) -> u32 { check ok else Denied; return 0 }
        pub fn run(x: u32, ok: bool) -> u32 {
            let a = read rows[x, 0] ?? 0
            let b = read rows[x, guard(ok)] ?? 0
            return a + b
        }
    }
    test "inlined guard" {
        assert run(5, true) == 0
        assert run(5, false) fails Denied
    }"#;
    assert_eq!(crate::run_tests(src).unwrap(), 1);
}

#[test]
fn keys_are_rebuilt_only_when_they_can_differ() {
    // Counts of key names and of whole keys built.
    for (read, extend, names, keys) in [
        ("read rows[i,j] else Missing", "extend rows[i,j]", 1, 1),
        ("read rows[i,j]", "extend rows[i,j]", 1, 1),
        ("read rows[i,j]", "extend rows[j,i]", 1, 2),
        ("read rows[i,j]", "extend other[i,j]", 2, 2),
        ("read rows[i,j]", "let k = i; extend rows[i,j]", 1, 1),
        (
            "read rows[i,j]",
            "if i == j { extend rows[i,j] to 900 threshold 500 }; extend rows[i,j]",
            1,
            1,
        ),
        // Neither arm runs on every path to the extension.
        (
            "if i == j { read rows[i,j] } else { read rows[j,i] }",
            "extend rows[i,j]",
            3,
            3,
        ),
        // The ledger sequence is fixed within an invocation.
        (
            "read rows[i,ledger_sequence]",
            "extend rows[i,ledger_sequence]",
            1,
            1,
        ),
        ("read rows[i,j] ?? 0", "extend rows[i,j]", 1, 1),
    ] {
        let src = format!(
            "contract C {{
            errors {{ Missing = 1 }}
            persistent rows[account: u32, index: u32]: u32 key ['DelegateCheckpoint', account, index]
            persistent other[account: u32, index: u32]: u32 key ['DifferentCheckpoint', account, index]
            pub fn renew(i: u32, j: u32) {{
                let result = {read}
                {extend} to 900 threshold 500
            }}
        }}"
        );
        let wasm = compile(&src, 30).unwrap();
        let hosts = imports(&wasm, 30);
        let mut calls = vec![];
        for payload in Parser::new(0).parse_all(&wasm) {
            if let Payload::CodeSectionEntry(body) = payload.unwrap() {
                for op in body.get_operators_reader().unwrap() {
                    if let wasmparser::Operator::Call { function_index } = op.unwrap() {
                        // The only internal call in this fixture builds a vector key.
                        calls.push(hosts.get(function_index as usize).copied().unwrap_or("key"));
                    }
                }
                break;
            }
        }
        let count = |name| calls.iter().filter(|&&n| n == name).count();
        assert_eq!(count("symbol_new_from_linear_memory"), names, "{src}");
        // A key built once is not worth a function of its own.
        let built = count("key") + count("vec_new_from_linear_memory");
        assert_eq!(built, keys, "{src}");
        assert_eq!(
            count("has_contract_data"),
            1 + usize::from(read.starts_with("if"))
        );
        assert_eq!(count("get_contract_data"), count("has_contract_data"));
        assert_eq!(
            count("extend_contract_data_ttl"),
            extend.matches("extend").count()
        );
    }
}

#[test]
fn soroswap_replay_uses_the_pinned_host_interface() {
    for (file, legacy, modern, boundary) in [
        (
            "pair",
            "string_copy_to_linear_memory",
            "string_to_bytes",
            23,
        ),
        (
            "factory",
            "create_contract",
            "create_contract_with_constructor",
            22,
        ),
    ] {
        let dir = Path::new("examples/soroswap");
        let text = std::fs::read_to_string(dir.join(format!("{file}.soro"))).unwrap();
        for protocol in [20, boundary - 1, boundary, 30] {
            let wasm = compile_in(dir, &text, protocol).unwrap();
            let names = imports(&wasm, protocol);
            assert_eq!(names.contains(&legacy), protocol < boundary);
            assert_eq!(names.contains(&modern), protocol >= boundary);
            if file == "pair" {
                assert_eq!(names.contains(&"bytes_to_string"), protocol >= boundary);
            }
        }
    }
}

#[test]
fn signed_arithmetic_uses_i256_only_to_raise_a_zero_divisor_error() {
    use wasmparser::Operator::{Call, I64Const, Unreachable};
    for expr in [
        "x*y",
        "x/y",
        "x%y",
        "sqrt(x)",
        "mul_div(x,y,d)",
        "mul_rem(x,y,d)",
        "(x+y)*(x-y)/d + sqrt(x) + mul_rem(x,y,d)",
    ] {
        let src =
            format!("contract C {{ pub fn f(x:i128,y:i128,d:i128)->i128 {{ return {expr} }} }}");
        for protocol in [20, 28, 30] {
            let wasm = compile(&src, protocol).unwrap();
            let names = imports(&wasm, protocol);
            for payload in Parser::new(0).parse_all(&wasm) {
                if let Payload::CodeSectionEntry(body) = payload.unwrap() {
                    let ops = body
                        .get_operators_reader()
                        .unwrap()
                        .into_iter()
                        .collect::<Result<Vec<_>, _>>()
                        .unwrap();
                    for (i, op) in ops.iter().enumerate() {
                        let Call { function_index } = op else {
                            continue;
                        };
                        if let Some(name) = names.get(*function_index as usize)
                            && name.contains("i256")
                        {
                            assert_eq!(*name, "i256_div");
                            assert!(
                                matches!(
                                    &ops[i - 2..=i + 1],
                                    [
                                        I64Const { value: 13 },
                                        I64Const { value: 13 },
                                        Call { .. },
                                        Unreachable
                                    ]
                                ),
                                "{expr}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn additive_i128_preserves_checked_results_without_wide_imports() {
    let values = [
        i128::MIN,
        -(1 << 64),
        -(1 << 55) - 1,
        -(1 << 55),
        -1,
        0,
        1,
        (1 << 55) - 1,
        1 << 55,
        (1 << 64) - 1,
        1 << 64,
        i128::MAX,
    ];
    let add = "pub fn add(a:i128,b:i128)->i128 { return a+b }";
    let sub = "pub fn sub(a:i128,b:i128)->i128 { return a-b }";
    for src in [add.to_owned(), sub.to_owned(), format!("{add} {sub}")] {
        for protocol in [20, 28, 30] {
            let wasm = compile(&format!("contract C {{ {src} }}"), protocol).unwrap();
            assert!(!imports(&wasm, protocol).iter().any(|s| s.contains("i256")));
            let h = Host::test_host_with_recording_footprint();
            let id = h.register_test_contract_wasm(&wasm);
            for name in ["add", "sub"].into_iter().filter(|name| src.contains(name)) {
                let method = Symbol::try_from_val(&h, &name).unwrap();
                for x in values {
                    for y in values {
                        let args = [x, y].map(|n| Val::try_from_val(&h, &n).unwrap());
                        let result = h.call(id, method, h.vec_new_from_slice(&args).unwrap());
                        let expected = if name == "add" {
                            x.checked_add(y)
                        } else {
                            x.checked_sub(y)
                        };
                        assert_eq!(
                            result.ok().map(|v| i128::try_from_val(&h, &v).unwrap()),
                            expected,
                            "{protocol} {name}({x},{y})"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn unsigned_limbs_match_widening_including_host_errors() {
    // Widen explicitly for the reference: every operation then runs in the host.
    let operators = [
        ("add", "+"),
        ("sub", "-"),
        ("mul", "*"),
        ("div", "/"),
        ("rem", "%"),
    ];
    let contract = |a: &str, b: &str, wrap: &str| {
        let methods = operators.map(|(name, op)| {
            format!("pub fn {name}(a:u128,b:u128)->u128 {{ return {wrap}({a} {op} {b}) }}")
        });
        format!("contract C {{ {} }}", methods.join("\n"))
    };
    let values = [
        0,
        1,
        (1 << 56) - 1,
        1 << 56,
        (1 << 64) - 1,
        1 << 64,
        1 << 127,
        u128::MAX,
    ];
    for protocol in [20, 28, 30] {
        let native = compile(&contract("a", "b", ""), protocol).unwrap();
        let wide = compile(
            &contract("as_u256(a)", "as_u256(b)", "narrow_u128"),
            protocol,
        )
        .unwrap();
        assert!(!imports(&native, protocol).contains(&"obj_from_u256_pieces"));
        assert!(imports(&wide, protocol).contains(&"u256_mul"));
        let h = Host::test_host_with_recording_footprint();
        h.with_budget(|b| b.reset_unlimited()).unwrap();
        let ids = [&native, &wide].map(|w| h.register_test_contract_wasm(w));
        for (name, _) in operators {
            let method = Symbol::try_from_val(&h, &name).unwrap();
            for x in values {
                for y in values {
                    let args = [x, y].map(|v| Val::try_from_val(&h, &v).unwrap());
                    let args = h.vec_new_from_slice(&args).unwrap();
                    let [actual, reference] = ids.map(|id| {
                        h.call(id, method, args)
                            .map(|v| u128::try_from_val(&h, &v).unwrap())
                            .map_err(|e| e.error)
                    });
                    assert_eq!(actual, reference, "{protocol} {name}({x},{y})");
                    assert_eq!(
                        actual.ok(),
                        match name {
                            "add" => x.checked_add(y),
                            "sub" => x.checked_sub(y),
                            "mul" => x.checked_mul(y),
                            "div" => x.checked_div(y),
                            _ => x.checked_rem(y),
                        }
                    );
                }
            }
        }
    }
}

#[test]
fn bn_rounds_match_canonical_xdr() {
    use soroban_env_host::xdr::{Limits, WriteXdr};
    let src = "contract C { pub fn rounds() -> [Any] { return bn_rounds4() } }";
    for protocol in [28, 30] {
        let h = Host::test_host_with_recording_footprint();
        let id = h.register_test_contract_wasm(&compile(src, protocol).unwrap());
        let method = Symbol::try_from_val(&h, &"rounds").unwrap();
        let result = h.call(id, method, h.vec_new().unwrap()).unwrap();
        let actual = ScVal::try_from_val(&h, &result).unwrap();
        assert_eq!(
            actual.to_xdr(Limits::none()).unwrap(),
            include_bytes!("../stdlib/poseidon2-rc.xdr").as_slice()
        );
    }
}

#[test]
fn dynamic_conversion_needs_no_other_memory_users() {
    let src = "contract C { pub fn decode(input: Bytes) -> String { return utf8(input) } }";
    let h = Host::test_host_with_recording_footprint();
    let id = h.register_test_contract_wasm(&compile(src, 20).unwrap());
    let method = Symbol::try_from_val(&h, &"decode").unwrap();
    let data = vec![0xff; 65537];
    let bytes = h.bytes_new_from_slice(&data).unwrap();
    let result = h
        .call(id, method, h.vec_new_from_slice(&[bytes.into()]).unwrap())
        .unwrap();
    assert_eq!(
        ScVal::try_from_val(&h, &result).unwrap(),
        ScVal::String(data.try_into().unwrap())
    );
}

#[test]
fn dynamic_metadata_preserves_octets_and_live_records() {
    let src = r#"contract C {
        local struct Saved { data: Bytes }
        pub fn convert(input: Bytes) -> Bytes {
            let saved = Saved(data: bytes("!"))
            let data = bytes(utf8(input))
            return concat(data, saved.data)
        }
    }"#;
    for protocol in [20, 22, 23] {
        let h = Host::test_host_with_recording_footprint();
        let id = h.register_test_contract_wasm(&compile(src, protocol).unwrap());
        let method = Symbol::try_from_val(&h, &"convert").unwrap();
        for mut data in [vec![], vec![0, 255, 0xc3, 0xa9], vec![0x81; 131073]] {
            let input = h.bytes_new_from_slice(&data).unwrap();
            let result = h
                .call(id, method, h.vec_new_from_slice(&[input.into()]).unwrap())
                .unwrap();
            data.push(b'!');
            assert_eq!(
                ScVal::try_from_val(&h, &result).unwrap(),
                ScVal::Bytes(data.try_into().unwrap())
            );
        }
    }
}

#[test]
fn legacy_deploy_requires_provably_empty_arguments() {
    let src = "contract Factory {
        pub fn deploy(hash: Bytes32, salt: Bytes32) -> Address {
            return host::deploy(hash, salt, [] as [Any])
        }
    }";
    for args in ["(1,)", "params"] {
        let dynamic = src
            .replace("[] as [Any]", args)
            .replace("salt: Bytes32", "salt: Bytes32, params: [Any]");
        assert!(
            compile(&dynamic, 20)
                .unwrap_err()
                .contains("create_contract_with_constructor unavailable")
        );
        compile(&dynamic, 22).unwrap();
    }
    let failures = |protocol| {
        let h = Host::test_host_with_recording_footprint();
        let id = h.register_test_contract_wasm(&compile(src, protocol).unwrap());
        let child = compile(
            "contract Child { pub fn answer() -> u32 { return 42 } }",
            20,
        )
        .unwrap();
        let hash = h
            .upload_wasm(h.bytes_new_from_slice(&child).unwrap())
            .unwrap();
        let salt = h.bytes_new_from_slice(&[7; 32]).unwrap();
        let deploy = |hash: Val| {
            h.call(
                id,
                Symbol::try_from_val(&h, &"deploy").unwrap(),
                h.vec_new_from_slice(&[hash, salt.into()]).unwrap(),
            )
        };
        let missing = deploy(salt.into()).unwrap_err().error;
        let address = deploy(hash.into()).unwrap();
        let duplicate = deploy(hash.into()).unwrap_err().error;
        let value = h
            .call(
                address.try_into().unwrap(),
                Symbol::try_from_val(&h, &"answer").unwrap(),
                h.vec_new().unwrap(),
            )
            .unwrap();
        assert_eq!(u32::try_from_val(&h, &value).unwrap(), 42);
        (missing, duplicate)
    };
    assert_eq!(failures(20), failures(22));
}

#[test]
fn bulk_record_arguments_survive_nested_unpack_and_scratch_reuse() {
    let contract = r#"contract Orders {
        local struct Cursor { total: u32 }
        struct Detail { count: u32 }
        struct Order { requested_count: u32, detail: Detail }
        struct ResultRow { requested_count: u32, actual: u32 }
        pub view fn combine(n: u32, a: Order, b: Order) -> ResultRow {
            let cursor = Cursor(total: n + a.requested_count)
            let row = ResultRow(requested_count: cursor.total, actual: b.requested_count)
            return ResultRow(requested_count: a.requested_count, actual: row.actual + cursor.total)
        }
    }"#;
    let wasm = compile(contract, 30).unwrap();
    let names = imports(&wasm, 30);
    assert!(names.contains(&"sparse_map_unpack_to_linear_memory"));
    assert!(names.contains(&"map_new_from_linear_memory"));
    for redundant in ["map_new", "map_put", "symbol_new_from_linear_memory"] {
        assert!(!names.contains(&redundant), "{redundant}");
    }
    let test = r#"
    test "independent arguments" {
        let a = ['requested_count': 7, 'detail': ['count': 2]]
        let b = ['requested_count': 4, 'detail': ['count': 3]]
        assert combine(1, a, b) == ['actual': 12, 'requested_count': 7]
        let invalid = env::xdr("000000020000000100000006")
        let bad = ['requested_count': 4, 'detail': ['count': false]]
        assert env::fails(combine(1, a, bad)) == invalid
        let mixed = ['requested_count': 4, 'detail': ['count': 3, 1: 2]]
        assert env::fails(combine(1, a, mixed)) == env::xdr("000000020000000800000008")
    }"#;
    assert_eq!(crate::run_tests(&format!("{contract}{test}")).unwrap(), 1);
}

#[test]
fn stored_record_fields_survive_scratch_reuse_and_optional_reads() {
    let contract = r#"contract Rows {
        local struct Sum { total: u32 }
        struct Row { requested_count: u32, enabled: bool }
        persistent left: Row
        persistent right: Row
        pub view fn combined() -> u32 {
            let a = read left else trap
            let b = read right
            let total = a.requested_count + (require b else trap).requested_count
            let result = Sum(total: total)
            return if a.enabled { result.total } else { 0 }
        }
    }"#;
    let search = contract.replace(
        "pub view fn combined",
        "pub fn has(xs: [u32]) -> bool { return 1 in xs } pub view fn combined",
    );
    let unused = search.replace("pub fn has", "fn has");
    for protocol in [28, 30] {
        for src in [contract, &unused] {
            let names = imports(&compile(src, protocol).unwrap(), protocol);
            assert!(names.contains(&"sparse_map_unpack_to_linear_memory"));
            assert!(names.contains(&"map_get"));
            assert!(!names.contains(&"vec_first_index_of"));
        }
        let names = imports(&compile(&search, protocol).unwrap(), protocol);
        assert!(names.contains(&"vec_first_index_of"));
        assert!(!names.contains(&"map_get"));
    }
    assert!(
        crate::emit_certora(&search)
            .unwrap_err()
            .contains("vec_first_index_of")
    );
    let test = r#"
    test "stored projections" {
        let invalid = env::xdr("000000020000000100000006")
        let unexpected = env::xdr("000000020000000800000008")
        assert env::fails(combined()) == invalid
        store('Persistent', 'left', ['requested_count': 3, 'enabled': true])
        assert env::fails(combined()) == invalid
        store('Persistent', 'right', ['requested_count': 8, 'enabled': false, 'extra': 1])
        assert combined() == 11
        store('Persistent', 'right', ['requested_count': 8])
        assert env::fails(combined()) == invalid
        store('Persistent', 'right', ['requested_count': 8, 'enabled': 1])
        assert env::fails(combined()) == invalid
        store('Persistent', 'right', ['requested_count': 8, 'enabled': true, [1]: 2])
        assert env::fails(combined()) == unexpected
    }"#;
    for src in [contract, &search] {
        assert_eq!(crate::run_tests(&format!("{src}{test}")).unwrap(), 1);
    }
}

#[test]
fn unused_record_keys_follow_the_module_protocol() {
    use soroban_env_host::xdr::{ScErrorCode, ScErrorType};

    let src = "contract C {
        struct Order { amount: u32 }
        pub fn accept(order: Order) -> bool { return true }
    }";
    for protocol in [27, 28, 30] {
        let h = Host::test_host_with_recording_footprint();
        let id = h.register_test_contract_wasm(&compile(src, protocol).unwrap());
        let symbol = |s: &str| Symbol::try_from_val(&h, &s).unwrap();
        let call = |map| h.call(id, symbol("accept"), h.vec_new_from_slice(&[map]).unwrap());
        let valid = h
            .map_put(h.map_new().unwrap(), symbol("amount").into(), 7u32.into())
            .unwrap();
        let extra = h
            .map_put(valid, symbol("extra").into(), true.into())
            .unwrap();
        let mixed = h.map_put(valid, 1u32.into(), 2u32.into()).unwrap();
        assert!(call(valid.into()).is_ok());
        assert_eq!(call(extra.into()).is_ok(), protocol >= 28);
        let error = call(mixed.into()).unwrap_err().error;
        if protocol < 28 {
            assert!(
                error.is_type(ScErrorType::Object) && error.is_code(ScErrorCode::UnexpectedSize)
            );
        } else {
            assert!(
                error.is_type(ScErrorType::Value) && error.is_code(ScErrorCode::UnexpectedType)
            );
        }
    }
}

#[test]
fn record_arguments_use_the_target_protocols_map_encoding() {
    let src = "contract C {
        struct Order { amount: i128, owner: Address, memo: u32? }
        pub fn accept(order: Order) -> bool { return true }
    }";
    for (protocol, unpack) in [
        (27, "map_unpack_to_linear_memory"),
        (28, "sparse_map_unpack_to_linear_memory"),
        (30, "sparse_map_unpack_to_linear_memory"),
    ] {
        let wasm = compile(src, protocol).unwrap();
        assert!(imports(&wasm, protocol).contains(&unpack));
    }
}

#[test]
fn unpack_requires_protocol_28() {
    let src = "contract C {
        struct Order { amount: i128, owner: Address }
        pub fn check_order(order: Order) -> i128 {
            unpack(order)
            return order.amount
        }
    }";
    assert!(
        compile(src, 27)
            .unwrap_err()
            .contains("sparse_map_unpack_to_linear_memory unavailable")
    );
    for protocol in [28, 30] {
        let wasm = compile(src, protocol).unwrap();
        assert!(imports(&wasm, protocol).contains(&"sparse_map_unpack_to_linear_memory"));
    }
}

#[test]
fn strkey_builtins_follow_protocol_availability_and_preserve_address_strkey() {
    let addr_only = "contract C {
        pub view fn from_str(s: String) -> Address { return address(s) }
        pub view fn from_bytes(b: Bytes) -> Address { return address(b) }
        pub view fn to_str(a: Address) -> String { return strkey(a) }
        pub view fn widen(a: Address) -> MuxedAddress { return muxed_address(a) }
    }";
    for protocol in [20, 28, 30] {
        let wasm = compile(addr_only, protocol).unwrap();
        let names = imports(&wasm, protocol);
        assert!(
            names.contains(&"strkey_to_address"),
            "{protocol}: {names:?}"
        );
        assert!(
            names.contains(&"address_to_strkey"),
            "{protocol}: {names:?}"
        );
        assert!(
            !names.contains(&"muxed_address_to_strkey"),
            "{protocol}: {names:?}"
        );
        assert!(
            !names.contains(&"strkey_to_muxed_address"),
            "{protocol}: {names:?}"
        );
    }
    let effects = crate::analyze(addr_only).unwrap();
    assert!(effects.contains("from_str: trap:decode"), "{effects}");
    assert!(effects.contains("from_bytes: trap:decode"), "{effects}");
    assert!(effects.contains("to_str: \n"), "{effects}");
    assert!(effects.contains("widen: \n"), "{effects}");

    let muxed_parse = "contract C {
        pub view fn from_str(s: String) -> MuxedAddress { return muxed_address(s) }
        pub view fn from_bytes(b: Bytes) -> MuxedAddress { return muxed_address(b) }
    }";
    assert!(
        compile(muxed_parse, 25)
            .unwrap_err()
            .contains("strkey_to_muxed_address unavailable")
    );
    for protocol in [26, 28, 30] {
        let wasm = compile(muxed_parse, protocol).unwrap();
        let names = imports(&wasm, protocol);
        assert!(
            names.contains(&"strkey_to_muxed_address"),
            "{protocol}: {names:?}"
        );
    }
    let muxed_effects = crate::analyze(muxed_parse).unwrap();
    assert!(
        muxed_effects.contains("from_str: trap:decode"),
        "{muxed_effects}"
    );
    assert!(
        muxed_effects.contains("from_bytes: trap:decode"),
        "{muxed_effects}"
    );

    let muxed_strkey = "contract C {
        pub view fn to_str(m: MuxedAddress) -> String { return strkey(m) }
    }";
    assert!(
        compile(muxed_strkey, 25)
            .unwrap_err()
            .contains("muxed_address_to_strkey unavailable")
    );
    for protocol in [26, 28, 30] {
        let wasm = compile(muxed_strkey, protocol).unwrap();
        let names = imports(&wasm, protocol);
        assert!(
            names.contains(&"muxed_address_to_strkey"),
            "{protocol}: {names:?}"
        );
        assert!(
            !names.contains(&"address_to_strkey"),
            "{protocol}: {names:?}"
        );
    }
}
