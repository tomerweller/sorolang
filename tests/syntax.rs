//! Exercise syntax through the compiled host, not just the parser.
use soro::{compile, run_tests};

#[test]
fn absence_is_checked_once_at_the_requested_layer() {
    let source = r#"contract Values {
        instance hits: u32
        instance saved: u32?
        errors { Missing = 9 }
        fn tick() -> u32 {
            let next = (read hits ?? 0) + 1
            write hits = next
            return next
        }
        fn make() -> [u32: u32?] {
            let i = tick()
            return [i + 1: none]
        }
        pub fn check_map() -> u32 {
            let result = make()[tick()] ?? some(tick())
            check !is_some(result) else trap
            let values: [u32: u32?] = [1: none]
            write saved = require values[1] else Missing
            return (read saved ?? some(tick())) ?? 7
        }
        pub fn checked(v: u32?) -> u32 { return require v else Missing }
        pub view fn projected(v: [u32?], t: (u32?, bool)) -> u32 {
            return (v[0] ?? 3) + (require t[0] else Missing)
        }
        pub view fn priority(v: u32?) -> u32 { return v ?? 2 + 3 }
        pub view fn guarded(id: u32) -> u32 {
            let m = [1: 8]
            return m[id] ?? 1 / 0
        }
        pub fn scoped() -> u32 {
            let m = [1: 2]
            let id = 1
            return (let local = m; let previous = local[id] ?? tick(); local[id] ?? previous)
        }
        pub fn stored() -> u32? { return read saved else Missing }
        pub view fn has_saved() -> bool { return exists saved }
        pub view fn same(v: u32?) {
            check v == (read hits) else Missing
        }
        pub view fn positive() {
            check read hits else Missing > 0 else trap
        }
        pub fn absent() -> u32 {
            let m: [u32: u32] = [:]
            return require m[tick()] else Missing
        }
        pub fn early(owner: Address) -> u32 { auth owner; return tick() }
        pub fn choose(owner: Address, id: u32) -> u32 {
            let m = [1: 42]
            return m[id] ?? early(owner)
        }
        pub fn eager() -> u32 {
            let m = [1: 42]
            let id = 1
            return (let fallback = tick(); m[id] ?? fallback)
        }
        pub view fn count() -> u32 { return read hits ?? 0 }
    }
    test "miss, present none, rollback and lazy authorization" {
        assert stored() fails Missing
        assert !has_saved()
        assert same(none) == unit
        assert positive() fails Missing
        assert check_map() == 7
        assert has_saved()
        assert same(2) == unit
        assert same(none) fails Missing
        assert positive() == unit
        assert stored() == none
        assert count() == 2
        assert checked(none) fails Missing
        assert checked(0) == 0
        assert projected([none], (2, false)) == 5
        assert projected([4], (none, false)) fails Missing
        assert priority(4) == 4
        assert priority(none) == 5
        assert guarded(1) == 8
        assert fails(guarded(2)) != unit
        assert scoped() == 2
        assert absent() fails Missing
        assert count() == 2
        deny auth
        let alice = address(1)
        assert choose(alice, 1) == 42
        assert fails(choose(alice, 2)) != unit
        assert count() == 2
        mock auth
        assert choose(alice, 2) == 3
        assert auths == [alice authorizes self.choose(alice, 2)]
        assert eager() == 42
        assert count() == 4
        let m = [1: none]
        assert (m[1] ?? 9) == none
        assert (m[2] ?? 9) == 9
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    assert!(compile(&source.replace("read saved else Missing", "read saved")).is_err());
    for bad in [
        "require hits else trap",
        "hits ?? 0",
        "read_or(hits, 0)",
        "optional(hits) ?? 0",
        "require optional(hits) else trap",
        "read(hits) ?? 0",
        "if present(hits) { 1 } else { 0 }",
        "if exists(hits) { 1 } else { 0 }",
        "read hits else Unknown",
        "unwrap(read hits)",
        "lookup([1: 2], 1, 3)",
        "require some(0) else Unknown",
        "read hits ?? false",
    ] {
        assert!(
            compile(&source.replace("return read hits ?? 0", &format!("return {bad}"))).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn extension_evaluates_key_target_threshold_in_order_and_includes_the_boundary() {
    let source = r#"contract Renew {
        instance trace: u32
        persistent rows[k: u32]: u32 key ['Row', k]
        errors { First = 1, Second = 2 }
        fn step(n: u32, value: u32) -> u32 {
            write trace = (read trace ?? 0) * 10 + n
            return value
        }
        pub fn renew(limit: u32) -> u32 {
            write trace = 0
            extend rows[step(1, 7)] to step(2, 900) threshold step(3, limit)
            return read trace else trap
        }
        pub fn reject() {
            extend instance to fail First threshold fail Second
        }
    }
    test "target is absolute remaining TTL" {
        env::ttl_limits(500, 100, 15000)
        env::init()
        let key = ['Row', 7]
        env::store('Persistent', key, 1)
        assert renew(498) == 123
        assert env::ttl('Persistent', key) == 499
        assert renew(499) == 123
        assert env::ttl('Persistent', key) == 900
        assert reject() fails First
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        "(threshold: 499, to: 900)",
        " to 900",
        " threshold 499 to 900",
        " to true threshold 499",
        " to 900 threshold false",
    ] {
        assert!(compile(&source.replace(" to fail First threshold fail Second", bad)).is_err());
    }
}

#[test]
fn view_effects_and_exports_are_independent() {
    use wasmparser::{ExternalKind, Parser, Payload};
    let source = "contract Counter {
        instance n: u32
        fn store() { write n = 1 }
        view fn load() -> u32 { return read n ?? 0 }
        pub fn reset() { store() }
        pub view fn total() -> u32 { return load() }
    }";
    let wasm = compile(source).unwrap();
    let mut names = vec![];
    for section in Parser::new(0).parse_all(&wasm) {
        if let Payload::ExportSection(exports) = section.unwrap() {
            for export in exports {
                let export = export.unwrap();
                if export.kind == ExternalKind::Func {
                    names.push(export.name);
                }
            }
        }
    }
    names.sort();
    assert_eq!(names, ["reset", "total"]);
    for invalid in [
        source.replace("view fn", "view"),
        source.replace("pub view fn", "view"),
    ] {
        let error = compile(&invalid).unwrap_err();
        assert!(
            error.contains("pub view fn") && error.contains("view fn"),
            "{error}"
        );
    }
    assert!(
        compile(&source.replace("pub fn reset", "pub view fn reset"))
            .unwrap_err()
            .contains("view cannot call")
    );
    assert!(
        compile(&source.replace("fn store", "view fn store"))
            .unwrap_err()
            .contains("effect forbidden")
    );
}

#[test]
fn declarations_have_one_spelling_per_visibility_and_layout() {
    for (member, hint) in [
        ("pub struct R { n: u32 }", "record"),
        ("pub struct Pair(u32, bool)", "record"),
        ("entry write_it() {}", "pub fn"),
        ("entry view read() {}", "pub view fn"),
        (
            "pub fn __check_auth(p: Bytes32, s: Any, c: [Any]) {}",
            "authorize",
        ),
        ("pub fn f() throws host::Error {}", "HostError"),
        ("persistent n[t: u64]: u32 key raw", "expected index `t`"),
        (
            "persistent n[a: Address]: u32 key singleton",
            "expected index `a`",
        ),
        ("persistent n[t: u64]: u32 layout raw", "key"),
        ("persistent n[a: Address]: u32 layout singleton", "key"),
        ("persistent n[Address]: u32 key 'N'", "expected `:`"),
        ("persistent n[a: Address]: u32", "explicit `key`"),
        (
            "persistent n[a: Address]: u32 key 'N'",
            "expected index `a`",
        ),
        (
            "persistent n[a: Address, a: u32]: u32 key ['N', a, a]",
            "duplicate storage index",
        ),
        (
            "persistent n[a: Address, b: Address]: u32 key ['N', b, a]",
            "expected index `a`",
        ),
        (
            "persistent n[a: Address, b: Address]: u32 key ['N', a, a]",
            "expected index `b`",
        ),
        (
            "persistent n[a: Address]: u32 key ['N', a, a]",
            "expected `]`",
        ),
        ("instance n: u32 layout 'N'", "key"),
        ("instance n: u32 layout 42", "key"),
    ] {
        let error = compile(&format!("contract C {{ {member} pub fn run() {{}} }}")).unwrap_err();
        assert!(error.contains(hint), "{member}: {error}");
    }
    for ty in [
        "Vec<u32>",
        "Map<u32,bool>",
        "Option<u32>",
        "Tuple<u32,bool>",
        "Val",
    ] {
        assert!(
            compile(&format!("contract C {{ pub fn run(x: {ty}) {{}} }}")).is_err(),
            "{ty}"
        );
    }
}

#[test]
fn literals_and_contract_interop_are_not_implicit_functions() {
    for (native, obsolete) in [
        ("let x = [1]", "let x = vec(1)"),
        ("let x = (1,)", "let x = tuple(1)"),
        ("let x: [u32] = []", "let x: [u32] = empty_vec()"),
        (
            "let x: [u32: bool] = [:]",
            "let x: [u32: bool] = empty_map()",
        ),
        ("let x: u32? = none", "let x: u32? = none()"),
        ("upgrade hash", "host::upgrade(hash)"),
        (
            "let x = host::deploy(hash, hash, args)",
            "let x = deploy(hash, hash, args)",
        ),
        ("let x = interop::values(1)", "let x = values(1)"),
        ("let x = interop::void_val()", "let x = void_val()"),
        ("let x = interop::to_xdr(1)", "let x = to_xdr(1)"),
        ("let x = interop::from_xdr(data)", "let x = from_xdr(data)"),
        ("interop::authorize_calls(args)", "authorize_calls(args)"),
        (
            "let x = interop::invoke(self, 'f', args)",
            "let x = invoke(self, 'f', args)",
        ),
    ] {
        let source = |body| {
            format!(
                "contract C {{ pub fn run(hash: Bytes32, data: Bytes, args: [Any]) {{ {body} }} }}"
            )
        };
        compile(&source(native)).unwrap();
        assert!(compile(&source(obsolete)).is_err(), "{obsolete}");
    }
}

#[test]
fn hex_literals_are_canonical_and_check_ambiguity() {
    let source = r#"contract BytesLiteral {
        pub fn run() -> Bytes2 { return hex("aB00") }
    }"#;
    assert_eq!(
        compile(source).unwrap(),
        compile(&source.replace("aB00", "ab00")).unwrap()
    );
    for bad in ["", "abc", "zz00"] {
        assert!(
            compile(&source.replace("aB00", bad))
                .unwrap_err()
                .contains("hexadecimal bytes")
        );
    }
    let ambiguous = source.replace("pub fn", "fn hex(s: String) -> String { return s } pub fn");
    assert!(
        compile(&ambiguous)
            .unwrap_err()
            .contains("ambiguous builtin call")
    );
}

#[test]
fn casts_are_not_callable_builtins() {
    for signature in soro::builtin_signatures() {
        assert!(!matches!(
            signature.as_str(),
            "decode" | "fixed" | "value as T" | "data as Bytes32"
        ));
    }
    let source = "contract Casts {
        fn decode(v: Any) -> u32 { return v as u32 }
        fn fixed(b: Bytes) -> Bytes2 { return b as Bytes2 }
        pub fn run(v: Any, b: Bytes) -> (u32, Bytes2) { return (decode(v), fixed(b)) }
    }";
    compile(source).unwrap();
    for name in ["decode", "fixed"] {
        assert!(compile(&source.replace(&format!("fn {name}("), "fn other(")).is_err());
    }
}

#[test]
fn storage_names_must_be_readable_after_a_verb() {
    for name in ["as", "in", "else", "threshold"] {
        let source =
            format!("contract C {{ instance {name}: u32 pub fn set() {{ write {name} = 1 }} }}");
        assert!(
            compile(&source)
                .unwrap_err()
                .contains("invalid storage name")
        );
    }
    compile(
        "contract C {
        pub fn run(read: u32, exists: u32) -> bool {
            let as = read as u64
            let in = exists in [read]
            return in && as == 1
        }
    }",
    )
    .unwrap();
}

#[test]
fn storage_verbs_leave_auth_and_ttl_delimiters_for_the_statement() {
    for verb in ["read", "exists"] {
        let source = |value: &str| {
            format!(
                "contract C {{
                instance minimum: u32 key 'threshold'
                instance for: Address
                pub fn approve({verb}: Address) {{ auth {value} for ({verb}) }}
                pub fn renew({verb}: u32, limit: u32) {{
                    let as = limit
                    let in = limit
                    extend instance to {value} threshold 1
                    extend instance to 1 + {value} threshold limit
                    extend instance to {value} threshold [1][0]
                    extend instance to {value} threshold as
                    extend instance to {value} threshold in
                    extend instance to {value} threshold (read minimum ?? 0)
                    extend instance to read minimum ?? 1 + {value} threshold [limit][0]
                    extend instance to read minimum else trap threshold limit
                    auth read for else trap for (limit)
                }}
            }}"
            )
        };
        let explicit = source(&format!("({verb})"));
        assert_eq!(compile(&source(verb)).unwrap(), compile(&explicit).unwrap());
        compile(&format!(
            "contract Local {{ pub fn renew({verb}: u32, threshold: u32) {{
                extend instance to {verb} threshold threshold
            }} }}"
        ))
        .unwrap();
    }
    compile(
        "contract Indexed {
            persistent limits[i: u32]: u32 key ['threshold', i]
            pub fn renew(read: u32) {
                extend instance to read limits[1] ?? 0 threshold read
                extend instance to read threshold [read limits[1] ?? 0][0]
            }
        }",
    )
    .unwrap();
}

#[test]
fn unit_inherits_any_context_only_in_contract_values() {
    let source = "contract Values {
        pub fn values(flag: bool, raw: Any) -> ([Any], Any, Any) {
            return ([unit, raw], if flag { unit } else { raw }, unit)
        }
    }";
    assert_eq!(
        compile(source).unwrap(),
        compile(&source.replace("unit", "interop::void_val()")).unwrap()
    );
    assert!(compile(&source.replace("[unit, raw]", "[unit, 1]")).is_err());
    let suite = format!(
        r#"{source}
        test "host unit" {{
            let empty: Any = unit
            let items: [Any] = [unit, empty]
            assert values(true, empty) == (items, unit, unit)
        }}"#
    );
    assert_eq!(run_tests(&suite).unwrap(), 1);
}

#[test]
fn iteration_uses_step_accumulator_context() {
    for call in [
        "fold([1], 0, add)",
        "repeat(2, 0, step)",
        "repeat_while(2, 0, keep, step)",
        "buffered_range(2, 0, step)",
    ] {
        let source = format!(
            "contract Iteration {{
            fn step(n: i128, i: u32) -> i128 {{ return n + 1 }}
            fn keep(n: i128, i: u32) -> bool {{ return n < 2 }}
            fn add(n: i128, item: u32, i: u32) -> i128 {{ return n + item as i128 }}
            pub fn run() -> i128 {{ return {call} }}
        }}"
        );
        assert_eq!(
            compile(&source).unwrap(),
            compile(&source.replace(", 0,", ", 0i128,")).unwrap(),
            "{call}"
        );
        assert!(
            compile(&source.replace(", 0,", ", 0u32,")).is_err(),
            "{call}"
        );
        assert!(compile(&source.replace(", 0,", ",")).is_err(), "{call}");
        assert!(
            compile(
                &source
                    .replace("n: i128, i: u32", "n: i128")
                    .replace("item: u32, i: u32", "item: u32")
            )
            .is_err(),
            "{call}"
        );
    }
}

#[test]
fn deployment_reference_names_the_host_operation() {
    let names: Vec<_> = soro::builtin_signatures()
        .filter(|name| name.contains("deploy"))
        .collect();
    assert_eq!(
        names,
        ["host::deploy", "deployed_address(Bytes32) → Address"]
    );
}

#[test]
fn test_literals_and_observations_are_not_helpers() {
    for call in [
        "mock_auth()",
        "no_auth()",
        "events()",
        "auths()",
        "vec(1)",
        "map(1, 2)",
        "tuple(1)",
    ] {
        for prefix in ["", "env::"] {
            for body in [
                format!("_ = {prefix}{call}; assert true"),
                format!("assert fails({prefix}{call}) != unit"),
            ] {
                let suite = format!(
                    r#"contract C {{ pub fn ping() {{}} }}
                    test "invalid helper" {{ {body} }}"#
                );
                assert!(run_tests(&suite).is_err(), "{body}");
            }
        }
    }
    // Ordinary methods can still have these ABI names.
    let suite = r#"contract C {
        pub view fn vec(n: u32) -> [u32] { return [n] }
        pub view fn tuple(n: u32) -> (u32,) { return (n,) }
        pub view fn events() -> u32 { return 1 }
        pub view fn to_xdr() -> u32 { return 3 }
        pub view fn values() -> [Any] { return interop::values(to_xdr()) }
    }
    test "names" {
        assert vec(1) == [1]
        assert tuple(2) == (2,)
        assert events() == 1
        assert events == []
        assert values() == [3]
        assert env::to_xdr(1) == hex("0000000300000001")
    }"#;
    assert_eq!(run_tests(suite).unwrap(), 1);
}

#[test]
fn scoped_authorization_checks_the_source_before_literal_folding() {
    let scope = |arg: &str| {
        compile(&format!(
            "contract C {{ const LIMIT = 5i128
            pub fn f(who: Address, n: u32) {{
                let local = n
                auth who for ({arg})
            }} }}"
        ))
    };
    scope("n, 1u256, -1i32, true, 'ok', \"hi\"").unwrap();
    assert_eq!(scope("n, LIMIT").unwrap(), scope("n, 5i128").unwrap());
    for arg in [
        "LIMIT as i256",
        "1u32 as i128",
        "1u32 as u256",
        "1u32 as u128",
        "n + 1",
        "local",
    ] {
        assert!(
            scope(arg)
                .unwrap_err()
                .contains("scope requires parameters, constants or literals"),
            "{arg}"
        );
    }
}

#[test]
fn lossless_literal_casts_emit_the_destination_constant() {
    for (value, from, to) in [
        ("4294967295", "u32", "i128"),
        ("4294967295", "u32", "u256"),
        ("4294967295", "u32", "i256"),
        ("-2147483648", "i32", "i128"),
        ("-2147483648", "i32", "i256"),
        ("18446744073709551615", "u64", "i128"),
        ("-9223372036854775808", "i64", "i256"),
        ("-170141183460469231731687303715884105728", "i128", "i256"),
        ("340282366920938463463374607431768211455", "u128", "u256"),
    ] {
        let wasm = |expr: &str| {
            compile(&format!(
                "contract C {{ pub fn f() -> {to} {{ return {expr} }} }}"
            ))
            .unwrap()
        };
        assert_eq!(
            wasm(&format!("({value}{from}) as {to}")),
            wasm(&format!("{value}{to}")),
            "{from} as {to}"
        );
    }
}

#[test]
fn checked_casts_and_fold_literals_follow_their_source_types() {
    let source = r#"contract Scale {
        record Frame { old: [u128], length: i64 }
        instance calls: u32
        fn next() -> u32 {
            let n = (read calls ?? 0) + 1
            write calls = n
            return n
        }
        pub fn once() -> u128 { return next() as u128 }
        pub view fn size(v: [u128], n: i64) -> (u128, u128) {
            let f = Frame(old: v, length: n)
            return (f.old.length as u128, f.length as u128)
        }
        pub view fn big(n: u64) -> u256 { return n as u256 }
        pub view fn wide(n: i32) -> i128 { return n as i128 }
        pub view fn signed256(n: i32) -> i256 { return n as i256 }
        pub view fn unsigned256(n: u32) -> u256 { return n as u256 }
        pub view fn positive256(n: u32) -> i256 { return n as i256 }
        pub view fn checked256(n: i32) -> u256 { return n as u256 }
        pub view fn direct(n: u32) -> u128 { return n as u128 }
        pub view fn negative() -> u128 { return (-1i32) as u128 }
        pub view fn narrow() -> u128 { return 340282366920938463463374607431768211456u256 as u128 }
        pub view fn small(n: u64) -> i32 { return n as i32 }
        pub view fn unsigned(n: i32) -> u32 { return n as u32 }
        view fn adjust(a: [u128], x: u128, i: u32) -> [u128] {
            return a.append(x + i as u128)
        }
        view fn save(a: [u32: u128], x: u128, i: u32) -> [u32: u128] {
            return a.with(i, x)
        }
        pub view fn values(v: [u128]) -> [u128] { return fold(v, [], adjust) }
        pub view fn empty() -> [u128] { return fold([], [], adjust) }
        pub view fn selected() -> u128 { return fold([2, 3], [:], save)[1] ?? 0 }
    }
    test "callback context and conversion boundaries" {
        assert once() == 1u128
        assert once() == 2u128
        assert size([1u128], 5i64) == (1u128, 5u128)
        assert fails(size([], -1i64)) != unit
        assert big(18446744073709551615u64) == 18446744073709551615u256
        assert wide(-2147483648i32) == -2147483648i128
        assert signed256(-2147483648i32) == -2147483648i256
        assert unsigned256(4294967295) == 4294967295u256
        assert positive256(4294967295) == 4294967295i256
        assert fails(checked256(-1i32)) != unit
        assert direct(4294967295) == 4294967295u128
        assert fails(negative()) != unit
        assert fails(narrow()) != unit
        assert small(2147483647u64) == 2147483647i32
        assert fails(small(2147483648u64)) != unit
        assert unsigned(0i32) == 0
        assert fails(unsigned(-1i32)) != unit
        assert values([4u128, 5u128]) == [4u128, 6u128]
        assert values([]) == []
        assert empty() == []
        assert selected() == 3u128
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        "fold(v, [], save)",
        "fold(v, [] as [u32], adjust)",
        "fold([1u32], [], adjust)",
        "fold([], [], unknown)",
        "fold(v, [true], adjust)",
        "fold(v, [], next)",
    ] {
        assert!(
            compile(&source.replace("fold(v, [], adjust)", bad)).is_err(),
            "{bad}"
        );
    }
    for bad in ["[]", "[:]", "true as u128", "[] as u128"] {
        assert!(
            compile(&format!(
                "contract Bad {{ pub fn f() {{ let x = {bad} }} }}"
            ))
            .is_err()
        );
    }
}

#[test]
fn only_the_innermost_minus_is_part_of_a_signed_literal() {
    let source = r#"contract Negate {
        pub fn small() -> i32 { return -(-1i32) }
        pub fn word() -> i64 { return --1i64 }
        pub fn wide() -> i128 { return -(-0x1i128) }
        pub fn huge() -> i256 { return ---1i256 }
        pub fn inferred() -> i128 { return -(-1) }
        pub fn min() -> i32 { return -2147483648i32 }
        pub fn overflow() -> i32 { return -(-2147483648i32) }
        pub fn negate(x: i32) -> i32 { return -x }
    }
    test "negation" {
        assert small() == 1i32
        assert word() == -(-1i64)
        assert wide() == 1i128
        assert huge() == -1i256
        assert inferred() == 1i128
        assert min() == -2147483648i32
        assert env::fails(overflow()) == env::fails(negate(-2147483648i32))
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    assert!(compile(&source.replace("-(-1i32)", "-(-1u32)")).is_err());
}

#[test]
fn expected_types_reach_match_arms_bindings_and_required_values() {
    let source = r#"contract Context {
        errors { Missing = 9 }
        union Choice { Empty, Amount(u64), Pair(u64, u64) }
        pub view fn literal_first(o: u64?) -> u64 {
            return match o { None => 0, Some(x) => x }
        }
        pub view fn negative(o: i128?) -> i128 {
            let n: i128 = match o { None => -1, Some(x) => x }
            return n
        }
        pub view fn list(o: u64?) -> [u64] {
            return match o { None => [], Some(x) => [x, 2] }
        }
        pub view fn table(o: u64?) -> [Symbol: u64] {
            return match o { None => [:], Some(x) => ['a': x] }
        }
        pub view fn nested(c: Choice, w: bool) -> u64? {
            return match c {
                Empty => none,
                Amount(x) => if w { some(1) } else { some(x) },
                Pair(a, _b) => some(a)
            }
        }
        pub view fn bound() -> u64 { return (let a = 1; let b = a + 1; 7) }
        pub view fn required(o: u64?, w: bool) -> u64 {
            return require (if w { some(0) } else { o }) else Missing
        }
        pub view fn defaulted(o: u64?, w: bool) -> u64 {
            return (if w { some(4) } else { o }) ?? match o { None => 6, Some(x) => x }
        }
        pub view fn kept(o: u32?) -> u32? {
            let saved: [u32: u32?] = [1: o]
            return saved[1] ?? some(8)
        }
        pub view fn combined(o: u64?) -> [u64] {
            return (let seed = 3u64; match o { None => [], Some(x) => [1, x, seed] })
        }
    }
    test "expected types" {
        assert literal_first(unit) == 0u64
        assert literal_first(5u64) == 5u64
        assert negative(unit) == -1i128
        assert negative(4i128) == 4i128
        assert list(unit) == []
        assert list(1u64) == [1u64, 2u64]
        assert table(unit) == [:]
        assert table(6u64) == ['a': 6u64]
        assert nested(Choice.Empty, true) == unit
        assert nested(Choice.Amount(8u64), true) == 1u64
        assert nested(Choice.Amount(8u64), false) == 8u64
        assert nested(Choice.Pair(9u64, 2u64), false) == 9u64
        assert bound() == 7u64
        assert required(unit, true) == 0u64
        assert required(3u64, false) == 3u64
        assert required(unit, false) fails Missing
        assert defaulted(unit, true) == 4u64
        assert defaulted(unit, false) == 6u64
        assert defaulted(5u64, false) == 5u64
        assert kept(unit) == unit
        assert kept(3) == 3
        let fallback: u64 = defaulted(5u64, false) ?? 1
        assert fallback == 5u64
        let missing: u64 = none ?? 1
        assert missing == 1u64
        assert combined(unit) == []
        assert combined(2u64) == [1u64, 2u64, 3u64]
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);

    // Inferred and explicitly suffixed literals are the same program.
    for (inferred, explicit) in [
        ("None => 0,", "None => 0u64,"),
        ("None => -1,", "None => -1i128,"),
        ("some(1)", "some(1u64)"),
        ("a + 1; 7)", "a + 1; 7u64)"),
        ("some(0)", "some(0u64)"),
        ("some(4)", "some(4u64)"),
        ("None => 6,", "None => 6u64,"),
    ] {
        let changed = source.replace(inferred, explicit);
        assert_ne!(changed, source, "{inferred}");
        assert_eq!(
            compile(source).unwrap(),
            compile(&changed).unwrap(),
            "{inferred}"
        );
    }

    // Context supplies missing types. It never converts typed values.
    for (good, bad, expected) in [
        ("None => 0,", "None => 0u32,", "expected u32, found u64"),
        (
            "None => 0,",
            "None => -1,",
            "negation requires a signed integer",
        ),
        ("a + 1; 7)", "a + 1; b)", "expected u64, found u32"),
        ("some(0)", "some(0u32)", "expected u32?, found u64?"),
        ("some(4)", "some(4u32)", "expected u32?, found u64?"),
        ("None => 6,", "None => 6u32,", "expected u32, found u64"),
        ("[x, 2]", "[true]", "expected [u64], found [bool]"),
    ] {
        let changed = source.replace(good, bad);
        assert_ne!(changed, source, "{good}");
        let error = compile(&changed).unwrap_err();
        assert!(error.contains(expected), "{bad}: {error}");
    }
    // Without an expected type, the first value arm still decides.
    assert!(
        compile(
            "contract Bad { pub fn f(o: u64?) { let n = match o { None => 0, Some(x) => x } } }"
        )
        .unwrap_err()
        .contains("expected u32, found u64")
    );
}

#[test]
fn operations_have_one_spelling_and_leave_other_names_free() {
    let contract = |ty: &str, result: &str, body: &str| {
        format!("contract Forms {{ pub view fn f(x: {ty}) -> {result} {{ return {body} }} }}")
    };
    for (name, ty, result, removed, current) in [
        ("wide", "u32", "i128", "wide(x)", "x as i128"),
        ("as_u32", "i128", "u32", "as_u32(x)", "x as u32"),
        ("as_i32", "i128", "i32", "as_i32(x)", "x as i32"),
        ("as_u64", "i128", "u64", "as_u64(x)", "x as u64"),
        ("as_i64", "i128", "i64", "as_i64(x)", "x as i64"),
        ("as_u128", "i128", "u128", "as_u128(x)", "x as u128"),
        ("as_i128", "u128", "i128", "as_i128(x)", "x as i128"),
        ("as_u256", "u128", "u256", "as_u256(x)", "x as u256"),
        ("as_i256", "i128", "i256", "as_i256(x)", "x as i256"),
        ("narrow_u128", "u256", "u128", "narrow_u128(x)", "x as u128"),
        ("narrow_i128", "i256", "i128", "narrow_i128(x)", "x as i128"),
        ("concat", "[u64]", "[u64]", "concat(x, [1])", "x ++ [1]"),
        ("push", "[u64]", "[u64]", "push(x, 1)", "x.append(1)"),
        (
            "vec_set",
            "[u64]",
            "[u64]",
            "vec_set(x, 0, 1)",
            "x.with(0, 1)",
        ),
        (
            "put",
            "[u32: u64]",
            "[u32: u64]",
            "put(x, 0, 1)",
            "x.with(0, 1)",
        ),
        (
            "set_byte",
            "Bytes",
            "Bytes",
            "set_byte(x, 0, 1)",
            "x.with(0, 1)",
        ),
        ("byte_at", "Bytes", "u32", "byte_at(x, 0)", "x[0]"),
        ("get", "[u64]", "u64", "get(x, 0)", "x[0]"),
        ("get", "[u32: u64]", "u64", "get(x, 0) ?? 1", "x[0] ?? 1"),
        ("len", "[u64]", "u32", "len(x)", "x.length"),
        ("contains", "[u64]", "bool", "contains(x, 1)", "1 in x"),
    ] {
        compile(&contract(ty, result, current)).unwrap();
        let error = compile(&contract(ty, result, removed)).unwrap_err();
        let expected = format!("unknown function `{name}`");
        assert!(error.contains(&expected), "{removed}: {error}");
    }

    // A helper with one of these names never changes what syntax means.
    let source = r#"contract Names {
        view fn get(v: [u32], i: u32) -> u32 { return 100 + v[i] }
        view fn len(v: [u32]) -> u32 { return 100 + v.length }
        view fn wide(n: u32) -> i128 { return 100i128 + n as i128 }
        view fn contains(v: [u32], n: u32) -> bool { return !(n in v) }
        pub view fn helpers(v: [u32]) -> (u32, u32, i128, bool) {
            return (get(v, 0), len(v), wide(v[0]), contains(v, 3))
        }
        pub view fn syntax(v: [u32]) -> (u32, u32, i128, bool) {
            return (v[0], v.length, v[0] as i128, 3 in v)
        }
    }
    test "names" {
        assert helpers([3, 4]) == (103, 102, 103i128, false)
        assert syntax([3, 4]) == (3, 2, 3i128, true)
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);

    for body in ["x ++ x", "x ++ [1]"] {
        assert!(
            compile(&contract("u32", "u32", body))
                .unwrap_err()
                .contains("`++` expects bytes or vectors")
        );
    }
    assert!(
        compile(&contract("[u32]", "u32", "x[0u64]"))
            .unwrap_err()
            .contains("expected a u32 index")
    );
    assert!(compile(&contract("bool", "i128", "x as i128")).is_err());
}

#[test]
fn cast_operands_bind_before_arithmetic_and_keep_their_width() {
    let source = r#"contract Casts {
        pub view fn scaled(n: u32, x: i128) -> i128 { return x - n as i128 * 2i128 }
        pub view fn negated(n: i32) -> i128 { return -n as i128 }
        pub view fn chained(n: i128) -> u32 { return n as u128 as i128 as u32 }
        pub view fn summed(n: u32) -> i128 { return (n + 1) as i128 }
    }
    test "casts" {
        assert scaled(3, 10i128) == 4i128
        assert negated(-2147483648i32) == 2147483648i128
        assert chained(7i128) == 7
        assert fails(chained(-1i128)) != unit
        assert fails(summed(4294967295)) != unit
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
}

#[test]
fn test_record_length_is_a_field_but_map_length_counts_entries() {
    let source = r#"contract Values {
        struct Item { length: u32 }
        struct Boxed { item: Item }
        struct Pair(u32, Item)
        union Change { Set(Item), Clear }
        interface Feed { fn load() -> Boxed }
        instance stored: Boxed
        pub view fn item() -> Item { return Item(length: 99) }
        pub view fn count(x: Item) -> u32 { return x.length }
        pub view fn scores() -> [Symbol: u32] { return ['length': 99] }
    }
    test "length" {
        let first = try item()
        assert first.length == 99
        assert try_call('item').length == 99
        assert invoke_at(self, 'item').length == 99
        let row = Item(length: 99)
        let boxed = Boxed(item: row)
        let items = [row]
        let map = ['length': 99]
        let typed: Item = map
        let untyped: [Symbol: u32] = row
        assert count(row) == 99
        assert Item(length: 99).length == 99 && row.length == 99
        assert boxed.item.length == 99 && items[0].length == 99
        assert typed.length == 99 && untyped.length == 1
        assert item().length == 99
        assert map.length == 1 && map['length'] == 99
        assert scores().length == 1 && scores()['length'] == 99
        assert collect(2, i, Item(length: i + 3))[1].length == 4
        assert (if true { row } else { map }).length == 99
        let mixed = [map, row]
        assert mixed[0].length == 1 && mixed[1].length == 99
        assert mixed.with(0, row)[0].length == 99
        assert (mixed ++ [row])[2].length == 99
        let catalog = ['a': row, 'b': map]
        assert catalog['a'].length == 99 && catalog['b'].length == 1
        assert catalog.with('b', row)['b'].length == 99
        assert (catalog['c'] ?? item()).length == 99
        assert [unit, row][1].length == 99
        assert [].append(row)[0].length == 99
        assert unordered([row, map])[0].length == 99
        assert unordered([row, map])[1].length == 1
        assert [row, ['length': 5, 'x': 3]][1].length == 2
        let optional: Item? = map
        assert (optional ?? map).length == 99
        let pair: (Item, [Symbol: u32]) = (map, row)
        assert pair[0].length == 99 && pair[1].length == 1
        assert Pair(0, row)[1].length == 99
        assert Change.Set(row)[1].length == 99
        let declared: [Symbol: [Boxed]] = ['a': [boxed]]
        assert declared['a'][0].item.length == 99
        setup stored = boxed
        assert inspect(stored).item.length == 99
        let user = address(3)
        mock call Feed(user).load() => boxed
        let result = call Feed(user).load()
        assert result.item.length == 99
    }
    test "parameter" (row: Item) { assert row.length == count(row) }"#;
    assert_eq!(run_tests(source).unwrap(), 2);
}

#[test]
fn test_indexing_obeys_local_scope_before_storage_context() {
    let contract = r#"contract Ledger {
        persistent balances[k: u64]: u32 key ['balance', k]
        instance items: [u32]
        pub fn snapshot() -> [u32: u32] { return [:] }
    }"#;
    let test = |body: &str| {
        format!(
            r#"{contract}
        test "lookup" {{
            init()
            setup balances[0] = 42
            {body}
        }}"#
        )
    };
    run_tests(&test(
        r#"
        let items = [7]
        assert items[0] == 7
        for i in 2 {
            let balances = [balances[0], i]
            assert balances[0] == 42 && balances[1] == i
        }
        assert balances[0] == 42
        let balances = snapshot()
        assert balances[0] == unit
    "#,
    ))
    .unwrap();
    for index in [
        "for balances in 1 { assert balances[0] == 42 }",
        "assert collect(1, balances, balances[0]) == [42]",
    ] {
        let error = run_tests(&test(index)).unwrap_err();
        assert!(error.contains("invalid collection index"), "{error}");
    }
    let property = test("assert balances[0] == 42")
        .replace("test \"lookup\"", "test \"lookup\" (balances: u32)");
    assert!(
        run_tests(&property)
            .unwrap_err()
            .contains("invalid collection index")
    );
}

#[test]
fn test_expressions_index_and_measure_like_contract_code() {
    let source = r#"contract Values {
        pub view fn noop() {}
        pub view fn repeated() -> [Symbol: u32] { return ['a': 7, 'a': 11] }
    }
    test "values" {
        noop()
        let rows = [5, 6]
        let scores = ['a': 7, 'b': unit]
        assert rows[1] == 6 && rows.length == 2
        assert hex("0a0b")[1] == 11 && hex("0a0b").length == 2
        assert scores['a'] == 7 && scores.length == 2
        assert scores['missing'] == unit
        assert (scores['missing'] ?? 9) == 9
        assert (scores['b'] ?? 9) == unit
        assert ([unit][0] ?? 9) == 9
        assert repeated() == ['a': 7, 'a': 11]
        assert repeated()['a'] == 11
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for (bad, message) in [
        ("rows[2] == 6", "index out of range"),
        ("hex(\"0a\")[1] == 6", "byte index out of bounds"),
        ("rows['a'] == 6", "invalid collection index"),
        ("len(rows) == 2", "len"),
        ("get(rows, 1) == 6", "get"),
        ("env::len(rows) == 2", "unknown test helper `env::len`"),
    ] {
        let error = run_tests(&source.replace("rows[1] == 6", bad)).unwrap_err();
        assert!(error.contains(message), "{bad}: {error}");
    }
}

#[test]
fn storage_defaults_distinguish_missing_keys_from_stored_none() {
    let source = r#"contract Options {
        persistent saved[k: u32]: u32? key ['saved', k]
        instance first: u32?
        pub view fn get(k: u32) -> u32? { return read saved[k] ?? some(9) }
        pub fn clear() { write saved[0] = none; write first = none }
    }
    test "storage membership" {
        assert get(0) == 9
        assert (saved[0] ?? some(9)) == get(0)
        assert (inspect(first) ?? 9) == 9
        clear()
        assert get(0) == unit
        assert (saved[0] ?? some(9)) == get(0)
        assert (require saved[0] else trap) == unit
        assert (inspect(first) ?? (1 / 0)) == unit
        assert (saved[1] ?? 9) == 9
        setup saved[0] = some(3)
        assert (saved[0] ?? 9) == 3
    }"#;
    run_tests(source).unwrap();
}

#[test]
fn nested_declarations_propagate_context_and_keep_source_spelling() {
    let source = r#"contract Values {
        struct Batch { rows: [(u64, bool): [i128?]] }
        persistent saved[k: (u64, bool)]: Batch key ['saved', k]
        fn rows(b: Batch) -> [(u64, bool): [i128?]] { return b.rows }
        pub fn save() -> [(u64, bool): [i128?]] {
            let b = Batch(rows: [(1, true): [some(2), none], (3, false): []])
            write saved[(1, true)] = b
            return rows(read saved[(1, true)] else trap)
        }
    }
    test "nested literals" {
        let expected: [(u64, bool): [i128?]] = [(1, true): [some(2), none], (3, false): []]
        assert save() == expected
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    let bad = source.replace("return b.rows", "return [:] as [(u64, bool): [(Any,)]]");
    assert!(
        compile(&bad)
            .unwrap_err()
            .contains("expected [(u64, bool): [i128?]], found [(u64, bool): [(Any,)]]")
    );
}

#[test]
fn test_options_apply_context_before_erasing_the_wrapper() {
    let source = r#"contract Options {
        persistent saved[k: u64?]: [i128?] key ['saved', k]
        pub fn noop() {}
    }
    test "typed option literals" {
        let values: [i128?] = [some(2), none]
        assert values == [2i128, unit]
        noop()
        setup saved[some(3)] = [some(-4), none]
        assert saved[some(3)] == [-4i128, unit]
    }"#;
    run_tests(source).unwrap();
    assert!(
        run_tests(&source.replace("some(2)", "some(2u32)"))
            .unwrap_err()
            .contains("expected [i128?]")
    );
}

#[test]
fn option_context_does_not_retype_arguments_to_a_public_some_method() {
    let source = r#"contract Options {
        pub view fn some(n: u32) -> u64? { return none }
    }
    test "typed method call" {
        let values: [u64?] = [some(1)]
        assert values == [unit]
    }"#;
    run_tests(source).unwrap();
}

#[test]
fn optional_suffixes_count_toward_depth_on_both_sides_of_a_map() {
    let ty = "[[[[[u32]]]]]";
    for map in [format!("[{ty}: bool]"), format!("[bool: {ty}]")] {
        let source = format!("contract C {{ pub fn f(x: {map}?) {{}} }}");
        compile(&source).unwrap();
        assert!(
            compile(&source.replace("u32", "u32?"))
                .unwrap_err()
                .contains("collection type nested too deeply")
        );
    }
}

#[test]
fn native_collections_are_typed_and_fallbacks_are_lazy() {
    let source = r#"contract Inventory {
        record Quote { amount: i128, id: u32 }
        instance touches: u32
        fn miss() -> i128 {
            write touches = (read touches ?? 0)+1
            return -1
        }
        pub fn price(k: Symbol, supplied: i128?) -> (i128, u32) {
            let prices: [Symbol: i128] = ['a': 4, 'b': 7]
            let next = prices.with('a', 5)
            let ids: [u32] = []
            let sequence = ids.append(1).with(0, 3) ++ [4]
            check sequence.length == 2 && 3 in sequence && 'a' in next else trap
            let amount = supplied ?? (next[k] ?? miss())
            let q = Quote(amount: amount, id: sequence[0])
            return (q.amount, q.id)
        }
        pub view fn checked(n: i128) -> u64 { return n as u64 }
        pub view fn bytes_at(data: Bytes) -> u32 { return data.with(1, 42)[1] }
    }
    test "use each fallback only on a miss" {
        let expected: [i128] = [4, 7]
        assert expected == [4i128] ++ [7i128]
        assert 7i128 in expected && expected.with(0, 1i128)[0] == 1i128
        assert price('a', none) == (5i128,3)
        assert price('missing', 9i128) == (9i128,3)
        assert inspect(touches) == unit
        assert price('missing', none) == (-1i128,3)
        assert inspect(touches) == 1
        assert checked(2i128) == 2u64
        assert fails(checked(-1i128)) != unit
        assert bytes_at(hex("abcd")) == 42
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        source.replace("'b': 7", "'b': 7u32"),
        source.replace("ids.append(1)", "ids.append(false)"),
        source.replace("n as u64", "n as Address"),
        source.replace("[]", "empty_vec::<u32>()"),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn scoped_authorization_encodes_the_declared_subcall() {
    let src = r#"contract A {
        use "soro/invocation"
        interface C { fn collect(owner: Address, n: i128) }
        pub fn allow(target: Address, n: i128) {
            authorize call C(target).collect(self, n)
        }
    }"#;
    let explicit=src.replace("authorize call C(target).collect(self, n)",
        "interop::authorize_calls(interop::values(interop::values('Contract', SubContractInvocation(context: ContractContext(contract: target, fn_name: 'collect', args: interop::values(self,n)), sub_invocations: interop::values()))))");
    assert_eq!(compile(src).unwrap(), compile(&explicit).unwrap());
    assert!(compile(&src.replace("collect(self, n)", "collect(n, self)")).is_err());
}

#[test]
fn typed_scenarios_preserve_exact_observations_and_mock_order() {
    let suite = r#"contract Ledger {
        persistent counts[account: Address]: u64 key ['C', account]
        interface Feed { fn quote(n: u32) -> u32 }
        errors { Empty = 9 }
        event Added('add') { topic owner: Address, count: u64, previous: u64? }
        pub fn add(owner: Address, n: u64) {
            auth owner
            check n > 0 else Empty
            let next=(read counts[owner] ?? 0)+n
            write counts[owner]=next
            emit Added(owner,next,none)
        }
        pub view fn unordered() -> u32 { return 7 }
    }
    test "storage, authorization and events" {
        let user=address(2)
        init()
        mock auth
        ledger(sequence: 500, timestamp: 1000)
        setup counts[user] = 3
        add(user, 4u64)
        assert auths == [user authorizes self.add(user,4u64)]
        assert events == [Added(user,7u64,none)]
        assert counts[user] == 7u64
        assert add(user,0u64) fails Empty
        assert try add(user,0u64) == error(Empty)
        assert unordered() == 7 && env::unordered([4,3]) == [3,4]
        mock call Feed(user).quote(7) => 4
        assert call Feed(user).quote(7) == 4
    }"#;
    assert_eq!(run_tests(suite).unwrap(), 1);
    for (from, to) in [
        ("counts[user] = 3", "counts[user] = false"),
        ("fails Empty", "fails 8"),
        ("[Added(user,7u64,none)]", "[]"),
        ("self.add(user,4u64)", "self.add(user,5u64)"),
        ("quote(7) => 4", "quote(7) => true"),
        ("quote(7) => 4", "quote(6) => 4"),
    ] {
        assert!(run_tests(&suite.replace(from, to)).is_err(), "{to}");
    }
}

#[test]
fn expression_depth_includes_else_if_and_composed_chains() {
    let check = |expr: &str| {
        compile(&format!(
            "contract C {{ pub fn f() -> u32 {{ return {expr} }} }}"
        ))
    };
    let arm = "if false { 1 } else ";
    assert!(check(&format!("{}{{ 2 }}", arm.repeat(8))).is_ok());
    for expression in [
        format!("{}{{ 2 }}", arm.repeat(80)),
        format!("(1{}){}", " + 1".repeat(40), " + 1".repeat(40)),
    ] {
        assert!(
            check(&expression)
                .unwrap_err()
                .contains("expression too deeply nested")
        );
    }
}

#[test]
fn repeated_deposits_and_skipped_fallbacks() {
    let source = r#"contract Balances {
        instance reads: u32
        persistent funds[id: u32]: u32 key ['funds', id]
        fn key() -> u32 {
            write reads = (read reads ?? 0) + 1
            return 7
        }
        pub fn deposit(n: u32) -> u32 {
            let next = (read funds[key()] ?? 0) + n
            write funds[7] = next
            return read funds[7] ?? 1 / 0
        }
        pub fn counted() -> u32 { return read reads else trap }
    }
    test "two deposits" {
        assert deposit(8) == 8
        assert deposit(3) == 11
        assert counted() == 2
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        source.replace("read funds[key()] ?? 0", "funds[key()] ?? 0"),
        source.replace("write funds", "funds"),
        source.replace("reads", "instance"),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn records_branches_and_numeric_boundaries() {
    let source = r#"contract Probe {
    const STEP = 0x10
    instance balance: u32
    struct Payment { amount: u32, fee: u32 }
    enum Rate: u32 { Low = 1, High = 42 }
    errors { Bad = 1 }
    pub fn deposit() -> u32 {
        let old = Payment(amount: read balance ?? 0, fee: 1)
        let next = Payment(amount: old.amount + STEP, ..old)
        write balance = next.amount
        return next.amount
    }
    pub fn early(n: u32) -> u32 {
        if n == 0 { return 7 } else if n == 1 { return 9 }
        return n % 2
    }
    pub fn option(n: u32?) -> u32 {
        return match n { Some(x) => x, None => fail Bad, }
    }
    pub fn rate(n: Rate) -> u32 { return match n { Low => 1, High => 42 } }
    pub fn rem() -> i128 { return -7i128 % 3i128 }
    pub fn remu() -> u128 { return 7u128 % 3u128 }
    pub fn big() -> u64 { return 123u64 }
    pub fn minimum() -> i128 { return -170141183460469231731687303715884105728i128 % -1i128 }
    pub fn negate(n: i32) -> i32 { return -n }
    pub fn text() -> String { return "abc\"\n" }
}
test "effects" {
    assert deposit() == 16
    assert deposit() == 32
    assert early(0) == 7 && early(1) == 9 && early(22) == 0
    assert option(8) == 8
    assert env::fails(option(unit)) == env::error(1)
    assert rate(42) == 42
    assert rem() < 0i128
    assert remu() == 1u128
    assert big() == 123u64
    assert minimum() == 0i128
    assert negate(1_000i32) == -1000i32
    assert 0x10u32 / 2 * 3 - 4 == 20
    assert text() == "abc\"\n"
}
"#;
    assert_eq!(run_tests(source).unwrap(), 1);
    for bad in [
        source.replace("amount: old.amount + STEP, ..old", "old.amount, old.fee"),
        source.replace("..old", "amount: 4"),
        source.replace("return 7", "return 7; return 8"),
        source.replace("return next.amount", "return next.amount; deposit(2)"),
    ] {
        assert!(compile(&bad).is_err());
    }
}

#[test]
fn syntax_errors_are_not_silent_reinterpretations() {
    for body in [
        "let a = 1 let b = 2",
        "let a = f\n(1)",
        "let v = empty()",
        "let n = 5u32u32",
        "let n = 20 / 2; let n = 1",
        "let x = \"\\x\"",
        "let y = read_or(slot)",
    ] {
        let source = format!(
            "contract C {{ fn empty() {{}} fn f(n:u32)->u32 {{ return n }} pub fn test_it() {{ {body} }} }}"
        );
        assert!(compile(&source).is_err(), "{body}");
    }
    let source = "contract C { pub fn sum(n:u32,) -> u32 { let x = n; return x + 1 } }";
    let formatted = soro::format_source(source).unwrap();
    assert!(formatted.contains("n;\n"));
    assert_eq!(soro::format_source(&formatted).unwrap(), formatted);
    assert_eq!(compile(source), compile(&source.replace(';', "/*\n*/")));
}

#[test]
fn fixture_order_and_helper_names_are_explicit() {
    let src = r#"contract C { pub fn unordered() -> [u32] { return [4, 5] } }
        fixture other { pub fn unordered() -> [u32] { return [5] } }
        test "override" with other { assert unordered() == [5] }
        test "regular" { assert unordered() == env::unordered([5, 4]) }"#;
    assert_eq!(run_tests(src).unwrap(), 2);
    assert!(run_tests(&src.replace("with other", "with missing")).is_err());
}

#[test]
fn malformed_constructors_and_capture_are_rejected() {
    for source in [
        "contract C { pub fn bad() -> u32 { return empty_map::<u32>() } }",
        "contract C { pub fn bad() -> u32 { return empty_map::<u32,u32,u32>() } }",
        "contract C { fn f(n:u32) {} pub fn bad() { f(..x) } }",
        "contract C { fn f(n:u32) {} pub fn bad() { f(n: 1) } }",
        "contract C { fn f() {} pub fn bad() { f\n() } }",
        "contract C { errors { trap = 4 } pub fn bad() {} }",
        "contract C { fn v() {} pub fn bad() { _ = (v(),) } }",
        "contract C { const LIMIT = 9; pub fn bad(n:u32?) -> u32 { return match n { Some(LIMIT) => LIMIT, None => 0 } } }",
        "contract C { fn reverse(x:Bytes)->Bytes { return x } pub fn bad(x:Bytes)->Bytes { return reverse(x) } }",
        "contract C { fn index_of(v:[u32], i:u32)->u32? { return none } pub fn bad(v:[u32])->u32 { return index_of(v, 1) ?? 0 } }",
        "contract C { group mint { mint } pub fn mint() {} }",
    ] {
        assert!(compile(source).is_err(), "{source}");
    }
}

#[test]
fn declared_values_cross_the_test_boundary() {
    let source = r#"contract C {
        enum State { Ready, Pending }
        union Rate { Fixed(u32), Missing }
        struct Quote { state: State, rate: Rate }
        errors { Invalid = 77 }
        pub fn fee(q: Quote) -> u32 {
            check q.state == State.Ready else Invalid
            return match q.rate { Fixed(n) => n, Missing => fail Invalid }
        }
    }
    test "named inputs" {
        assert fee(Quote(state: State.Ready, rate: Rate.Fixed(7))) == 7
        assert env::fails(fee(Quote(state: State.Pending, rate: Rate.Missing))) == env::error(Invalid)
    }"#;
    assert_eq!(run_tests(source).unwrap(), 1);
}
#[test]
fn comparisons_require_explicit_grouping_and_suffixes_must_fit() {
    for expr in ["1 < 2 == true", "true == 1 < 2", "1 == 2 != false"] {
        let src = format!("contract C {{ pub fn f() -> bool {{ return {expr} }} }}");
        assert!(
            soro::compile(&src)
                .unwrap_err()
                .contains("chained comparisons")
        );
    }
    soro::compile("contract C { pub fn f() -> bool { let x: bool = (1 < 2) == true; return x } }")
        .unwrap();
    soro::compile("contract C { pub fn f() -> [u32] { let xs: [u32] = []; return xs } }").unwrap();
    for literal in ["4294967296u32", "2147483648i32", "18446744073709551616u64"] {
        let src =
            format!("contract C {{ pub fn f() {{}} spec {{ f() {{ ensures {literal} > 0 }} }} }}");
        assert!(soro::compile(&src).unwrap_err().contains("literal"));
    }
}

#[test]
fn test_expressions_cannot_ignore_predicates_or_mix_integer_tags() {
    let suite = |steps: &str| {
        format!(
            r#"contract C {{
        const ONE = 1
        pub fn f() -> u32 {{ return ONE }}
    }}
    test "checks" {{ {steps}; assert f() == ONE }}"#
        )
    };
    for (steps, reason) in [
        ("f() == 2", "unused test expression"),
        ("false", "unused test expression"),
        ("f()", "unused test result"),
        ("assert f() == 1u64", "cannot compare"),
        ("assert f() != 1i32", "cannot compare"),
        ("assert f() < 6u64", "cannot compare u32 and u64"),
        ("assert 2u64 >= f()", "cannot compare u64 and u32"),
        (
            "assert 1 < true",
            "ordering requires values of the same kind",
        ),
        ("assert !(f() == 1u64)", "cannot compare"),
        ("let x: u64 = f()", "expected u64"),
        ("let x: [u32] = [1, 1u64]", "expected [u32]"),
        ("for i in 1 { assume true; assert true }", "assume requires"),
    ] {
        let err = soro::run_tests(&suite(steps)).unwrap_err();
        assert!(err.contains(reason), "{steps}: {err}");
    }
    soro::run_tests(&suite(
        "_ = f(); let x: u32 = ONE; assert !env::same_value(x, 1u64)",
    ))
    .unwrap();
    let late = suite("mock auth; assume n > 0").replace("\"checks\" {", "\"checks\" (n: u32) {");
    assert!(
        soro::run_tests(&late)
            .unwrap_err()
            .contains("assumptions first")
    );
}

#[test]
fn test_observations_cannot_shadow_contract_constants() {
    for name in ["events", "auths"] {
        let src = format!(
            "contract C {{
                const {name} = 7
                pub fn f() -> u32 {{ return {name} }}
                spec {{ f() {{ ensures result == {name} }} }}
            }}"
        );
        let err = soro::compile(&src).unwrap_err();
        assert!(
            err.contains(&format!("invalid constant name `{name}`")),
            "{err}"
        );
        let src = src.replace(name, "SEVEN");
        soro::run_tests(&format!(
            "{src}\ntest \"observations\" {{ assert f() == SEVEN; assert {name} == [] }}"
        ))
        .unwrap();
    }
}

#[test]
fn test_membership_and_map_lookup_check_integer_tags() {
    let suite = |check: &str| {
        format!(
            r#"contract Collections {{
                pub fn ids() -> [u64] {{ return [5u64] }}
                pub fn scores() -> [u64: u32] {{ return [5u64: 7] }}
                pub fn optional() -> [u64?] {{ return [some(5u64), none] }}
            }}
            test "lookup" {{ assert {check} }}"#
        )
    };
    for check in [
        "!(5 in ids())",
        "!(5 in optional())",
        "!(5 in scores())",
        "(scores()[5] ?? 0) == 0",
    ] {
        let nonempty = suite(check);
        let empty = nonempty
            .replace("[5u64]", "[]")
            .replace("[5u64: 7]", "[:]")
            .replace("[some(5u64), none]", "[]");
        for source in [nonempty, empty] {
            let err = soro::run_tests(&source).unwrap_err();
            assert!(err.contains("cannot compare u64 and u32"), "{err}");
        }
    }
    let annotated = suite("!(5 in scores())").replace(
        "assert !(5 in scores())",
        "let x: [u64: u32] = [:]; assert !(5 in x)",
    );
    assert!(
        soro::run_tests(&annotated)
            .unwrap_err()
            .contains("cannot compare u64 and u32")
    );
    for check in [
        "5u64 in ids()",
        "5u64 in optional()",
        "none in optional()",
        "ids()[0] == 5u64",
        "5u64 in scores()",
        "scores()[5u64] == 7",
        "(scores()[6u64] ?? 0) == 0",
        "5u64 in [5, 5u64]",
        "!(6 in [5u64, 5])",
        "[5: 1, 5u64: 7][5u64] == 7",
    ] {
        soro::run_tests(&suite(check)).unwrap();
    }
}

#[test]
fn nested_integer_tags_cannot_turn_a_match_into_a_negative_assertion() {
    let suite = |check: &str| {
        format!(
            r#"contract Votes {{
        struct Vote {{ id: u64 }}
        union Choice {{ Yes(u32), No(u64) }}
        pub fn voted() -> [(Address, u64)] {{ return [(self, 5u64)] }}
        pub fn last() -> (Address, u64) {{ return (self, 5u64) }}
        pub fn totals() -> [(Address, u64): u32] {{ return [(self, 5u64): 7] }}
        pub fn pair() -> (Symbol, u64) {{ return ('a', 5u64) }}
        pub fn choices() -> [Choice] {{ return [Choice.Yes(1)] }}
    }}
    test "vote" {{
        init()
        let missing: [(Address, u64): u32] = [:]
        let votes: [Vote] = []
        assert {check}
    }}"#
        )
    };
    for check in [
        "last() != (self, 5)",
        "voted() != [(self, 5)]",
        "!(last() == (self, 5))",
        "totals() != [(self, 5): 7]",
        "['n': [5u64]] != ['n': [5]]",
        "(5,) < (5u64,)",
        "[6] < [5u64, 1u64]",
        "[5u64, 1u64] > [6]",
        "[6: 0] < [5u64: 0, 6u64: 0]",
        "([1], 5u64) != ([1, 2], 5)",
        "(Choice.Yes(1), 5u64) != (Choice.No(1u64), 5)",
        "(self, Choice.Yes(1), 5u64) != (self, Choice.No(1u64), 5)",
        "pair() != ('b', 5)",
        "!(('b', 5) in [pair()])",
        "['a', 5u64] != ['b', 5]",
        "('a', 5u64) != ('b', 5)",
        "Choice.Yes(1) != ['Yes', 1u64]",
        "[1: 5u64, 2: 6u64] != [0: 4u64, 2: 6]",
        "[1: 5u64, 2: 6u64] != [2: 6]",
        "[2: 6] != [1: 5u64, 2: 6u64]",
        "[1: 9u64, 2u64: 7] != [1u64: 9u64, 2u64: 7]",
        "[1: 0, 'z': 0] != [true: 0, 1u64: 0]",
        "[true: 0, 1u64: 0] != [1: 0, 'z': 0]",
        "[1: 'a', 2u64: 'b'] != [3u64: 'b', true: 'c']",
        "[1: 'a', 2u64: 'b'] != [3u64: 'b', 'k': 'c']",
        "!([1] in [[1u64], []])",
        "!([1: 5] in [[:], [1: 5u64]])",
        "!((self, 5) in [(self, 5u64)])",
        "!((self, 5) in [(self, 5u64), (address(2), 6u64)])",
        "!((self, 5) in [(address(2), 6u64), (self, 5u64)])",
        "([(self, 5u64): 7][(self, 5)] ?? 0) == 0",
        "([(self, 5u64): 7, (address(2), 6u64): 2][(self, 5)] ?? 0) == 0",
    ] {
        let error = run_tests(&suite(check)).unwrap_err();
        assert!(error.contains("cannot compare"), "{check}: {error}");
    }
    for check in [
        "!((self, 5) in voted())",
        "(totals()[(self, 5)] ?? 0) == 0",
        "(missing[(self, 5)] ?? 0) == 0",
        "!(['id': 5] in votes)",
    ] {
        let error = run_tests(&suite(check)).unwrap_err();
        assert!(
            error.contains("expected") && error.contains("lookup"),
            "{check}: {error}"
        );
    }
    for check in [
        "(self, 5u64) in voted()",
        "totals()[(self, 5u64)] == 7",
        "last() != (self, 6u64)",
        "Choice.Yes(1) != Choice.No(1u64)",
        "!(Choice.No(1u64) in choices())",
        "!(['No', 1u64] in choices())",
        "!(Choice.No(1u64) in [Choice.Yes(1): true])",
        "([Choice.Yes(1): true][Choice.No(1u64)] ?? false) == false",
        "[Choice.Yes(1): true] != [Choice.No(1u64): true]",
        "choices() != [Choice.No(1u64)]",
        "[5u64] < [5u64, 1u64]",
        "[5u64, 1u64] < [6u64]",
        "[5u64: 0, 6u64: 0] < [6u64: 0]",
        "['one': 5u64, 'two': 6] != ['two': 6]",
        "[1: 'a', 2u64: 'b'] != [2u64: 'b']",
        "[2u64: 'b'] != [1: 'a', 2u64: 'b']",
        "[1: 'a', 2u64: 'b'] != [1: 'a']",
        "[3u64: 'b'] != [1: 'a', 2u64: 'b']",
        "[1: 'a', 2u64: 'b'] != [4u64: 'x', true: 'y', 3: 'z']",
        "!([5] in [[5u64], [6, 7]])",
        "!([5] in [[6, 7], [5u64]])",
        "([[5u64]: 1, [6, 7]: 2][[5]] ?? 0) == 0",
        "!([1: 5] in [[1: 5u64], [2: 6]])",
        "!same_value(last(), (self, 5))",
        "(self, 5) in [(self, 5u64), (self, 5)]",
        "!((self, 5) in [(self, 5u64), (address(2), 6)])",
        "!((self, 7) in [(self, 5), (self, 5u64)])",
    ] {
        run_tests(&suite(check)).unwrap();
    }
}

#[test]
fn test_observations_compare_payload_types_only_for_matching_events_and_methods() {
    let suite = |format: &str, prefix: &str, checks: &str| {
        format!(
            r#"contract C {{
            event Minted({prefix}'minted') {format} {{ topic to: Address, amount: i128 }}
            event Summary({prefix}'minted') {format} {{ amount: u32 }}
            event Ticket({prefix}'ticket') {format} {{ topic to: Address, amount: u32 }}
            pub fn pay(to: Address, n: i128) {{ auth to; emit Minted(to, n) }}
            pub fn vote(to: Address, n: u32) {{ auth to; emit Ticket(to, n) }}
        }}
        test "observations" {{
            let user = address(2)
            mock auth
            pay(user, 5i128)
            {checks}
        }}"#
        )
    };
    for format in ["", "single", "vec"] {
        for prefix in ["", "'group', "] {
            run_tests(&suite(
                format,
                prefix,
                r#"
                let expected = Ticket(user, 5)
                let all = events
                assert !(expected in all)
                assert all != [expected]
                assert all != [Summary(5)]
                assert !(Summary(5) in all)
                assert unordered([expected]) != unordered(events)
                assert [events[0]] != [expected]
                assert events == [Minted(user, 5i128)]
                let other = user authorizes self.vote(user, 5)
                assert auths != [other]
                assert !(other in auths)
                assert auths == [user authorizes self.pay(user, 5i128)]
                assert auths != [[user, [self, 'vote', [user, 5], []]]]
                assert all[0].with(0, self) != expected.with(0, self)
                assert auths[0][1].with(0, self) != other[1].with(0, self)
                assert (all[0] ++ []) != ([] ++ expected)
                assert event(self, ['one'], 5).with(0, self) !=
                       event(self, ['two'], 5u64).with(0, self)
                assert env::auth(user, self, 'call', [], [[self, 'vote', [5], []]]) !=
                       env::auth(user, self, 'call', [], [[self, 'pay', [5i128], []]])
                let root = env::auth(user, self, 'call', [])[1]
                assert root.with(3, [[self, 'pay', [5i128], []]]) !=
                       root.with(3, [[self, 'vote', [5], []]])
            "#,
            ))
            .unwrap();
        }
    }
    for check in [
        "events != [event(self, ['minted', user], ['amount': 5])]",
        "!(event(self, ['minted', user], ['amount': 5]) in events)",
        "auths != [user authorizes self.pay(user, 5)]",
        "auths != [[user, [self, 'pay', [user, 5], []]]]",
        "events[0].with(0, self) != Ticket(user, 5).with(1, ['minted', user])",
        "auths[0][1].with(0, self) != env::auth(user, self, 'vote', [user, 5])[1].with(1, 'pay')",
        "auths[0][1].with(3, [[self, 'pay', [5i128], []]]) != auths[0][1].with(3, [[self, 'pay', [5], []]])",
        "env::auth(user, self, 'call', [], [[self, 'pay', [5i128], []]]) != env::auth(user, self, 'call', [], [[self, 'pay', [5], []]])",
    ] {
        let err = run_tests(&suite("", "", &format!("assert {check}"))).unwrap_err();
        assert!(
            err.contains("cannot compare i128 and u32"),
            "{check}: {err}"
        );
    }
    let err = run_tests(&suite("", "", "assert events == [Ticket(user, 5)]")).unwrap_err();
    assert!(
        err.contains("events returned") && err.contains("expected"),
        "{err}"
    );
}

#[test]
fn events_and_auths_keep_union_variants_and_record_fields() {
    let source = r#"contract C {
        union Choice { Yes(u32), No(u64) }
        struct Row { length: u32, choice: Choice }
        event Picked('picked') FORMAT { topic who: Address, choice: Choice }
        event Tagged('tagged') single { topic c: Choice, item: Row }
        pub fn pick(who: Address, c: Choice) {
            auth who
            emit Picked(who, c)
            emit Tagged(c, Row(length: 7, choice: c))
        }
    }
    test "nested declarations" {
        let user = address(1)
        let yes = Choice.Yes(1)
        let no = Choice.No(1u64)
        mock auth
        pick(user, yes)
        let a = auths
        let e = events
        assert e[1][2].length == 7
        assert e[1][2].choice != no
        assert e[1][1][1] != no
        assert Tagged(yes, Row(length: 7, choice: yes))[2].length == 7
        assert !(Picked(user, no) in e)
        assert !(user authorizes self.pick(user, no) in a)
        assert [e[0]] != [Picked(user, no)]
        assert a != [user authorizes self.pick(user, no)]
        assert event(self, ['did'], yes) != event(self, ['did'], no)
        assert env::auth(user, self, 'do', [yes]) != env::auth(user, self, 'do', [no])
        assert env::auth(user, self, 'do', [], [[self, 'sub', [yes], []]]) !=
               env::auth(user, self, 'do', [], [[self, 'sub', [no], []]])
        pick(user, no)
        assert events[0] != e[0]
        assert events[1] != e[1]
        assert auths != a
    }"#;
    for format in ["", "single", "vec"] {
        run_tests(&source.replace("FORMAT", format)).unwrap();
    }
    for check in [
        "e[0] != event(self, ['picked', user], ['choice': ['Yes', 1u64]])",
        "!((user authorizes self.pick(user, ['Yes', 1u64])) in a)",
    ] {
        let err =
            run_tests(&source.replace("FORMAT", "").replace("auths != a", check)).unwrap_err();
        assert!(err.contains("cannot compare u32 and u64"), "{err}");
    }
}

#[test]
fn custom_authorization_arguments_are_independent_of_method_types() {
    run_tests(
        r#"contract C {
            struct Row { length: u32 }
            pub fn pick(who: Address, row: Row, table: [Symbol: u32]) {
                auth who for (who, table, row)
            }
        }
        test "scoped authorization" {
            let user = address(1)
            mock auth
            pick(user, Row(length: 12), ['length': 77])
            assert auths[0][1][2][1].length == 1
            assert auths[0][1][2][1]['length'] == 77
        }"#,
    )
    .unwrap();
}

#[test]
fn test_collection_operations_retain_declared_types() {
    let suite = |steps: &str| {
        format!(
            r#"contract Collections {{
        enum Status: u32 {{ Open = 1, Closed = 2 }}
        struct Row {{ length: u32 }}
        pub fn ids() -> [u64?] {{ return [none] }}
        pub fn statuses() -> [Status] {{ return [] }}
        pub fn fail_ids() -> [u64] {{ check false else trap; return [] }}
    }}
    test "typed updates" {{
        let empty: [u64] = []
        let scores: [u64: u32] = [1u64: 10]
        let lookup: [Status?: u32] = [:]
        {steps}
    }}"#
        )
    };
    for expression in [
        "unordered(empty)",
        "empty ++ []",
        "[] ++ empty",
        "ids() ++ ids()",
        "unordered(ids())",
        "ids().append(none)",
        "ids().with(0, none)",
    ] {
        let err = run_tests(&suite(&format!("assert !(5 in ({expression}))"))).unwrap_err();
        assert!(
            err.contains("cannot compare u64 and u32"),
            "{expression}: {err}"
        );
    }
    for (expr, expected) in [
        ("statuses()", "cannot compare u32 and u64"),
        ("lookup.with(none, 3)", "cannot compare u32 and u64"),
        ("try_call('fail_ids')", "unknown test expression in:"),
    ] {
        let err = run_tests(&suite(&format!("assert !(1u64 in {expr})"))).unwrap_err();
        assert!(err.contains(expected), "{expr}: {err}");
    }
    for (expr, expected) in [
        ("lookup[1u64]", "cannot compare u32 and u64"),
        ("lookup.with(none, 3)[1u64]", "cannot compare u32 and u64"),
        (
            "empty ++ statuses()",
            "cannot concatenate [u64] and [Status]",
        ),
    ] {
        let err = run_tests(&suite(&format!("_ = {expr}; assert true"))).unwrap_err();
        assert!(err.contains(expected), "{expr}: {err}");
    }
    for expr in [
        "scores.with(1, 20)",
        "scores.with(1u64, 20u64)",
        "empty.append(1)",
        "ids().with(0, 1)",
        "empty ++ [1]",
        "[1] ++ empty",
    ] {
        let err = run_tests(&suite(&format!("assert {expr} != unit"))).unwrap_err();
        assert!(err.contains("expected [u64"), "{expr}: {err}");
    }
    run_tests(&suite(
        r#"
        assert scores.with(1u64, 20)[1u64] == 20
        assert empty.append(1u64) == [1u64]
        assert none in unordered(ids())
        assert !(Status.Open in statuses())
        assert lookup.with(none, 3)[none] == 3
        let rows: [Row] = []
        assert rows.append(['length': 42])[0].length == 42
        let raw = [1u64: 10]
        assert raw.with(1, 20)[1u64] == 10
        assert 1 in [1u64].append(1)
        assert 1 in ([1u64] ++ [1])
    "#,
    ))
    .unwrap();
}

#[test]
fn typed_updates_keep_record_tuple_and_variant_declarations() {
    let source = r#"contract Values {
        struct Row { length: u32, amount: u64 }
        struct Pair(u32, Row)
        union Choice { Yes(u32), No(u64) }
        pub fn noop() {}
    }
    test "update" {
        let row = Row(length: 5, amount: 10u64)
        let pair: (u32, Row) = (1, row)
        let updated = ['amount': 12u64, 'length': 8]
        CHECK
    }"#;
    for (expr, expected) in [
        ("row.with('amount', 20)", "expected Row"),
        ("row.with('unknown', 1)", "expected Row"),
        ("Pair(1, row).with(0, 2u64)", "expected Pair"),
        ("pair.with(1, false)", "expected (u32"),
        ("pair.append(row)", "expected (u32"),
        ("Choice.No(1u64).with(1, 3)", "expected Choice"),
        ("Choice.Yes(1).append(false)", "expected Choice"),
    ] {
        let err =
            run_tests(&source.replace("CHECK", &format!("_ = {expr}; assert true"))).unwrap_err();
        assert!(err.contains(expected), "{expr}: {err}");
    }
    run_tests(&source.replace(
        "CHECK",
        "assert row.with('amount', 20u64).length == 5
         assert pair.with(1, updated)[1].length == 8
         assert Pair(1, row).with(1, updated)[1].length == 8
         assert Choice.Yes(1).with(1, 2) != Choice.No(1u64).with(1, 2u64)",
    ))
    .unwrap();
}

#[test]
fn raw_maps_keep_wire_order_until_updated_and_require_canonical_keys_for_annotations() {
    use ScVal::{U32, U64};
    use soroban_env_common::xdr::{Limits, ScMapEntry, ScVal, WriteXdr};
    let raw = |first: &str, x, y| {
        let entries = [(first, x), ("a", y)].map(|(key, val)| ScMapEntry {
            key: ScVal::Symbol(key.try_into().unwrap()),
            val,
        });
        let map = ScVal::Map(Some(entries.to_vec().try_into().unwrap()));
        hex::encode(map.to_xdr(Limits::none()).unwrap())
    };
    let suite = r#"contract C {
        struct Counts { a: u32, b: u32 }
        pub fn noop() {}
    }
    test "map order" {
        let raw = env::xdr("MAP")
        CHECK
    }"#;
    let source = suite.replace("MAP", &raw("b", U32(2), U32(1)));
    for (check, expected) in [
        ("assert raw != ['a': 1u64, 'b': 2]", "cannot compare"),
        ("assert ['a': 1u64, 'b': 2] != raw", "cannot compare"),
        ("let v: Counts = raw; assert true", "expected Counts"),
        (
            "let v: [Symbol: u32] = raw; assert true",
            "expected [Symbol: u32]",
        ),
    ] {
        let err = run_tests(&source.replace("CHECK", check)).unwrap_err();
        assert!(err.contains(expected), "{err}");
    }
    let duplicate = suite.replace("MAP", &raw("a", U32(2), U32(1)));
    let err = run_tests(&duplicate.replace("CHECK", "let v: [Symbol: u32] = raw; assert true"))
        .unwrap_err();
    assert!(err.contains("expected [Symbol: u32]"), "{err}");
    // A mismatch in either occurrence must remain visible to comparison.
    for other in [raw("a", U64(2), U32(1)), raw("a", U32(2), U64(1))] {
        let err =
            run_tests(&duplicate.replace("CHECK", &format!("assert raw != env::xdr(\"{other}\")")))
                .unwrap_err();
        assert!(err.contains("cannot compare u32 and u64"), "{err}");
    }
    run_tests(&duplicate.replace(
        "CHECK",
        "assert raw['a'] == 2; assert raw.with('b', 3) == ['a': 1, 'b': 3]",
    ))
    .unwrap();
    run_tests(&source.replace(
        "CHECK",
        "assert !same_value(raw, ['a': 1, 'b': 2])
         let fixed: Counts = raw.with('a', 3)
         assert fixed == ['a': 3, 'b': 2]
         assert raw.with('c', 4) == ['a': 1, 'b': 2, 'c': 4]
         assert ['x': 1, 'x': 2]['x'] == 2",
    ))
    .unwrap();
}

#[test]
fn test_observation_constructors_preserve_nested_wire_values() {
    soro::run_tests(
        r#"contract C { pub fn f() {} }
        test "observations" {
            let user = env::address(1)
            let args: (u32, bool) = [1, false]
            let child = [self, 'child', args, []]
            assert env::auth(user, self, 'f', args, [child]) ==
                [user, [self, 'f', args, [child]]]
            assert env::event(self, args, 1) == [self, args, 1]
        }"#,
    )
    .unwrap();
}

#[test]
fn test_annotations_check_record_fields_and_union_payloads() {
    let source = r#"contract C {
        struct Row { amount: i128 }
        union Change { Set(Row), Clear }
        pub fn noop() {}
    }
    test "typed observations" {
        let rows: [Change] = [Change.Set(Row(amount: 7i128)), Change.Clear]
        assert rows.length == 2
    }"#;
    soro::run_tests(source).unwrap();
    assert!(
        soro::run_tests(&source.replace(
            "Change.Set(Row(amount: 7i128))",
            "['Set', ['amount': 7u64]]"
        ))
        .unwrap_err()
        .contains("expected [Change]")
    );
}

#[test]
fn malformed_test_constructors_cannot_satisfy_negative_assertions() {
    let suite = |check: &str| {
        format!(
            r#"contract Values {{
        struct Row {{ amount: i128, opt: u32? }}
        struct Pair(u64, u32)
        union U {{ A(u64), B }}
        pub fn row() -> Row {{ return Row(amount: 5i128, opt: none) }}
        pub fn pair() -> Pair {{ return Pair(5u64, 1) }}
        pub fn u() -> U {{ return U.A(5u64) }}
        pub fn put(r: Row) -> i128 {{ return r.amount }}
    }}
    test "typed values" {{ assert {check} }}"#
        )
    };
    for (check, expected) in [
        ("row() != Row(amount: 5, opt: none)", "i128 for Row.amount"),
        ("row() != Row(amount: 5i128, opt: 1u64)", "u32? for Row.opt"),
        ("pair() != Pair(5, 1)", "u64 for Pair.0"),
        ("u() != U.A(5)", "u64 for U.A.0"),
        (
            "env::fails(put(Row(amount: 5, opt: none))) != unit",
            "i128 for Row.amount",
        ),
    ] {
        let error = soro::run_tests(&suite(check)).unwrap_err();
        assert!(error.contains(expected), "{check}: {error}");
    }
    for check in [
        "row() == Row(amount: 5i128, opt: none)",
        "pair() == Pair(5u64, 1)",
        "u() == U.A(5u64)",
        "u() != U.B",
        "env::fails(put(['amount': 5, 'opt': unit])) != unit",
    ] {
        soro::run_tests(&suite(check)).unwrap();
    }
}
