use soroban_env_host::{
    Env, Host, Symbol, TryFromVal,
    xdr::{Limits, ReadXdr, ScSpecEntry, ScSpecTypeDef},
};
use wasmparser::{BlockType, Operator, Parser, Payload};

#[test]
fn published_storage_types_reach_xdr_without_changing_code() {
    use soroban_env_host::xdr::{Limited, ScSpecUdtUnionCaseV0};

    let source = r#"contract Registry {
        struct Entry { owner: Address }
        pub union Key { Current, Saved(Entry) }
        pub enum Status: u32 { Pending = 1, Active = 2 }
        pub enum Kind { Basic, Extended }
        enum Internal { Hidden }
        persistent states[k: Key]: Status key ['states', k]
        pub view fn ready() -> bool { return exists states[Key.Current] }
    }"#;
    let private = source
        .replace("pub union", "union")
        .replace("pub enum", "enum");
    let inspect = |text: &str| {
        let wasm = soro::compile(text).unwrap();
        let mut types = Vec::new();
        let mut sections = Vec::new();
        for payload in Parser::new(0).parse_all(&wasm) {
            let payload = payload.unwrap();
            if let Payload::CustomSection(s) = &payload
                && s.name() == "contractspecv0"
            {
                let mut data = s.data();
                while !data.is_empty() {
                    let entry = ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none()))
                        .unwrap();
                    if !matches!(entry, ScSpecEntry::FunctionV0(_)) {
                        types.push(entry);
                    }
                }
            } else if let Some((id, range)) = payload.as_section() {
                let range = range.start as usize..range.end as usize;
                sections.push((id, wasm[range].to_vec()));
            }
        }
        types.sort();
        (types, sections)
    };
    let (types, sections) = inspect(source);
    let [
        ScSpecEntry::UdtStructV0(entry),
        ScSpecEntry::UdtUnionV0(key),
        ScSpecEntry::UdtUnionV0(kind),
        ScSpecEntry::UdtEnumV0(status),
    ] = types.as_slice()
    else {
        panic!("unexpected published types: {types:?}")
    };
    assert_eq!(entry.name.as_slice(), b"Entry");
    assert_eq!(entry.fields[0].type_, ScSpecTypeDef::Address);
    assert_eq!(key.name.as_slice(), b"Key");
    let ScSpecUdtUnionCaseV0::TupleV0(saved) = &key.cases[1] else {
        panic!("missing Saved payload")
    };
    assert_eq!(saved.name.as_slice(), b"Saved");
    let [ScSpecTypeDef::Udt(payload)] = saved.type_.as_slice() else {
        panic!("expected a single user-defined type")
    };
    assert_eq!(payload.name, entry.name);
    assert_eq!(kind.name.as_slice(), b"Kind");
    assert!(matches!(kind.cases[1], ScSpecUdtUnionCaseV0::VoidV0(_)));
    assert_eq!(status.name.as_slice(), b"Status");
    assert_eq!(status.cases[1].name.as_slice(), b"Active");
    assert_eq!(status.cases[1].value, 2);
    assert_eq!(inspect(&private), (vec![], sections));
}

#[test]
fn nested_collection_signatures_preserve_wire_types_and_reachable_definitions() {
    use ScSpecTypeDef as T;
    let source = r#"contract Catalog {
        struct Key { id: Bytes3 }
        struct Row { data: Any }
        struct Unused { data: Any }
        pub view fn echo(x: [(Key, u32): [(Row,)?]]) -> [(Key, u32): [(Row,)?]] {
            return x
        }
    }"#;
    let wasm = soro::compile(source).unwrap();
    let mut entries = soroban_spec::read::from_wasm(&wasm).unwrap();
    entries.sort();
    let [
        ScSpecEntry::FunctionV0(f),
        ScSpecEntry::UdtStructV0(key),
        ScSpecEntry::UdtStructV0(row),
    ] = entries.as_slice()
    else {
        panic!("unexpected spec entries: {entries:?}")
    };
    assert_eq!(key.name.as_slice(), b"Key");
    assert!(matches!(&key.fields[0].type_, T::BytesN(b) if b.n == 3));
    assert_eq!(row.name.as_slice(), b"Row");
    assert_eq!(row.fields[0].type_, T::Val);
    assert_eq!(f.inputs[0].type_, f.outputs[0]);
    let T::Map(map) = &f.outputs[0] else { panic!() };
    let T::Tuple(pair) = &*map.key_type else {
        panic!()
    };
    assert!(matches!(pair.value_types.as_slice(), [T::Udt(k), T::U32] if k.name == key.name));
    let T::Vec(items) = &*map.value_type else {
        panic!()
    };
    let T::Option(item) = &*items.element_type else {
        panic!()
    };
    let T::Tuple(single) = &*item.value_type else {
        panic!()
    };
    assert!(matches!(single.value_types.as_slice(), [T::Udt(r)] if r.name == row.name));
}

#[test]
fn vector_concat_preserves_order_aliases_and_element_boundaries() {
    let source = r#"
    contract Join {
        pub view fn join(a: [u32], b: [u32]) -> [[u32]] {
            let alias = a
            return [a ++ b,alias,alias ++ a]
        }
        pub view fn nested(a: [[u32]]) -> [[u32]] {
            return a ++ [[3]]
        }
        pub view fn bytes_join(a: Bytes, b: Bytes) -> Bytes { return a ++ b }
    }
    test "append" {
        let a = [1,2]
        assert join(a,[3]) == [[1,2,3],a,[1,2,1,2]]
        assert join([],a) == [a,[],[]]
        assert nested([a]) == [a,[3]]
        assert bytes_join(env::hex("01"),env::hex("02")) == env::hex("0102")
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    for args in [
        "[1],[1u64]",
        "[1],bytes(\"a\")",
        "bytes(\"a\"),[1]",
        "[1],[[1]]",
        "[alias],[alias]",
        "alias,alias",
    ] {
        let source = format!(
            "contract C {{ local struct P {{ n: u32 }} pub fn f() {{
                let p = P(n: 1)
                let alias = p
                _ = concat({args})
            }} }}"
        );
        assert!(soro::compile(&source).is_err(), "{args}");
    }
}

#[test]
fn diagnostic_scratch_survives_nested_calls_and_tail_logs() {
    let source = r#"
    contract Logs {
        fn series(n: u32) -> [u32] {
            log("input {}", n)
            return [n, n + 1, n + 2]
        }
        pub fn report(n: u32) {
            log("values {}", series(n))
            log("input {}", n + 3)
        }
        pub fn missing() { check false else "missing" }
    }
    test "ordered payloads" {
        env::debug()
        assert env::init() == unit
        assert report(41) == unit
        assert env::logs() == [
            [self, ["input {}", 41]],
            [self, ["values {}", [41, 42, 43]]],
            [self, ["input {}", 44]]]
        assert env::fails(missing()) == env::xdr("000000020000000100000006")
        assert env::logs() == [[self, "missing"]]
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn checked_projections_across_returns_and_effects() {
    let source = r#"
    contract Orders {
        struct Order { amount: i128, minimum: i128 }
        instance saved: i128
        pub fn fill(order: Order, bid: Order) -> i128 {
            if order.amount < bid.minimum { return 0i128 }
            if order.minimum > bid.amount { return 0i128 }
            write saved = bid.minimum
            return order.amount - bid.minimum
        }
        pub fn last() -> i128 { return read saved else trap }
    }
    test "guards and checked values" {
        let ask = ['amount': 100i128, 'minimum': 3i128]
        assert fill(ask, ['amount': 8i128, 'minimum': 99i128]) == 1i128
        assert last() == 99i128
        assert fill(ask, ['amount': 8i128, 'minimum': 101i128]) == 0i128
        assert fill(ask, ['amount': 2i128, 'minimum': 96i128]) == 0i128
        assert env::fails(fill(ask, ['amount': 8, 'minimum': 97i128]))
            == env::xdr("000000020000000100000006")
        assert last() == 99i128
        assert fill(ask, ['amount': 3i128, 'minimum': 100i128]) == 0i128
        assert last() == 100i128
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn public_arguments_follow_sdk_conversion_before_storage() {
    use soroban_sdk::{
        Env, Error, IntoVal, Symbol, TryFromVal, Val, contracttype, testutils::storage::Persistent,
    };
    #[contracttype]
    #[derive(Clone)]
    pub struct Item {
        count: u32,
    }
    #[contracttype]
    #[derive(Clone)]
    pub enum Choice {
        Empty,
        Selected(Item, bool),
    }
    #[contracttype]
    #[derive(Clone)]
    pub struct Request {
        choice: Choice,
        stamp: u32,
    }

    let wasm = soro::compile(
        r#"contract Registry {
        struct Item { count: u32 }
        union Choice { Empty, Selected(Item, bool) }
        struct Request { choice: Choice, stamp: u32 }
        persistent saved: Request key 'saved'
        pub fn save(value: Request) { write saved = value }
        pub view fn load() -> Request { return read saved else trap }
    }"#,
    )
    .unwrap();
    // SDK macro output uses Rust paths. Run the SDK's name reduction
    // before comparing the published definitions and nested references.
    let sdk = [
        Item::spec_xdr().to_vec(),
        Choice::spec_xdr().to_vec(),
        Request::spec_xdr().to_vec(),
    ]
    .map(|xdr| ScSpecEntry::from_xdr(xdr, Limits::none()).unwrap());
    let mut expected_types = soroban_spec::reduce::reduce(&sdk)
        .unwrap()
        .into_entries()
        .collect::<Vec<_>>();
    let mut actual_types = soroban_spec::read::from_wasm(&wasm).unwrap();
    actual_types.retain(|entry| !matches!(entry, ScSpecEntry::FunctionV0(_)));
    expected_types.sort();
    actual_types.sort();
    assert_eq!(actual_types, expected_types);
    let e = Env::default();
    let id = e.register(wasm.as_slice(), ());
    let symbol = |name| Symbol::new(&e, name);
    let snapshot = || e.as_contract(&id, || e.storage().persistent().all());
    let mut accepted = 0;
    let choices: [Val; 7] = [
        Choice::Selected(Item { count: 3 }, true).into_val(&e),
        (symbol("Selected"), Item { count: 3 }, 1u32).into_val(&e),
        (symbol("Selected"), Item { count: 3 }).into_val(&e),
        (
            symbol("Selected"),
            soroban_sdk::map![&e, (symbol("count"), false)],
            true,
        )
            .into_val(&e),
        (symbol("Empty"), 4u32).into_val(&e),
        Choice::Empty.into_val(&e),
        ().into_val(&e),
    ];
    for choice in choices {
        let input: Val = soroban_sdk::map![
            &e,
            (symbol("choice"), choice),
            (symbol("stamp"), 4u32.into_val(&e))
        ]
        .into_val(&e);
        let expected = Request::try_from_val(&e, &input).is_ok();
        let before = snapshot();
        let result =
            e.try_invoke_contract::<(), Error>(&id, &symbol("save"), (input,).into_val(&e));
        if expected {
            accepted += 1;
            result.unwrap().unwrap();
            let stored = e.invoke_contract::<Val>(&id, &symbol("load"), soroban_sdk::vec![&e]);
            use soroban_sdk::xdr::ToXdr;
            assert_eq!(stored.to_xdr(&e), input.to_xdr(&e));
        } else {
            assert!(result.is_err());
            assert_eq!(snapshot(), before);
        }
    }
    assert_eq!(accepted, 2);
}

#[test]
fn entry_checks_unused_shapes_and_stops_at_collections() {
    let source = r#"contract Shapes {
        enum Mode { Open, Closed }
        enum Code: u32 { Ready = 3 }
        struct Pair(Mode, Code)
        pub fn accept(value: Pair?) -> bool { return true }
        pub fn tuple(value: (u32, bool)) -> bool { return true }
        pub fn lazy(values: [Pair]) -> bool { return true }
    }
    test "entry checks" {
        let invalid = env::xdr("000000020000000100000006")
        assert accept([['Open'], 3]) == true
        assert accept(unit) == true
        assert env::fails(accept([['Other'], 3])) == invalid
        assert env::fails(accept([['Open'], 4])) == invalid
        assert env::fails(accept([['Open']])) == invalid
        assert tuple([2, true]) == true
        assert env::fails(tuple([2, 1])) == invalid
        assert lazy([1]) == true
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn record_storage_keys_reject_undeclared_and_omitted_fields() {
    let source = r#"contract Index {
        struct Row { id: u32, note: u32? }
        persistent values[row: Row]: u32 key ['Value', row]
        pub fn save(row: Row, value: u32) { write values[row] = value }
        pub view fn load(row: Row) -> u32 { return read values[row] else trap }
        pub view fn decode(raw: Any) -> Row { return raw as Row }
    }
    test "only the declared keys are accepted" {
        let row = ['id': 7, 'note': unit]
        let extra = ['id': 7, 'note': unit, 'tag': 1]
        let replacement = ['id': 7, 'tag': 2]
        let size = env::xdr("000000020000000400000009")
        let name = env::xdr("000000020000000400000002")
        assert save(row, 10) == unit
        assert env::fails(save(extra, 11)) == size
        assert env::fails(load(['id': 7])) == size
        assert env::fails(load(replacement)) == name
        assert env::fails(decode(extra)) == size
        assert load(row) == 10
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn record_comparisons_and_collection_keys_require_exact_fields() {
    let source = r#"contract Index {
        struct Item { id: u32 }
        struct Wrapper { item: Item }
        struct Key { id: u32 }
        struct Lookup { id: u32 }
        pub view fn same(a: Wrapper, b: Wrapper) -> bool { return a == b }
        pub view fn has(m: [Key: u32], k: Key) -> bool { return k in m }
        pub view fn get(m: [Lookup: u32], k: Lookup) -> u32 { return m[k] ?? 0 }
        pub view fn first(rows: [Item]) -> Item { return rows[0] }
    }
    test "nested identity" {
        let row = ['id': 7]
        let extra = ['id': 7, 'tag': 1]
        let size = env::xdr("000000020000000400000009")
        assert same(['item': row], ['item': row])
        assert env::fails(same(['item': row], ['item': extra])) == size
        assert env::fails(first([extra])) == size
        assert env::fails(has([:], extra)) == size
        assert env::fails(get([:], extra)) == size
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn record_keys_are_checked_even_for_unused_and_nested_fields() {
    let source = r#"contract Orders {
        struct Order { amount: u32 }
        struct Pair { amount: u32, paid: bool }
        struct Batch { order: Order, count: u32 }
        struct Signed { amount: u32, paid: bool, key: Bytes32 }
        persistent saved: Pair
        pub fn accept(order: Order) -> bool { return true }
        pub fn echo(pair: Pair) -> Pair { return pair }
        pub fn load() -> Pair { return read saved else trap }
        pub fn verify(value: Signed) -> bool { return true }
        pub fn count(batch: Batch) -> u32 {
            unpack(batch)
            return batch.count
        }
        pub fn first(orders: [Order]) -> u32 { return orders[0].amount }
    }
    test "all keys must be symbols" {
        let unexpected = env::xdr("000000020000000800000008")
        let invalid = env::xdr("000000020000000100000006")
        let bad = [1: 2, 'amount': 7]
        let extra = ['amount': 7, 'paid': true, 'unrecognized': 8]
        assert accept(extra) == true
        assert echo(extra) == extra
        assert count(['order': extra, 'count': 2]) == 2
        assert env::fails(accept(bad)) == unexpected
        assert env::fails(echo(['amount': 7, 'paid': true, [1]: 2])) == unexpected
        assert env::fails(count(['order': bad, 'count': 2])) == unexpected
        assert env::fails(first([bad])) == unexpected
        assert env::fails(accept(['other': 7])) == invalid
        assert env::fails(echo(['amount': 7, 'paid': 0])) == invalid
        assert env::fails(verify(extra)) == invalid
        store('Persistent', 'saved', ['paid': true])
        assert env::fails(load()) == invalid
        store('Persistent', 'saved', ['amount': 7, 'paid': true, 1: 2])
        assert env::fails(load()) == unexpected
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn unpack_caches_fresh_and_reused_projections_in_their_own_scope() {
    use soroban_env_host::{
        EnvBase,
        xdr::{ScError, ScErrorCode},
    };

    let source = r#"contract Nested {
        struct Inner { n: u32, note: u32? }
        struct Outer { inner: Inner }
        struct Layer { outer: Outer }
        pub fn fresh(raw: Any) -> u32? {
            let x = raw as Outer
            unpack(x.inner)
            return x.inner.note
        }
        pub fn reused(x: Outer) -> u32? {
            _ = x.inner.n
            unpack(x.inner)
            return x.inner.note
        }
        pub fn alias(x: Outer) -> u32? {
            let y = x.inner
            unpack(y)
            return y.note
        }
        pub fn deep(raw: Any) -> u32? {
            let x = raw as Layer
            unpack(x.outer.inner)
            return x.outer.inner.note
        }
        pub fn branch(raw: Any, take: bool) -> u32? {
            let x = raw as Outer
            if take {
                unpack(x.inner)
                return x.inner.note
            }
            return x.inner.note
        }
    }"#;
    let h = Host::test_host_with_recording_footprint();
    let id = h.register_test_contract_wasm(&soro::compile(source).unwrap());
    let symbol = |s: &str| Symbol::try_from_val(&h, &s).unwrap();
    let inner = h
        .map_put(h.map_new().unwrap(), symbol("n").into(), 1u32.into())
        .unwrap();
    let outer = h
        .map_put(h.map_new().unwrap(), symbol("inner").into(), inner.into())
        .unwrap();
    let layer = h
        .map_put(h.map_new().unwrap(), symbol("outer").into(), outer.into())
        .unwrap();
    let call = |name, args: &[_]| {
        h.call(id, symbol(name), h.vec_new_from_slice(args).unwrap())
            .map(|v| v.is_void())
            .map_err(|e| ScError::try_from(e.error).unwrap())
    };
    for method in ["fresh", "reused", "alias"] {
        assert_eq!(call(method, &[outer.into()]), Ok(true), "{method}");
    }
    assert_eq!(call("deep", &[layer.into()]), Ok(true));
    assert_eq!(call("branch", &[outer.into(), true.into()]), Ok(true));
    assert_eq!(
        call("branch", &[outer.into(), false.into()]),
        Err(ScError::Object(ScErrorCode::MissingValue))
    );
}

#[test]
fn unpack_survives_every_continuing_arm_of_a_branch() {
    let src = r#"contract Join {
        errors { Bad = 1 }
        persistent rows[id: u32]: u32 key ['Row', id]
        struct Row { n: u32, note: u32? }
        struct Wrapper { row: Row }
        pub fn both(x: Row, take: bool) -> u32 {
            if take { unpack(x) } else { unpack(x) }
            return x.note ?? 7
        }
        pub fn expression(x: Row, take: bool) -> u32 {
            _ = if take { unpack(x) } else { unpack(x) }
            return x.note ?? 7
        }
        pub fn arms(x: Row, tag: u32?, take: bool) -> u32 {
            _ = match tag {
                Some(n) => if take { unpack(x) } else { fail Bad },
                None => unpack(x),
            }
            return x.note ?? 16
        }
        pub fn nested(x: Wrapper, take: bool) -> u32 {
            if take { unpack(x.row) } else { unpack(x.row) }
            return x.row.note ?? 8
        }
        pub fn early(x: Row, take: bool) -> u32 {
            if take { return 2 } else { unpack(x) }
            return x.note ?? 9
        }
        pub fn other(x: Row, take: bool) -> u32 {
            if take { unpack(x) } else { if x.n == 0 { return 3 } else { return 4 } }
            return x.note ?? 10
        }
        pub fn partial(x: Row, take: bool) -> u32 {
            if take { unpack(x) }
            return x.note ?? 11
        }
        pub fn rejected(x: Row, take: bool) -> u32 {
            if take { unpack(x) } else { check false else Bad }
            return x.note ?? 12
        }
        pub fn failed(x: Row, take: bool) -> u32 {
            if take { let stop: u32 = fail Bad } else { unpack(x) }
            return x.note ?? 13
        }
        pub fn constant(x: Row) -> u32 {
            if true { unpack(x) }
            return x.note ?? 14
        }
        pub fn renew(x: Row, take: bool, id: u32) -> u32 {
            if take { unpack(x) } else {
                write rows[id] = 100
                let ttl = read rows[id] else trap
                extend rows[id] to ttl threshold fail Bad
            }
            return x.note ?? 15
        }
    }
    test "control flow" {
        let x = ['n': 1]
        let y = ['row': x]
        assert both(x, true) == 7
        assert both(x, false) == 7
        assert both(['n': 1, 'note': 5], true) == 5
        assert both(['n': 1, 'note': 6], false) == 6
        assert expression(x, true) == 7
        assert expression(x, false) == 7
        assert arms(x, none, false) == 16
        assert arms(x, 1, true) == 16
        assert arms(x, 1, false) fails 1
        assert nested(y, true) == 8
        assert nested(y, false) == 8
        assert early(x, true) == 2
        assert early(x, false) == 9
        assert other(x, true) == 10
        assert other(x, false) == 4
        assert env::fails(partial(x, false)) == env::xdr("000000020000000400000003")
        assert rejected(x, true) == 12
        assert rejected(x, false) fails 1
        assert failed(x, false) == 13
        assert failed(x, true) fails 1
        assert constant(x) == 14
        assert renew(x, true, 1) == 15
        assert renew(x, false, 1) fails 1
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
}

#[test]
fn unpack_projection_is_independent_of_outer_record_representation() {
    use soroban_env_host::{
        EnvBase,
        xdr::{ScError, ScErrorCode},
    };

    let source = r#"contract C {
        struct Inner { n: u32, note: u32? }
        struct Outer { inner: Inner }
        pub fn go(a: Inner) -> u32? {
            let x = Outer(inner: a)
            unpack(x.inner)
            return x.inner.note
        }
        pub fn direct(a: Inner) -> u32? {
            let x = Outer(inner: a)
            return x.inner.note
        }
    }"#;
    for src in [
        source.to_owned(),
        source.replace("struct Outer", "local struct Outer"),
        source.replace(
            "pub fn go",
            "pub fn pin(x: Outer) -> Outer { return x } pub fn go",
        ),
    ] {
        let h = Host::test_host_with_recording_footprint();
        let wasm = soro::compile(&src).unwrap();
        let id = h.register_test_contract_wasm(&wasm);
        let symbol = |s: &str| Symbol::try_from_val(&h, &s).unwrap();
        let inner = h
            .map_put(h.map_new().unwrap(), symbol("n").into(), 1u32.into())
            .unwrap();
        let args = h.vec_new_from_slice(&[inner.into()]).unwrap();
        let call = |name| {
            h.call(id, symbol(name), args)
                .map(|v| v.is_void())
                .map_err(|e| ScError::try_from(e.error).unwrap())
        };
        assert_eq!(call("go"), Ok(true), "{src}");
        assert_eq!(
            call("direct"),
            Err(ScError::Object(ScErrorCode::MissingValue))
        );
    }
}

#[test]
fn sparse_record_errors_follow_field_order_with_or_without_storage() {
    use soroban_env_host::{
        EnvBase, Val,
        xdr::{ScErrorCode, ScErrorType},
    };

    let source = r#"contract Records {
        struct R { a: Bytes32, b: u32 }
        persistent s: R
        pub fn required(x: R) {}
        pub fn optional(x: R?) {}
    }"#;
    let no_storage = source.replace("persistent s: R", "");
    for src in [
        source.to_owned(),
        no_storage.replace("b: u32", "b: Bytes32"),
        no_storage,
    ] {
        let h = Host::test_host_with_recording_footprint();
        let id = h.register_test_contract_wasm(&soro::compile(&src).unwrap());
        let symbol = |s: &str| Symbol::try_from_val(&h, &s).unwrap();
        // The malformed first field must fail before the missing second field.
        let map = h
            .map_put(h.map_new().unwrap(), symbol("a").into(), true.into())
            .unwrap();
        let args = h.vec_new_from_slice(&[map.into()]).unwrap();
        for name in ["required", "optional"] {
            let err = h.call(id, symbol(name), args).unwrap_err().error;
            assert!(
                err.is_type(ScErrorType::Value) && err.is_code(ScErrorCode::InvalidInput),
                "{name} returned {err:?} for {src}"
            );
        }
        // An explicit void must trap just like an omitted required field.
        let map = h
            .map_put(map, symbol("a").into(), Val::VOID.into())
            .unwrap();
        let map = h.map_put(map, symbol("b").into(), 1u32.into()).unwrap();
        let args = h.vec_new_from_slice(&[map.into()]).unwrap();
        let err = h.call(id, symbol("required"), args).unwrap_err().error;
        assert!(
            err.is_type(ScErrorType::WasmVm) && err.is_code(ScErrorCode::InvalidAction),
            "{err:?} for {src}"
        );
    }
}

#[test]
fn unpack_validates_records_and_preserves_cached_fields() {
    let source = r#"
    contract Records {
        struct Order { amount: i128, note: i128?, owner: Address }
        pub fn inspect(first: Order, second: Order, check_second: bool) -> i128 {
            unpack(first)
            log("first {}", first.amount)
            if check_second {
                unpack(second)
                return first.amount + second.amount
            }
            let bonus = match first.note {
                Some(n) => n,
                None => 0i128,
            }
            return first.amount + bonus
        }
        pub fn check_head(orders: [Order]) {
            unpack(orders[0])
        }
        pub fn direct(order: Order) -> i128? { return order.note }
    }
    test "unpack validation and isolation" {
        let a = env::address(1)
        let b = env::address(2)
        let invalid = env::xdr("000000020000000100000006")
        let unexpected = env::xdr("000000020000000800000008")
        let full = ['amount': 40i128, 'note': 5i128, 'owner': a]
        let sparse = ['amount': 12i128, 'owner': b, 'extra': 9]
        let missing_owner = ['amount': 12i128]
        let bad_note = ['amount': 12i128, 'note': true, 'owner': a]
        let bad_key = [1: 2, 'amount': 12i128, 'owner': a]

        assert inspect(full, full, false) == 45i128
        assert env::fails(inspect(full, bad_note, false)) == invalid
        assert inspect(sparse, full, false) == 12i128
        assert env::fails(direct(sparse)) == env::xdr("000000020000000400000003")
        assert direct(['amount': 12i128, 'note': unit, 'owner': b]) == unit
        assert inspect(full, sparse, true) == 52i128
        assert env::fails(inspect(missing_owner, full, false)) == invalid
        assert env::fails(inspect(bad_note, full, false)) == invalid
        assert env::fails(inspect(bad_key, full, false)) == unexpected
        assert env::fails(inspect(full, bad_note, true)) == invalid
        assert check_head([sparse]) == unit
        assert env::fails(check_head([missing_owner])) == invalid
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);

    for bad in [
        "contract C { local struct L { x: u32 } fn f(v: L) { unpack(v) } pub fn go() { f(L(x: 1)) } }",
        "contract C { struct T(u32) pub fn f(v: T) { unpack(v) } }",
        "contract C { pub fn f(v: u32) { unpack(v) } }",
    ] {
        assert!(
            soro::compile(bad)
                .unwrap_err()
                .contains("expected a contract record"),
            "{bad}"
        );
    }
}

#[test]
fn required_read_uses_diagnostic_only_on_absence() {
    let source = r#"
    contract Scores {
        persistent score[account: Address]: u32 key ['score', account]
        pub fn set(n: u32) { write score[self] = n }
        pub view fn get_score(who: Address) -> u32 {
            return read score[who] else "missing score"
        }
    }
    test "present and absent keys" {
        assert set(42) == unit
        assert get_score(self) == 42
        assert env::fails(get_score(env::address(1))) == env::xdr("000000020000000100000006")
        assert get_score(self) == 42
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn throws_exports_sdk_results_but_returns_raw_values_and_host_errors() {
    use soroban_env_host::{Error, Val, xdr::Limited};
    let src = r#"contract Limits {
        errors LimitError { TooHigh = 17 }
        struct Row { value: u32 }
        struct Private { unused: bool }
        fn guard(n: u32) { check n < 10 else TooHigh }
        pub fn accept(n: u32) throws LimitError abi tuple { guard(n) }
        pub fn read(n: u32) -> u32 throws LimitError { guard(n); return n }
        pub fn rows() -> [Row] throws LimitError { return [Row(value: 1)] }
        pub fn plain() {}
    }"#;
    let wasm = soro::compile(src).unwrap();
    let mut entries = vec![];
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CustomSection(s) = payload.unwrap()
            && s.name() == "contractspecv0"
        {
            let mut data = s.data();
            while !data.is_empty() {
                entries.push(
                    ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap(),
                );
            }
        }
    }
    assert_eq!(entries.len(), 6);
    assert!(
        entries
            .iter()
            .any(|e| matches!(e, ScSpecEntry::UdtStructV0(t) if t.name.as_slice() == b"Row"))
    );
    assert!(entries.iter().any(|e| matches!(e, ScSpecEntry::UdtErrorEnumV0(t) if t.name.as_slice() == b"LimitError" && t.cases[0].value == 17)));
    for name in ["accept", "read", "rows", "plain"] {
        let outputs = entries
            .iter()
            .find_map(|e| match e {
                ScSpecEntry::FunctionV0(f) if f.name.0.as_slice() == name.as_bytes() => {
                    Some(f.outputs.as_slice())
                }
                _ => None,
            })
            .unwrap();
        if name == "plain" {
            assert!(outputs.is_empty());
            continue;
        }
        let [ScSpecTypeDef::Result(result)] = outputs else {
            panic!("{outputs:?}")
        };
        assert!(
            matches!(&*result.error_type, ScSpecTypeDef::Udt(t) if t.name.as_slice() == b"LimitError")
        );
        match (name, &*result.ok_type) {
            ("accept", ScSpecTypeDef::Tuple(t)) => assert!(t.value_types.is_empty()),
            ("read", ScSpecTypeDef::U32) => (),
            ("rows", ScSpecTypeDef::Vec(v)) => assert!(
                matches!(&*v.element_type, ScSpecTypeDef::Udt(t) if t.name.as_slice() == b"Row")
            ),
            _ => panic!("unexpected result for {name}: {result:?}"),
        }
    }
    for bytes in [
        wasm,
        soro::compile(
            &src.replace(" throws LimitError", "")
                .replace(" abi tuple", ""),
        )
        .unwrap(),
    ] {
        let host = Host::test_host_with_recording_footprint();
        let address = host.register_test_contract_wasm(&bytes);
        let invoke = |name: &str, n: u32| {
            let args = host
                .vec_push_back(host.vec_new().unwrap(), Val::from_u32(n).into())
                .unwrap();
            host.call(address, Symbol::try_from_val(&host, &name).unwrap(), args)
        };
        assert!(invoke("accept", 9).unwrap().is_void());
        assert_eq!(
            u32::try_from_val(&host, &invoke("read", 9).unwrap()).unwrap(),
            9
        );
        for name in ["accept", "read"] {
            assert_eq!(
                invoke(name, 10).unwrap_err().error,
                Error::from_contract_error(17)
            );
        }
    }
}

#[test]
fn account_results_distinguish_host_errors_from_named_contract_errors() {
    use soroban_env_host::xdr::{Limited, WriteXdr};

    let src = r#"contract Account {
        use "stellar/auth"
        errors { Denied = 17 }
        authorize(signature_payload: Bytes32, signature: Bytes3309,
            auth_contexts: [Context]) -> Unit throws HostError {
            return unit
        }
    }"#;
    let result = |src: &str| {
        let wasm = soro::compile(src).unwrap();
        for payload in Parser::new(0).parse_all(&wasm) {
            if let Payload::CustomSection(s) = payload.unwrap()
                && s.name() == "contractspecv0"
            {
                let mut data = s.data();
                while !data.is_empty() {
                    if let ScSpecEntry::FunctionV0(f) =
                        ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap()
                        && matches!(f.name.0.as_slice(), b"__check_auth" | b"__constructor")
                    {
                        let [ScSpecTypeDef::Result(r)] = f.outputs.as_slice() else {
                            panic!("expected one Result output")
                        };
                        return *r.clone();
                    }
                }
            }
        }
        panic!("missing fallible entry point")
    };
    // SDK 30 ml_dsa_account: the two XDR arms are Void and Error.
    assert_eq!(
        result(src).to_xdr(Limits::none()).unwrap(),
        [0, 0, 0, 2, 0, 0, 0, 3]
    );
    let named = result(&src.replace("HostError", "Error"));
    let init =
        "contract C { errors { Denied = 17 } init() throws HostError { check false else Denied } }";
    assert_eq!(result(init), result(src));
    assert_eq!(result(&init.replace("HostError", "Error")), named);
    assert!(soro::compile("contract C { init() -> u32 throws HostError { return 0 } }").is_err());
    assert_eq!(*named.ok_type, ScSpecTypeDef::Void);
    assert!(matches!(*named.error_type, ScSpecTypeDef::Udt(t) if t.name.as_slice() == b"Error"));
    assert!(soro::compile(&src.replace("HostError", "host::Unknown")).is_err());
    assert!(
        soro::compile(
            &src.replace("-> Unit", "-> u32")
                .replace("return unit", "return 0")
        )
        .is_err()
    );
    assert!(soro::compile(&src.replace("Bytes32,", "u32,")).is_err());
}

#[test]
fn sdk_panics_are_exact_transitive_cases_outside_the_result_group() {
    let src = r#"contract Account {
        errors Policy { Denied = 1 }
        errors Token { Missing = 109, Invalid = 110, Unused = 111 }
        fn validate(n: u32) {
            check n != 0 else Missing
            check n != 1 else Token.Invalid
        }
        pub fn accept(n: u32) throws Policy panics(Token.Missing, Token.Invalid) {
            check n < 10 else Denied
            validate(n)
        }
    }"#;
    let wasm = soro::compile(src).unwrap();
    let list = "panics(Token.Missing, Token.Invalid)";
    for invalid in [
        "",
        "panics(Token.Missing)",
        "panics(Missing, Token.Invalid)",
        "panics(Token.Missing, Token.Invalid, Token.Invalid)",
        "panics(Token.Missing, Token.Invalid, Token.Unused)",
        "panics(Token.Missing, Token.Invalid, Policy.Denied)",
        "panics(Token.Missing, Token.Invalid, Token.Unknown)",
    ] {
        assert!(
            soro::compile(&src.replace(list, invalid)).is_err(),
            "{invalid}"
        );
    }
    assert_eq!(
        wasm,
        soro::compile(&src.replace(list, "panics(Token.Invalid, Token.Missing)")).unwrap()
    );
}

#[test]
fn throws_rejects_invalid_groups_and_undeclared_transitive_errors() {
    for method in [
        "pub fn f() throws Unknown {}",
        "pub fn f() throws Error {}",
        "pub fn f() throws Record {}",
        "fn f() throws A {}",
        "init() throws A { helper() }",
        "pub fn f() throws A { check false else Other }",
        "pub fn f() throws A { helper() }",
    ] {
        let src = format!(
            "contract C {{ errors A {{ Denied = 1 }} errors B {{ Other = 2 }} struct Record {{ value: u32 }} fn helper() {{ check false else Other }} {method} pub fn ok() {{}} }}"
        );
        assert!(soro::compile(&src).is_err(), "{method}");
    }
    soro::compile(
        "contract C { pub fn f() throws Error { check false else Denied } errors { Denied = 1 } }",
    )
    .unwrap();
    let shared = "contract C {
        errors A { Denied = 301 }
        errors B { Denied = 301 }
        fn helper() { check false else B.Denied }
        pub fn f() throws A { helper() }
    }";
    soro::compile(shared).unwrap();
    assert!(
        soro::compile(&shared.replace("B { Denied = 301", "B { Denied = 404"))
            .unwrap_err()
            .contains("error `B.Denied` is not in `A`")
    );
}

#[test]
fn local_records_survive_nested_calls_and_memory_growth() {
    let source = r#"
    contract C {
        local struct Pair { x: u32, y: u32 }
        local struct State { original: Pair, current: Pair }
        view fn step(s: State, i: u32) -> State {
            let next = Pair(x: s.current.y, y: s.current.x + 1)
            return State(current: next, ..s)
        }
        pub view fn run(n: u32) -> u32 {
            let p = Pair(x: 7, y: 8)
            let s = repeat(n, State(original: p, current: p), step)
            return s.current.x + s.original.x
        }
    }
    test "growth" {
        assert run(5000) == 2514
        assert run(0) == 14
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn match_can_select_local_records() {
    let source = r#"
    contract C {
        enum Side { Left, Right }
        local struct Pair { x: u32, y: u32 }
        view fn choose(side: Side) -> Pair {
            return match side {
                Left => Pair(x: 1, y: 2),
                Right => Pair(x: 3, y: 4)
            }
        }
        pub view fn read(side: Side) -> u32 { return choose(side).x }
    }
    test "match" {
        assert read(Side.Left) == 1
        assert read(Side.Right) == 3
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    assert_eq!(
        soro::run_tests(&source.replace("local struct", "struct")).unwrap(),
        1
    );
    assert!(soro::compile(&source.replace("view fn choose", "pub view fn choose")).is_err());
}

#[test]
fn local_records_never_become_host_values() {
    for member in [
        "pub fn f(p: P) -> u32 { return p.n }",
        "pub fn f() -> P { return P(n: 0) }",
        "persistent saved: P? pub fn f() {}",
        "struct Outer { p: P } pub fn f() {}",
        "pub fn f() { let x = [P(n: 1)] }",
        "pub fn f() -> Bytes { return interop::to_xdr(P(n: 1)) }",
        "pub fn f() -> bool { return P(n: 1) == P(n: 1) }",
    ] {
        let source = format!("contract C {{ local struct P {{ n: u32 }} {member} }}");
        assert!(soro::compile(&source).is_err(), "{member}");
    }
}

#[test]
fn error_enums_share_codes_and_cannot_shadow_wire_types() {
    for member in [
        "error Other = 9",
        "error Denied = 9",
        "errors { Other = 9 }",
        "errors { Denied = 9, Denied = 9 }",
        "errors { Denied = 8 }",
        "errors Access { Missing = 8 }",
        "struct Access { n: u32 }",
    ] {
        let source =
            format!("contract C {{ errors Access {{ Denied = 9 }} {member} pub fn f() {{}} }}");
        assert!(soro::compile(&source).is_err(), "{member}");
    }
    assert!(
        soro::compile("contract C { enum State { A } errors State { Denied = 9 } pub fn f() {} }")
            .is_err()
    );
}

fn published_errors(src: &str) -> Vec<(String, String, u32, String)> {
    use soroban_env_host::xdr::Limited;
    let wasm = soro::compile(src).unwrap();
    let mut published = vec![];
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CustomSection(s) = payload.unwrap()
            && s.name() == "contractspecv0"
        {
            let mut data = s.data();
            while !data.is_empty() {
                if let ScSpecEntry::UdtErrorEnumV0(group) =
                    ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap()
                {
                    for case in group.cases.iter() {
                        published.push((
                            group.name.to_string(),
                            case.name.to_string(),
                            case.value,
                            case.doc.to_string(),
                        ));
                    }
                }
            }
        }
    }
    published
}

#[test]
fn long_type_names_reach_constructors_and_xdr_without_widening_symbols() {
    use soroban_env_host::xdr::Limited;
    let name = "R".repeat(60);
    let src = r#"contract C {
        struct RecordName { value: u32 }
        union UnionName { Item(RecordName) }
        enum EnumName: u32 { First = 1 }
        pub fn make() -> UnionName { return UnionName.Item(RecordName(value: 7)) }
        pub fn first() -> EnumName { return EnumName.First }
        pub fn read(x: UnionName) -> u32 { return match x { Item(r) => r.value } }
        pub fn count(xs: [RecordName]) -> u32 { return xs.length }
    }
    test "construct" { assert read(make()) == 7 }"#
        .replace("RecordName", &name)
        .replace("UnionName", &"U".repeat(60))
        .replace("EnumName", &"E".repeat(60));
    assert_eq!(soro::run_tests(&src).unwrap(), 1);
    let wasm = soro::compile(&src).unwrap();
    let mut names = vec![];
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CustomSection(s) = payload.unwrap()
            && s.name() == "contractspecv0"
        {
            let mut data = s.data();
            while !data.is_empty() {
                match ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap() {
                    ScSpecEntry::UdtStructV0(t) => names.push(t.name.to_string()),
                    ScSpecEntry::UdtUnionV0(t) => names.push(t.name.to_string()),
                    ScSpecEntry::UdtEnumV0(t) => names.push(t.name.to_string()),
                    _ => {}
                }
            }
        }
    }
    names.sort();
    assert_eq!(names, ["E".repeat(60), name.clone(), "U".repeat(60)]);
    for invalid in [
        src.replace(&name, &"R".repeat(61)),
        src.replace("Item", &name),
        src.replace("pub fn make", &format!("pub fn {name}")),
        format!("contract C {{ pub fn f() -> Symbol {{ return '{name}' }} }}"),
    ] {
        assert!(soro::compile(&invalid).is_err());
    }
}

#[test]
fn error_cases_accept_up_to_sixty_characters() {
    let long = "E".repeat(60);
    let src = r#"contract Pair {
        errors SoroswapPairError {
            DepositInsufficientFirstLiquidity = 106,
            DepositInsufficientLiquidityMinted = 107,
            WithdrawInsufficientLiquidityBurned = 117
        }
        errors CombinedRouterError { RouterInitializeAlreadyInitialized = 504 }
        errors { LIMIT_CASE = 4 }
        instance reserve: u32
        pub fn deposit() { check false else SoroswapPairError.DepositInsufficientFirstLiquidity }
        pub fn withdraw() -> u32 { return read reserve else SoroswapPairError.WithdrawInsufficientLiquidityBurned }
        pub fn mint() -> u32 { return fail SoroswapPairError.DepositInsufficientLiquidityMinted }
        pub fn limit() { check false else LIMIT_CASE }
        pub fn initialize() { check false else RouterInitializeAlreadyInitialized }
    }
    test "SDK error names" {
        assert env::fails(deposit()) == env::error(106)
        assert env::fails(withdraw()) == env::error(117)
        assert env::fails(mint()) == env::error(107)
        assert env::fails(limit()) == env::error(Error.LIMIT_CASE)
        assert env::error(LIMIT_CASE) == env::error(4)
        assert env::fails(initialize()) == env::error(CombinedRouterError.RouterInitializeAlreadyInitialized)
        assert env::error(RouterInitializeAlreadyInitialized) == env::error(504)
    }"#.replace("LIMIT_CASE", &long);
    assert_eq!(soro::run_tests(&src).unwrap(), 1);
    assert!(published_errors(&src).contains(&("Error".into(), long.clone(), 4, String::new())));
    for invalid in [
        src.replace(&long, &"E".repeat(61)),
        src.replace(
            "else SoroswapPairError.DepositInsufficientFirstLiquidity",
            &format!("else SoroswapPairError.{long}E"),
        ),
        src.replace("env::error(4)", &format!("env::error({long}E)")),
    ] {
        assert!(soro::compile(&invalid).unwrap_err().contains("up to 60"));
    }
    for invalid in [
        src.replace("SoroswapPairError", &long),
        src.replace("pub fn deposit", &format!("pub fn {long}")),
        src.replace("env::error(4)", &format!("env::error({long}.Case)")),
        src.replace("env::error(4)", &format!("env::error({long}())")),
        src.replace("instance reserve", &format!("instance {long}")),
    ] {
        assert!(soro::compile(&invalid).unwrap_err().contains("up to 32"));
    }
}

#[test]
fn qualified_errors_keep_distinct_host_codes_and_published_cases() {
    let src = r#"contract Router {
        errors LiquidityPoolRouterError {
            /// No route.
            PoolNotFound = 301
        }
        errors PoolError {
            PoolAlreadyExists = 401,
            /// No pool.
            PoolNotFound = 404
        }
        instance pool: u32
        pub fn route() { check false else LiquidityPoolRouterError.PoolNotFound }
        pub fn get_pool() -> u32 { return read pool else PoolError.PoolNotFound }
        pub fn missing() -> u32 { return fail PoolError.PoolNotFound }
        pub fn exists() { check false else PoolAlreadyExists }
    }
    test "distinct SDK failures" {
        assert env::fails(route()) == env::error(301)
        assert env::fails(get_pool()) == env::error(404)
        assert env::fails(missing()) == env::error(404)
        assert env::fails(exists()) == env::error(401)
        assert env::error(LiquidityPoolRouterError.PoolNotFound) == env::error(301)
        assert env::error(PoolError.PoolNotFound) == env::error(404)
    }"#;
    assert_eq!(soro::run_tests(src).unwrap(), 1);
    let unknown = src.replace(
        "env::error(PoolError.PoolNotFound)",
        "env::error(PoolError.Missing)",
    );
    assert!(
        soro::run_tests(&unknown)
            .unwrap_err()
            .contains("unknown error `PoolError.Missing`")
    );
    assert_eq!(
        published_errors(src),
        [
            (
                "LiquidityPoolRouterError".into(),
                "PoolNotFound".into(),
                301,
                "No route.".into()
            ),
            (
                "PoolError".into(),
                "PoolAlreadyExists".into(),
                401,
                "".into()
            ),
            (
                "PoolError".into(),
                "PoolNotFound".into(),
                404,
                "No pool.".into()
            ),
        ]
    );
    for bad in [
        src.replace(
            "else LiquidityPoolRouterError.PoolNotFound",
            "else PoolNotFound",
        ),
        src.replace("else PoolError.PoolNotFound", "else PoolNotFound"),
        src.replace("fail PoolError.PoolNotFound", "fail PoolNotFound"),
        src.replace(
            "env::error(PoolError.PoolNotFound)",
            "env::error(PoolNotFound)",
        ),
    ] {
        assert!(
            soro::run_tests(&bad)
                .unwrap_err()
                .contains("ambiguous error")
        );
    }
    for bad in [
        "Unknown.PoolNotFound",
        "PoolError.Unknown",
        "LiquidityPoolRouterError.PoolAlreadyExists",
    ] {
        let invalid = src.replace("PoolError.PoolNotFound", bad);
        assert!(
            soro::compile(&invalid)
                .unwrap_err()
                .contains("unknown error")
        );
    }
}

#[test]
fn documentation_and_event_only_types_reach_the_wasm_spec() {
    use soroban_env_host::xdr::{Limited, ScSpecEventDataFormat, ScSpecEventParamLocationV0};
    let source = r#"
    contract Changes {
        /** Saved state. */
        struct Snapshot {
            /// New count.
            count: u32
        }
        /// Restricted operations.
        errors AccessError {
            /// Caller lacks permission.
            Denied = 9, Blocked = 8
        }
        errors {
            /// Request denied.
            Denied = 9,
            /// Cannot decrease.
            Decrease = 1
        }
        /** Count changed.
         * Includes the new state. */
        event Changed('change') {
            /// Sequence number.
            topic seq: u32,
            state: Snapshot
        }
        /// Internal only.
        fn internal() {}
        /// Publish a change.
        /// Résumé.
        pub fn publish(
            /// Next count.
            n: u32
        ) {
            check n > 0 else Denied
            emit Changed(n, Snapshot(count: n))
        }
    }
    test "published map" {
        assert publish(7) == unit
        assert events == [[self, ['change', 7], ['state': ['count': 7]]]]
        assert env::fails(publish(0)) == env::error(9)
    }"#;
    let wasm = soro::compile(source).unwrap();
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    let mut entries = vec![];
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CustomSection(s) = payload.unwrap()
            && s.name() == "contractspecv0"
        {
            let mut data = s.data();
            while !data.is_empty() {
                entries.push(
                    ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap(),
                );
            }
        }
    }
    let [
        ScSpecEntry::UdtStructV0(record),
        ScSpecEntry::UdtErrorEnumV0(access),
        ScSpecEntry::UdtErrorEnumV0(errors),
        ScSpecEntry::EventV0(event),
        ScSpecEntry::FunctionV0(function),
    ] = entries.as_slice()
    else {
        panic!("unexpected public spec: {entries:?}")
    };
    assert_eq!(record.doc.as_slice(), b"Saved state.");
    assert_eq!(record.fields[0].doc.as_slice(), b"New count.");
    assert_eq!(access.name.as_slice(), b"AccessError");
    assert_eq!(access.doc.as_slice(), b"Restricted operations.");
    assert_eq!(access.cases.len(), 2);
    assert_eq!(access.cases[0].doc.as_slice(), b"Caller lacks permission.");
    assert_eq!(access.cases[0].value, 9);
    assert_eq!(access.cases[1].name.as_slice(), b"Blocked");
    assert_eq!(errors.name.as_slice(), b"Error");
    assert_eq!(errors.cases.len(), 2);
    assert_eq!(errors.cases[0].doc.as_slice(), b"Request denied.");
    assert_eq!(errors.cases[0].value, 9);
    assert_eq!(errors.cases[1].doc.as_slice(), b"Cannot decrease.");
    assert_eq!(
        event.doc.as_slice(),
        b"Count changed.\nIncludes the new state."
    );
    assert_eq!(event.params[0].doc.as_slice(), b"Sequence number.");
    assert_eq!(
        event.params[0].location,
        ScSpecEventParamLocationV0::TopicList
    );
    assert_eq!(event.params[1].location, ScSpecEventParamLocationV0::Data);
    assert_eq!(event.data_format, ScSpecEventDataFormat::Map);
    assert_eq!(
        function.doc.as_slice(),
        "Publish a change.\nRésumé.".as_bytes()
    );
    assert_eq!(function.inputs[0].doc.as_slice(), b"Next count.");
}

#[test]
fn only_map_events_omit_absent_fields() {
    let source = r#"
    contract State {
        event Sparse('map') { previous: u32?, next: u32 }
        event Ordered('vec') vec { previous: u32?, next: u32 }
        pub fn publish() {
            emit Sparse(none, 1)
            emit Sparse(some(1), 2)
            emit Ordered(none, 1)
        }
    }
    test "wire formats" {
        assert publish() == unit
        assert events == [
            [self, ['map'], ['next': 1]],
            [self, ['map'], ['previous': 1, 'next': 2]],
            [self, ['vec'], [unit, 1]]]
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn event_declarations_enforce_the_published_shape() {
    for (declaration, call) in [
        ("event A('a') single { n: u32 }", "emit A(true)"),
        ("event A('a') vec { topic n: u32 }", "emit A()"),
        ("event A('a', 'b', 'c') {}", "emit A()"),
        ("event A() single { a: u32, b: u32 }", "emit A(1, 2)"),
        ("event A() { a: u32, topic b: u32 }", "emit A(1, 2)"),
        ("event A() { a: u32, a: u32 }", "emit A(1, 2)"),
        ("event A() {}", "emit Unknown()"),
    ] {
        let source = format!("contract C {{ {declaration} pub fn f() {{ {call} }} }}");
        assert!(soro::compile(&source).is_err(), "{source}");
    }
    let private = "contract C { private event A('a') single { n: u32 } pub fn f() { emit A(1) } }";
    assert!(soro::compile(private).unwrap_err().contains("raw event"));
    let source = format!("contract C {{ /// {}\npub fn f() {{}} }}", "é".repeat(513));
    assert!(soro::compile(&source).unwrap_err().contains("1024 bytes"));
}

#[test]
fn constant_exports_must_be_callable_host_symbols() {
    for name in ["a-b", "é", "a\0b", "__reserved", &"a".repeat(33)] {
        assert!(soro::constant_contract(name, 42).is_err(), "{name:?}");
    }
    let name = "a_012345678901234567890123456789";
    assert_eq!(name.len(), 32);
    let host = Host::test_host_with_recording_footprint();
    let wasm = soro::constant_contract(name, 42).unwrap();
    let id = host.register_test_contract_wasm(&wasm);
    let symbol = Symbol::try_from_val(&host, &name).unwrap();
    let value = host.call(id, symbol, host.vec_new().unwrap()).unwrap();
    assert_eq!(u32::try_from_val(&host, &value).unwrap(), 42);
}

#[test]
fn host_executes_tagged_u32_exports() {
    for value in [42, 0, u32::MAX] {
        let wasm = soro::constant_contract("answer", value).unwrap();
        let host = Host::test_host_with_recording_footprint();
        let address = host.register_test_contract_wasm(&wasm);
        let name = Symbol::try_from_val(&host, &"answer").unwrap();
        let result = host.call(address, name, host.vec_new().unwrap()).unwrap();
        assert_eq!(u32::try_from_val(&host, &result).unwrap(), value);
    }
}

#[test]
fn u32_power_of_two_literals_eliminate_division_and_remainder() {
    fn div_rem_counts(source: &str) -> (usize, usize) {
        let wasm = soro::compile(source).unwrap();
        let mut counts = (0, 0);
        for payload in Parser::new(0).parse_all(&wasm) {
            if let Payload::CodeSectionEntry(body) = payload.unwrap() {
                for op in body.get_operators_reader().unwrap() {
                    match op.unwrap() {
                        Operator::I64DivU => counts.0 += 1,
                        Operator::I64RemU => counts.1 += 1,
                        _ => {}
                    }
                }
            }
        }
        counts
    }

    for shift in 0..32 {
        let n = 1u32 << shift;
        let mut source = format!(
            "contract Powers {{
                pub view fn split(x: u32) -> [u32] {{ return [x / {n}, x % {n}] }}
            }}"
        );
        assert_eq!(div_rem_counts(&source), (0, 0));
        source.push_str("\ntest \"split\" {\n");
        for x in [0, n - 1, n, n + 1, u32::MAX] {
            source.push_str(&format!("assert split({x}) == [{}, {}]\n", x / n, x % n));
        }
        source.push('}');
        assert_eq!(soro::run_tests(&source).unwrap(), 1);
    }
}

#[test]
fn u32_divisors_preserve_traps_and_evaluate_dividends_once() {
    let source = r#"
    contract Divisors {
        instance count: u32
        fn next() -> u32 {
            let n = (read count ?? 0) + 1
            write count = n
            return n
        }
        pub fn once() -> [u32] {
            return [next() / 1, next() % 1, next() / 2, next() % 8, next()]
        }
        pub view fn three(x: u32) -> [u32] { return [x / 3, x % 3] }
        pub view fn div(x: u32, y: u32) -> u32 { return x / y }
        pub view fn rem(x: u32, y: u32) -> u32 { return x % y }
        pub view fn div_zero(x: u32) -> u32 { return x / 0 }
        pub view fn rem_zero(x: u32) -> u32 { return x % 0 }
    }
    test "divisors" {
        assert once() == [1, 0, 1, 4, 5]
        assert three(4294967294) == [1431655764, 2]
        assert div(19, 8) == 2
        assert rem(19, 8) == 3
        assert div(19, 5) == 3
        assert rem(19, 5) == 4
        let arith_domain = env::xdr("000000020000000100000000")
        assert env::fails(div(19, 0)) == arith_domain
        assert env::fails(rem(19, 0)) == arith_domain
        assert env::fails(div_zero(19)) == arith_domain
        assert env::fails(rem_zero(19)) == arith_domain
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn packing_unsigned_words_preserves_all_bits_and_evaluation_order() {
    let source = r#"
    contract Pack {
        instance n: u32
        fn next() -> u32 {
            let v = (read n ?? 0) + 1
            write n = v
            return v
        }
        pub fn ordered() -> u128 {
            return next() as u128 * 18446744073709551616u128 + next() as u128
        }
        pub fn pair(hi: u64, lo: u64) -> u128 {
            return hi as u128 * 18446744073709551616u128 + lo as u128
        }
    }
    test "limbs" {
        assert ordered() == 18446744073709551618u128
        assert pair(0u64, 0u64) == 0u128
        assert pair(0u64, 72057594037927936u64) == 72057594037927936u128
        assert pair(18446744073709551615u64, 18446744073709551615u64) == 340282366920938463463374607431768211455u128
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn packing_folded_casts_uses_only_word_and_object_imports() {
    let source = r#"contract Pack {
        pub fn low(hi: u64) -> u128 {
            return (hi as u128) * 18446744073709551616u128 + (1u64 as u128)
        }
        pub fn high(lo: u64) -> u128 {
            return (18446744073709551615u64 as u128) * 18446744073709551616u128 + (lo as u128)
        }
    }
    test "constant limbs" {
        assert low(1u64) == 18446744073709551617u128
        assert high(18446744073709551615u64) == 340282366920938463463374607431768211455u128
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
    let wasm = soro::compile(source).unwrap();
    let imports = Parser::new(0)
        .parse_all(&wasm)
        .find_map(|section| match section.unwrap() {
            Payload::ImportSection(s) => Some(s.count()),
            _ => None,
        });
    assert_eq!(imports, Some(2)); // obj_to_u64 and obj_from_u128_pieces
    let wide = source
        .replace("(1u64 as u128)", "18446744073709551616u128")
        .replace("18446744073709551617u128", "36893488147419103232u128");
    assert_eq!(soro::run_tests(&wide).unwrap(), 1);
    let negative = source
        .replace("(1u64 as u128)", "((-1i128) as u128)")
        .replace(
            "low(1u64) == 18446744073709551617u128",
            "fails(low(1u64)) != unit",
        );
    assert_eq!(soro::run_tests(&negative).unwrap(), 1);
}

#[test]
fn client_can_read_the_exported_signature() {
    let wasm = soro::constant_contract("answer", 42).unwrap();
    let spec = Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            Payload::CustomSection(s) if s.name() == "contractspecv0" => {
                Some(ScSpecEntry::from_xdr(s.data(), Limits::none()).unwrap())
            }
            _ => None,
        });
    let Some(ScSpecEntry::FunctionV0(f)) = spec else {
        panic!("missing function specification");
    };
    assert_eq!(f.name.0.as_slice(), b"answer");
    assert!(f.inputs.is_empty());
    assert_eq!(f.outputs.as_slice(), &[ScSpecTypeDef::U32]);
}

#[test]
fn sdk_linker_is_a_local_no_result_anchor_outside_the_spec() {
    use soroban_env_host::xdr::{ScErrorCode, ScErrorType};
    let dir = std::env::temp_dir().join(format!("soro-marker-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("soro.build.json"), r#"{"linker_marker":["C"]}"#).unwrap();
    let source = "contract C { pub fn answer() -> u32 { return 42 } }";
    let wasm = soro::Source::new(source, &dir).compile().unwrap();
    let plain = soro::compile(source).unwrap();
    let mut types = vec![];
    let mut functions = vec![];
    let mut bodies = vec![];
    let mut exports = vec![];
    for section in Parser::new(0).parse_all(&wasm) {
        match section.unwrap() {
            Payload::ImportSection(s) => assert_eq!(s.count(), 0),
            Payload::TypeSection(s) => {
                types.extend(s.into_iter_err_on_gc_types().map(Result::unwrap))
            }
            Payload::FunctionSection(s) => functions.extend(s.into_iter().map(Result::unwrap)),
            Payload::CodeSectionEntry(body) => bodies.push(body.as_bytes()),
            Payload::ExportSection(s) => {
                for e in s {
                    let e = e.unwrap();
                    assert_eq!(e.kind, wasmparser::ExternalKind::Func);
                    exports.push((e.name, e.index));
                }
            }
            _ => {}
        }
    }
    assert_eq!(exports, [("answer", 0), ("_", 1)]);
    let ty = &types[functions[1] as usize];
    assert!(ty.params().is_empty() && ty.results().is_empty());
    assert_eq!(bodies[1], [0, 0x0b]);
    fn metadata(wasm: &[u8]) -> Vec<(&str, &[u8])> {
        Parser::new(0)
            .parse_all(wasm)
            .filter_map(|p| match p.unwrap() {
                Payload::CustomSection(s) => Some((s.name(), s.data())),
                _ => None,
            })
            .collect()
    }
    assert_eq!(metadata(&wasm), metadata(&plain));
    let host = Host::test_host_with_recording_footprint();
    let name = Symbol::try_from_val(&host, &"_").unwrap();
    let call = |module: &[u8]| {
        let id = host.register_test_contract_wasm(module);
        host.call(id, name, host.vec_new().unwrap())
    };
    let error = call(&wasm).unwrap_err().error;
    assert!(error.is_type(ScErrorType::WasmVm) && error.is_code(ScErrorCode::UnexpectedSize));
    assert!(
        call(&plain)
            .unwrap_err()
            .error
            .is_code(ScErrorCode::MissingValue)
    );
    let real = source.replace("answer", "_");
    assert!(
        soro::Source::new(&real, &dir)
            .compile()
            .unwrap_err()
            .contains("conflicts")
    );
    std::fs::remove_dir_all(dir).unwrap();
    let callable = soro::compile(&real).unwrap();
    assert_eq!(
        u32::try_from_val(&host, &call(&callable).unwrap()).unwrap(),
        42
    );
}

#[test]
fn emits_local_if_joins_and_bulk_vector_keys() {
    let nested = r#"
    contract Nested {
        persistent scores[account: Address]: i128 key ['Score', account]
        persistent sole[account: Address]: u32 key [account]

        pub fn pick(user: Address, a: i128, b: i128, flag: bool) -> i128 {
            let best = if a > b { if flag { a } else { b } } else { b }
            write scores[user] = best
            write sole[user] = if best >= 0i128 { 1 } else { 0 }
            return read scores[user] ?? 0i128
        }
    }
    test "nested joins" {
        assert pick(self, 10i128, 5i128, true) == 10i128
        assert pick(self, 10i128, 5i128, false) == 5i128
        assert pick(self, -2i128, 3i128, true) == 3i128
    }"#;
    assert_eq!(soro::run_tests(nested).unwrap(), 1);
    let tallies = std::fs::read_to_string("examples/tallies/tallies.soro").unwrap();
    let token = std::fs::read_to_string("examples/token/token.soro").unwrap();
    for (name, source, bulk_only) in [
        ("nested", nested, true),
        ("tallies", tallies.as_str(), true),
        ("token", token.as_str(), false),
    ] {
        let wasm = soro::compile(source).unwrap();
        let mut imports = vec![];
        for payload in Parser::new(0).parse_all(&wasm) {
            match payload.unwrap() {
                Payload::ImportSection(reader) => {
                    for import in reader.into_imports() {
                        let import = import.unwrap();
                        imports.push((import.module, import.name));
                    }
                }
                Payload::CodeSectionEntry(body) => {
                    for op in body.get_operators_reader().unwrap() {
                        if let Operator::If { blockty } = op.unwrap() {
                            assert_eq!(
                                blockty,
                                BlockType::Empty,
                                "{name} emitted value-returning if"
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        assert!(
            imports.contains(&("v", "g")),
            "{name} should build vector keys via vec_new_from_linear_memory"
        );
        if bulk_only {
            assert!(
                !imports.contains(&("v", "6")),
                "{name} should not use incremental vec_push_back for storage keys"
            );
        }
    }
}

#[test]
fn nested_record_validation_is_recursive_for_storage_and_casts() {
    let source = r#"
    contract Nested {
        struct Inner { n: u32 }
        struct Outer { inner: Inner }
        persistent saved: Outer
        init() { write saved = Outer(inner: Inner(n: 7)) }
        pub fn read_saved() -> u32 { return (read saved else trap).inner.n }
        pub fn decode_any(raw: Any) -> u32 { let outer = raw as Outer; return outer.inner.n }
        pub fn unpack_first(items: [Outer]) -> u32 {
            let outer = items[0u32]
            unpack(outer)
            return outer.inner.n
        }
        pub fn project_first(items: [Outer]) -> u32 {
            return items[0u32].inner.n
        }
    }
    test "recursive boundary validation" {
        assert init() == unit
        assert read_saved() == 7
        let bad = ['inner': ['bad': 1u32]]
        store('Persistent', 'saved', bad)
        assert env::fails(read_saved()) != unit
        assert decode_any(['inner': ['n': 9u32]]) == 9
        assert env::fails(decode_any(bad)) != unit
        assert unpack_first([['inner': ['n': 4u32]]]) == 4
        assert env::fails(unpack_first([bad])) != unit
        assert project_first([['inner': ['n': 6u32]]]) == 6
        assert env::fails(project_first([bad])) != unit
        let mixed = ['inner': ['n': 7, 1: 2]]
        let unexpected = env::xdr("000000020000000800000008")
        store('Persistent', 'saved', mixed)
        assert env::fails(read_saved()) == unexpected
        assert env::fails(decode_any(mixed)) == unexpected
    }"#;
    assert_eq!(soro::run_tests(source).unwrap(), 1);
}

#[test]
fn blend_factory_stores_only_the_known_metadata_fields() {
    use soroban_sdk::{
        Address, BytesN, Env, IntoVal, Map, Symbol, Val, symbol_short, testutils::Address as _,
    };
    let e = Env::default();
    let wasm = soro::compile(include_str!("../examples/blend/factory.soro")).unwrap();
    let mut meta: Map<Symbol, Val> = Map::new(&e);
    meta.set(
        Symbol::new(&e, "pool_hash"),
        BytesN::from_array(&e, &[7; 32]).into_val(&e),
    );
    meta.set(
        symbol_short!("backstop"),
        Address::generate(&e).into_val(&e),
    );
    meta.set(symbol_short!("blnd_id"), Address::generate(&e).into_val(&e));
    let known = meta.clone();
    meta.set(symbol_short!("zextra"), 1u32.into_val(&e));
    let id = e.register(wasm.as_slice(), (meta,));
    let stored: Map<Symbol, Val> = e.as_contract(&id, || {
        let key = Symbol::new(&e, "PoolMeta");
        e.storage().instance().get(&key).unwrap()
    });
    assert_eq!(stored.keys(), known.keys());
}
