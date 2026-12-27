use super::*;
use num_bigint::BigInt;

// Paths contain only fixed labels and delimited decimal indices. In particular,
// arg:0/field:0 and arg:1 must never draw from the same stream.
pub(super) struct Seed {
    row: usize,
    path: String,
}

impl Seed {
    pub(super) fn new(seed: u64, row: usize, domain: &'static str) -> Self {
        Self {
            row,
            path: format!("soro-v2:{seed}:{row}/{domain}"),
        }
    }

    pub(super) fn child(&self, kind: &'static str, index: usize) -> Self {
        Self {
            row: self.row,
            path: format!("{}/{kind}:{index}", self.path),
        }
    }

    pub(super) fn bits(&self) -> [u8; 32] {
        Sha256::digest(&self.path).into()
    }

    pub(super) fn args(
        &self,
        c: &crate::ir::Contract,
        params: &[(String, Type)],
        protocol: u32,
    ) -> Result<Vec<ScVal>> {
        let mut remaining = 512usize;
        params
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| sample(c, ty, self.child("arg", i), i, 0, protocol, &mut remaining))
            .collect()
    }
}

pub(super) fn number(t: &Type, n: &BigInt) -> Result<ScVal> {
    let b = n.to_string();
    Ok(match t {
        Type::U32 => ScVal::U32(b.parse().map_err(err)?),
        Type::I32 => ScVal::I32(b.parse().map_err(err)?),
        Type::U64 => ScVal::U64(b.parse().map_err(err)?),
        Type::I64 => ScVal::I64(b.parse().map_err(err)?),
        Type::I128 | Type::U128 | Type::I256 | Type::U256 => {
            let mut data = match t {
                Type::I128 => ScVal::I128(Default::default()),
                Type::U128 => ScVal::U128(Default::default()),
                Type::I256 => ScVal::I256(Default::default()),
                _ => ScVal::U256(Default::default()),
            }
            .to_xdr(Limits::none())
            .map_err(err)?;
            let bytes = n.to_signed_bytes_be();
            let width = data.len() - 4;
            data[4..].fill(if n.sign() == num_bigint::Sign::Minus {
                255
            } else {
                0
            });
            let kept = width.min(bytes.len());
            data[4 + width - kept..].copy_from_slice(&bytes[bytes.len() - kept..]);
            ScVal::from_xdr(data, Limits::none()).map_err(err)?
        }
        _ => return Err(format!("not an integer: {t}")),
    })
}

pub(super) fn addr(i: u8) -> ContractId {
    let mut bytes = [0; 32];
    bytes[31] = i;
    contract(bytes)
}

fn account_addr(i: u8) -> ScVal {
    let mut bytes = [0; 32];
    bytes[31] = i;
    account(bytes)
}

fn muxed_account_addr(i: u8, id: u64) -> ScVal {
    let mut bytes = [0; 32];
    bytes[31] = i;
    ScVal::Address(ScAddress::MuxedAccount(MuxedEd25519Account {
        id,
        ed25519: Uint256(bytes),
    }))
}

fn muxed_contract_addr(i: u8, id: u64) -> ScVal {
    ScVal::Address(ScAddress::MuxedContract(MuxedContract {
        id,
        contract_id: addr(i),
    }))
}

fn sample(
    c: &crate::ir::Contract,
    t: &Type,
    seed: Seed,
    address_slot: usize,
    depth: u8,
    protocol: u32,
    remaining: &mut usize,
) -> Result<ScVal> {
    if depth > 8 || *remaining == 0 {
        return Err("generator shape limit".into());
    }
    *remaining -= 1;
    let row = seed.row;
    let bytes = seed.bits();
    // Row one cycles through four addresses, starting each group of children
    // one slot after its parent. This boundary pattern never seeds random data.
    let mut child_slot = address_slot;
    let mut next = |ty: &Type, kind: &'static str, i: usize| {
        child_slot += 1;
        sample(
            c,
            ty,
            seed.child(kind, i),
            child_slot,
            depth + 1,
            protocol,
            remaining,
        )
    };
    if let Some(width) = t.integer_bits() {
        let signed = t.is_signed();
        let max: BigInt = (BigInt::from(1) << (width - usize::from(signed))) - 1;
        let min = if signed {
            -(&max + BigInt::from(1))
        } else {
            0.into()
        };
        let n = match row {
            0 => 0.into(),
            1 => 1.into(),
            2 => max,
            3 => min,
            4 => max - 1,
            5 if signed => (-1).into(),
            _ if bytes[0].is_multiple_of(2) => (bytes[1] % 16).into(),
            _ if signed => BigInt::from_signed_bytes_be(&bytes[..width / 8]),
            _ => BigInt::from_bytes_be(num_bigint::Sign::Plus, &bytes[..width / 8]),
        };
        return number(t, &n);
    }
    let len = match row {
        0 => 0,
        1 => 1,
        _ => bytes[1] as usize % 5,
    };
    // Keep the initial empty/present cases and declaration-order tag sweep.
    // Later choices use this node's own path, just like collection lengths.
    let (first, variant) = if row < BOUNDARIES {
        (row == 0, row)
    } else {
        let index = u32::from_be_bytes(bytes[..4].try_into().unwrap()) as usize;
        (index.is_multiple_of(2), index)
    };
    Ok(match t {
        Type::Bool => ScVal::Bool(match row {
            0 => false,
            1 => true,
            _ => bytes[0] % 2 == 1,
        }),
        Type::Address => {
            let slot = match row {
                0 => 1,
                1 | 5 => 1 + (address_slot % 4) as u8,
                2 if c.interfaces.is_empty() => 1 + (address_slot % 4) as u8,
                _ => 1 + bytes[2] % 4,
            };
            // Keep contract fixtures 1..=4 on adversarial rows (1..=4) when the
            // contract calls external interfaces, while still covering classic
            // accounts on row 2 (without interfaces), row 5 and 25% of random rows.
            let use_account = match row {
                0 | 1 | 3 | 4 => false,
                2 => c.interfaces.is_empty(),
                5 => true,
                _ => bytes[3].is_multiple_of(4),
            };
            if use_account {
                account_addr(slot)
            } else {
                address(&addr(slot))
            }
        }
        Type::MuxedAddress => {
            let slot = match row {
                0 => 1,
                1..=5 => 1 + (address_slot % 4) as u8,
                _ => 1 + bytes[2] % 4,
            };
            let mux_id = || match bytes[4] % 4 {
                0 => 0,
                1 => 1,
                2 => u64::MAX,
                _ => u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
            };
            match row {
                0 | 1 => address(&addr(slot)),
                2 => account_addr(slot),
                3 if protocol >= 23 => muxed_account_addr(slot, 1 + address_slot as u64),
                3 => account_addr(slot),
                4 if protocol >= 30 => muxed_contract_addr(slot, 1 + address_slot as u64),
                4 if protocol >= 23 => muxed_account_addr(slot, u64::MAX),
                4 => address(&addr(slot)),
                5 if protocol >= 23 => muxed_account_addr(slot, 0),
                5 => account_addr(slot),
                _ => {
                    let variants = if protocol >= 30 {
                        4
                    } else if protocol >= 23 {
                        3
                    } else {
                        2
                    };
                    match bytes[3] % variants {
                        0 => address(&addr(slot)),
                        1 => account_addr(slot),
                        2 => muxed_account_addr(slot, mux_id()),
                        _ => muxed_contract_addr(slot, mux_id()),
                    }
                }
            }
        }
        Type::String => ScVal::String(ScString("soro"[..len].try_into().map_err(err)?)),
        Type::Symbol => symbol(if first { "A" } else { "token" })?,
        Type::Bytes => ScVal::Bytes(bytes[..len].to_vec().try_into().map_err(err)?),
        Type::Val => ScVal::U32(bytes[1].into()),
        Type::Unit => ScVal::Void,
        Type::Fixed(n) if *n <= 65536 => ScVal::Bytes(
            (0..*n as usize)
                .map(|i| bytes[i % 32])
                .collect::<Vec<_>>()
                .try_into()
                .map_err(err)?,
        ),
        Type::Optional(ty) => {
            if first {
                ScVal::Void
            } else {
                next(ty, "some", 0)?
            }
        }
        Type::Vector(ty) => vector(
            (0..len)
                .map(|i| next(ty, "element", i))
                .collect::<Result<_>>()?,
        )?,
        Type::Map(k, v) => {
            let mut pairs = BTreeMap::new();
            for i in 0..len {
                pairs.insert(next(k, "key", i)?, next(v, "value", i)?);
            }
            ScVal::Map(Some(
                pairs
                    .into_iter()
                    .map(|(key, val)| ScMapEntry { key, val })
                    .collect::<Vec<_>>()
                    .try_into()
                    .map_err(err)?,
            ))
        }
        Type::Tuple(fields) => vector(
            fields
                .iter()
                .enumerate()
                .map(|(i, x)| next(x, "tuple", i))
                .collect::<Result<_>>()?,
        )?,
        Type::Named(t) if let Some(fields) = c.records.get(t) => {
            let mut entries = vec![];
            for (i, (n, ty)) in fields.iter().enumerate() {
                entries.push(ScMapEntry {
                    key: symbol(n)?,
                    val: next(ty, "field", i)?,
                });
            }
            entries.sort_by(|a, b| a.key.cmp(&b.key));
            ScVal::Map(Some(entries.try_into().map_err(err)?))
        }
        Type::Named(t)
            if let Some(tags) = c.enums.get(t)
                && !tags.is_empty() =>
        {
            vector(vec![symbol(&tags[variant % tags.len()])?])?
        }
        Type::Named(t) if let Some(schema) = c.schemas.get(t) => match schema {
            syntax::Schema::Tuple(xs) => vector(
                xs.iter()
                    .enumerate()
                    .map(|(i, ty)| next(ty, "tuple", i))
                    .collect::<Result<_>>()?,
            )?,
            syntax::Schema::Numeric(xs) if !xs.is_empty() => ScVal::U32(xs[variant % xs.len()].1),
            syntax::Schema::Union(xs) if !xs.is_empty() => {
                let (tag, fields) = &xs[variant % xs.len()];
                let mut args = vec![symbol(tag)?];
                for (i, ty) in fields.iter().enumerate() {
                    args.push(next(ty, "payload", i)?);
                }
                vector(args)?
            }
            _ => return Err(format!("unsupported generator for {t}")),
        },
        _ => return Err(format!("unsupported generator for {t}")),
    })
}

fn xdr_literal(v: &ScVal) -> String {
    format!(
        "env::xdr(\"{}\")",
        v.to_xdr(Limits::none())
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    )
}

fn literal_inner(v: &ScVal, protocol: u32, depth: usize, budget: &mut usize) -> String {
    match v {
        ScVal::Bool(x) => x.to_string(),
        ScVal::Void => "unit".into(),
        ScVal::U32(x) => x.to_string(),
        ScVal::Address(ScAddress::Contract(id)) if id.0.0[..31] == [0; 31] => {
            format!("env::address({})", id.0.0[31])
        }
        ScVal::Address(ScAddress::Contract(id)) => format!("env::address(\"{id}\")"),
        ScVal::Address(ScAddress::Account(id)) => format!("env::address(\"{id}\")"),
        ScVal::Address(ScAddress::MuxedAccount(id)) if protocol >= 23 => {
            format!("env::muxed_address(\"{id}\")")
        }
        ScVal::Address(ScAddress::MuxedContract(id)) if protocol >= 30 => {
            format!("env::muxed_address(\"{id}\")")
        }
        ScVal::Error(ScError::Contract(code)) => format!("env::error({code})"),
        ScVal::Symbol(s) => match std::str::from_utf8(s.0.as_slice()) {
            Ok(text)
                if !text.is_empty()
                    && text.len() <= 32
                    && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') =>
            {
                format!("'{text}'")
            }
            _ => xdr_literal(v),
        },
        ScVal::Vec(Some(items)) if depth > 0 && *budget > 0 && items.len() <= 32 => {
            *budget -= 1;
            format!(
                "[{}]",
                items
                    .iter()
                    .map(|item| literal_inner(item, protocol, depth - 1, budget))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        ScVal::Map(Some(entries))
            if depth > 0
                && *budget > 0
                && entries.len() <= 32
                && entries.windows(2).all(|w| w[0].key < w[1].key) =>
        {
            *budget -= 1;
            if entries.is_empty() {
                "[:]".into()
            } else {
                format!(
                    "[{}]",
                    entries
                        .iter()
                        .map(|entry| format!(
                            "{}: {}",
                            literal_inner(&entry.key, protocol, depth - 1, budget),
                            literal_inner(&entry.val, protocol, depth - 1, budget)
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        _ => xdr_literal(v),
    }
}

pub(super) fn literal(v: &ScVal, protocol: u32) -> String {
    let mut budget = 64;
    literal_inner(v, protocol, 6, &mut budget)
}

#[test]
fn nested_paths_have_distinct_repeatable_samples() {
    // Bytes32 exposes all the sampled bits, even in the single-element row.
    let c = syntax::parse(
        "contract Example {
            struct Item { data: (Bytes32?, [Bytes32], [Bytes32: Bytes32]) }
            pub fn check_items(item: Item, other: (Bytes32?, [Bytes32], [Bytes32: Bytes32])) {}
        }",
        Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    let params = &c.functions[0].params;
    let inputs = |seed, row| {
        Seed::new(seed, row, "property")
            .args(&c, params, 30)
            .unwrap()
    };
    for row in 1..16 {
        let args = inputs(42, row);
        assert_eq!(args, inputs(42, row));
        assert_ne!(args, inputs(43, row));
        assert_ne!(args, inputs(42, row + 1));
        let ScVal::Map(Some(record)) = &args[0] else {
            panic!("expected record");
        };
        let mut seen = std::collections::BTreeSet::new();
        for tuple in [&record[0].val, &args[1]] {
            let ScVal::Vec(Some(fields)) = tuple else {
                panic!("expected tuple");
            };
            let [optional, ScVal::Vec(Some(items)), ScVal::Map(Some(entries))] = fields.as_slice()
            else {
                panic!("expected option, vector and map");
            };
            if *optional == ScVal::Void {
                assert!(row >= BOUNDARIES);
            } else {
                assert!(matches!(optional, ScVal::Bytes(_)) && seen.insert(optional));
            }
            for item in items.iter() {
                assert!(seen.insert(item));
            }
            for entry in entries.iter() {
                assert!(seen.insert(&entry.key));
                assert!(seen.insert(&entry.val));
            }
        }
        if row == 1 {
            assert_eq!(seen.len(), 8);
        }
    }
}

#[test]
fn boundary_rows_keep_shared_integers_and_cycling_addresses() {
    let c = syntax::parse(
        "contract Example {
            pub fn f(a: Address, pair: (Address, Address), n: i32, m: i32) {}
        }",
        Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    let boundaries = [0, 1, i32::MAX, i32::MIN, i32::MAX - 1, -1];
    for (row, n) in boundaries.into_iter().enumerate() {
        let args = Seed::new(42, row, "property")
            .args(&c, &c.functions[0].params, 30)
            .unwrap();
        assert_eq!(args[2..], [ScVal::I32(n), ScVal::I32(n)]);
        if row < 2 {
            assert_eq!(args[0], address(&addr(1)));
            let pair = if row == 0 { [1, 1] } else { [3, 4] };
            let expected = pair.map(|i| address(&addr(i)));
            assert_eq!(args[1], vector(expected.into()).unwrap());
        }
    }
}

#[test]
fn address_and_muxed_generators_cover_variants_and_respect_protocol_gates() {
    let plain = syntax::parse(
        "contract Example { pub fn pay(a: Address, m: MuxedAddress) {} }",
        Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    let params = &plain.functions[0].params;

    // Without interfaces, Address covers both Contract and Account within boundaries.
    let mut addr_kinds = [false; 2];
    let mut mux30_kinds = [false; 4];
    for row in 0..BOUNDARIES {
        let args = Seed::new(0, row, "property")
            .args(&plain, params, 30)
            .unwrap();
        match &args[0] {
            ScVal::Address(ScAddress::Contract(_)) => addr_kinds[0] = true,
            ScVal::Address(ScAddress::Account(_)) => addr_kinds[1] = true,
            other => panic!("unexpected Address sample: {other:?}"),
        }
        match &args[1] {
            ScVal::Address(ScAddress::Contract(_)) => mux30_kinds[0] = true,
            ScVal::Address(ScAddress::Account(_)) => mux30_kinds[1] = true,
            ScVal::Address(ScAddress::MuxedAccount(_)) => mux30_kinds[2] = true,
            ScVal::Address(ScAddress::MuxedContract(_)) => mux30_kinds[3] = true,
            other => panic!("unexpected MuxedAddress sample: {other:?}"),
        }
    }
    assert_eq!(addr_kinds, [true; 2]);
    assert_eq!(mux30_kinds, [true; 4]);

    // Protocol 28 must never generate MuxedContract; protocol 22 must only generate Contract/Account.
    let mut mux28_kinds = [false; 3];
    for row in 0..64 {
        let args28 = Seed::new(7, row, "property")
            .args(&plain, params, 28)
            .unwrap();
        match &args28[1] {
            ScVal::Address(ScAddress::Contract(_)) => mux28_kinds[0] = true,
            ScVal::Address(ScAddress::Account(_)) => mux28_kinds[1] = true,
            ScVal::Address(ScAddress::MuxedAccount(_)) => mux28_kinds[2] = true,
            other => panic!("protocol 28 generated forbidden variant: {other:?}"),
        }
        let args22 = Seed::new(7, row, "property")
            .args(&plain, params, 22)
            .unwrap();
        assert!(matches!(
            args22[1],
            ScVal::Address(ScAddress::Contract(_) | ScAddress::Account(_))
        ));
    }
    assert_eq!(mux28_kinds, [true; 3]);

    // Contracts with interfaces preserve deterministic contract fixtures 1..=4 on adversarial rows 1..=4.
    let with_iface = syntax::parse(
        "contract Caller {
            interface Peer { fn ping() }
            pub fn run(peer: Address) { call Peer(peer).ping() }
        }",
        Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    for row in 1..=4 {
        let args = Seed::new(0, row, "sequence")
            .args(&with_iface, &with_iface.functions[0].params, 30)
            .unwrap();
        assert!(
            matches!(
                &args[0],
                ScVal::Address(ScAddress::Contract(id))
                    if id.0.0[..31] == [0; 31] && (1..=4).contains(&id.0.0[31])
            ),
            "row {row} lost adversarial contract fixture: {:?}",
            args[0]
        );
    }
    let row5 = Seed::new(0, 5, "sequence")
        .args(&with_iface, &with_iface.functions[0].params, 30)
        .unwrap();
    assert!(matches!(row5[0], ScVal::Address(ScAddress::Account(_))));
}

#[test]
fn literal_formats_strkeys_composites_and_respects_protocol() {
    let small_contract = address(&addr(3));
    assert_eq!(literal(&small_contract, 30), "env::address(3)");

    let explicit_contract = address(&contract([7; 32]));
    let expected_c = format!("env::address(\"{}\")", contract([7; 32]));
    assert_eq!(literal(&explicit_contract, 30), expected_c);

    let explicit_account = account([9; 32]);
    let expected_g = format!(
        "env::address(\"{}\")",
        AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([9; 32])))
    );
    assert_eq!(literal(&explicit_account, 30), expected_g);

    let mux_acct = muxed_account_addr(2, 42);
    let ScVal::Address(ScAddress::MuxedAccount(ref m)) = mux_acct else {
        unreachable!()
    };
    assert_eq!(
        literal(&mux_acct, 30),
        format!("env::muxed_address(\"{m}\")")
    );
    assert_eq!(
        literal(&mux_acct, 28),
        format!("env::muxed_address(\"{m}\")")
    );
    assert!(literal(&mux_acct, 22).starts_with("env::xdr(\""));

    let mux_contract = muxed_contract_addr(2, 99);
    let ScVal::Address(ScAddress::MuxedContract(ref w)) = mux_contract else {
        unreachable!()
    };
    assert_eq!(
        literal(&mux_contract, 30),
        format!("env::muxed_address(\"{w}\")")
    );
    assert!(literal(&mux_contract, 28).starts_with("env::xdr(\""));

    // Composite Vec and Map retain readable StrKeys and round-trip identically.
    let composite = vector(vec![
        small_contract,
        explicit_contract,
        explicit_account,
        mux_acct,
        mux_contract,
        ScVal::Map(Some(
            vec![ScMapEntry {
                key: symbol("note").unwrap(),
                val: ScVal::String(ScString("hi\n\"ok\"".try_into().unwrap())),
            }]
            .try_into()
            .unwrap(),
        )),
        ScVal::Error(ScError::Contract(17)),
        ScVal::I32(i32::MIN),
        ScVal::U64(u64::MAX),
    ])
    .unwrap();
    let rendered = literal(&composite, 30);
    assert!(rendered.contains("env::address(3)"), "{rendered}");
    assert!(rendered.contains("env::address(\"C"), "{rendered}");
    assert!(rendered.contains("env::address(\"G"), "{rendered}");
    assert!(rendered.contains("env::muxed_address(\"M"), "{rendered}");
    assert!(rendered.contains("env::muxed_address(\"W"), "{rendered}");
    assert!(rendered.contains("env::error(17)"), "{rendered}");
    let suite = format!(
        "contract Echo {{ pub fn ok() -> bool {{ return true }} }}
         test \"roundtrip\" {{ assert env::same_value({rendered}, {}) }}",
        xdr_literal(&composite)
    );
    assert_eq!(crate::run_tests(&suite).unwrap(), 1);
}
