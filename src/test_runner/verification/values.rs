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
    ) -> Result<Vec<ScVal>> {
        let mut remaining = 512usize;
        params
            .iter()
            .enumerate()
            .map(|(i, (_, ty))| sample(c, ty, self.child("arg", i), i, 0, &mut remaining))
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

fn sample(
    c: &crate::ir::Contract,
    t: &Type,
    seed: Seed,
    address_slot: usize,
    depth: u8,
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
        sample(c, ty, seed.child(kind, i), child_slot, depth + 1, remaining)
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
        Type::Address | Type::MuxedAddress => address(&addr(match row {
            0 => 1,
            1 => 1 + (address_slot % 4) as u8,
            _ => 1 + bytes[2] % 4,
        })),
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

pub(super) fn literal(v: &ScVal) -> String {
    match v {
        ScVal::Bool(x) => x.to_string(),
        ScVal::U32(x) => x.to_string(),
        ScVal::Address(ScAddress::Contract(id)) if id.0.0[..31] == [0; 31] => {
            format!("env::address({})", id.0.0[31])
        }
        _ => format!(
            "env::xdr(\"{}\")",
            v.to_xdr(Limits::none())
                .unwrap()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        ),
    }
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
    let inputs = |seed, row| Seed::new(seed, row, "property").args(&c, params).unwrap();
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
            .args(&c, &c.functions[0].params)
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
