use super::*;
use crate::ir::{Shape, Type, integer};
use num_bigint::BigInt;

// Edge rows are deterministic, followed by seeded full-width and small values.
pub(super) fn bits(seed: u64, row: usize, column: usize) -> [u8; 32] {
    Sha256::digest(format!("soro-v1:{seed}:{row}:{column}")).into()
}

pub(super) fn number(t: &str, n: &BigInt) -> Result<ScVal> {
    let b = n.to_string();
    Ok(match t {
        "u32" => ScVal::U32(b.parse().map_err(err)?),
        "i32" => ScVal::I32(b.parse().map_err(err)?),
        "u64" => ScVal::U64(b.parse().map_err(err)?),
        "i64" => ScVal::I64(b.parse().map_err(err)?),
        "i128" | "u128" | "i256" | "u256" => {
            let mut data = match t {
                "i128" => ScVal::I128(Default::default()),
                "u128" => ScVal::U128(Default::default()),
                "i256" => ScVal::I256(Default::default()),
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

pub(super) fn args(
    c: &crate::ir::Contract,
    params: &[(String, Type)],
    seed: u64,
    row: usize,
) -> Result<Vec<ScVal>> {
    let mut remaining = 512usize;
    params
        .iter()
        .enumerate()
        .map(|(i, (_, ty))| sample(c, ty, seed, row, i, 0, &mut remaining))
        .collect()
}
fn sample(
    c: &crate::ir::Contract,
    ty: &Type,
    seed: u64,
    row: usize,
    col: usize,
    depth: u8,
    remaining: &mut usize,
) -> Result<ScVal> {
    let t = ty.as_str();
    if depth > 8 || *remaining == 0 {
        return Err("generator shape limit".into());
    }
    *remaining -= 1;
    let bytes = bits(seed, row, col);
    let mut next = |ty: &Type, i: usize| {
        sample(
            c,
            ty,
            seed,
            row,
            col.wrapping_mul(37).wrapping_add(i + 1),
            depth + 1,
            remaining,
        )
    };
    if integer(t) {
        let width: usize = t[1..].parse().map_err(err)?;
        let signed = t.starts_with('i');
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
    Ok(match t {
        "bool" => ScVal::Bool(match row {
            0 => false,
            1 => true,
            _ => bytes[0] % 2 == 1,
        }),
        "Address" | "MuxedAddress" => address(&addr(match row {
            0 => 1,
            1 => 1 + (col % 4) as u8,
            _ => 1 + bytes[2] % 4,
        })),
        "String" => ScVal::String(ScString("soro"[..len].try_into().map_err(err)?)),
        "Symbol" => symbol(if row == 0 { "A" } else { "token" })?,
        "Bytes" => ScVal::Bytes(bytes[..len].to_vec().try_into().map_err(err)?),
        "Val" => ScVal::U32(bytes[1].into()),
        "Unit" => ScVal::Void,
        _ if let Shape::Fixed(n) = ty.shape
            && n <= 65536 =>
        {
            ScVal::Bytes(
                (0..n as usize)
                    .map(|i| bytes[i % 32])
                    .collect::<Vec<_>>()
                    .try_into()
                    .map_err(err)?,
            )
        }
        _ if let Shape::Optional(ty) = &ty.shape => {
            if row == 0 {
                ScVal::Void
            } else {
                next(ty, 0)?
            }
        }
        _ if let Shape::Vector(ty) = &ty.shape => {
            vector((0..len).map(|i| next(ty, i)).collect::<Result<_>>()?)?
        }
        _ if let Shape::Map(k, v) = &ty.shape => {
            let mut pairs = BTreeMap::new();
            for i in 0..len {
                pairs.insert(next(k, i * 2)?, next(v, i * 2 + 1)?);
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
        _ if let Shape::Tuple(fields) = &ty.shape => vector(
            fields
                .iter()
                .enumerate()
                .map(|(i, x)| next(x, i))
                .collect::<Result<_>>()?,
        )?,
        _ if let Some(fields) = c.records.get(t) => {
            let mut entries = vec![];
            for (i, (n, ty)) in fields.iter().enumerate() {
                entries.push(ScMapEntry {
                    key: symbol(n)?,
                    val: next(ty, i)?,
                });
            }
            entries.sort_by(|a, b| a.key.cmp(&b.key));
            ScVal::Map(Some(entries.try_into().map_err(err)?))
        }
        _ if let Some(tags) = c.enums.get(t)
            && !tags.is_empty() =>
        {
            vector(vec![symbol(&tags[row % tags.len()])?])?
        }
        _ if let Some(schema) = c.schemas.get(t) => match schema {
            syntax::Schema::Tuple(xs) => vector(
                xs.iter()
                    .enumerate()
                    .map(|(i, ty)| next(ty, i))
                    .collect::<Result<_>>()?,
            )?,
            syntax::Schema::Numeric(xs) if !xs.is_empty() => ScVal::U32(xs[row % xs.len()].1),
            syntax::Schema::Union(xs) if !xs.is_empty() => {
                let (tag, fields) = &xs[row % xs.len()];
                let mut args = vec![symbol(tag)?];
                for (i, ty) in fields.iter().enumerate() {
                    args.push(next(ty, i)?);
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
