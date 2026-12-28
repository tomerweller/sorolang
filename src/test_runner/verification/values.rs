use super::*;
use num_bigint::BigInt;

// Paths contain only fixed labels and delimited decimal indices. In particular,
// arg:0/field:0 and arg:1 must never draw from the same stream.
pub(super) struct Seed {
    row: usize,
    path: String,
    adversarial: bool,
}

impl Seed {
    pub(super) fn new(seed: u64, row: usize, domain: &'static str) -> Self {
        Self {
            row,
            adversarial: false,
            path: format!("soro-v3:{seed}:{row}/{domain}"),
        }
    }

    pub(super) fn with_adversary(mut self, active: bool) -> Self {
        self.adversarial = active;
        self
    }

    pub(super) fn child(&self, kind: &'static str, index: usize) -> Self {
        Self {
            row: self.row,
            adversarial: self.adversarial,
            path: format!("{}/{kind}:{index}", self.path),
        }
    }

    pub(super) fn bits(&self) -> [u8; 32] {
        Sha256::digest(&self.path).into()
    }

    fn sample_address(&self, ty: &Type, index: usize, bytes: &[u8; 32]) -> Result<ScVal> {
        // Quick runs authorize the account on row 2 and deny it on row 5.
        // Reserve row 2 for a contract only when a reject adversary is installed.
        let account_row = self.row == 5 || (self.row == 2 && !self.adversarial);
        let slot = match self.row {
            0 => 1,
            1 => 1 + (index % 4) as u32,
            2..=5 if account_row || *ty == Type::MuxedAddress => 1 + (index % 4) as u32,
            _ => 1 + u32::from(bytes[2] % 4),
        };
        let contract = ScAddress::Contract(fixture_contract(slot));
        let account = fixture_account(slot);
        if *ty == Type::Address {
            let classic = account_row || (self.row >= BOUNDARIES && bytes[3].is_multiple_of(4));
            return Ok(ScVal::Address(if classic { account } else { contract }));
        }
        match self.row {
            0 | 1 => Ok(ScVal::Address(contract)),
            2 => Ok(ScVal::Address(account)),
            3 => make_muxed_address(&account, 1 + index as u64),
            4 => make_muxed_address(&contract, 1 + index as u64),
            5 => make_muxed_address(&account, 0),
            _ => {
                let id = match bytes[4] % 4 {
                    0 => 0,
                    1 => 1,
                    2 => u64::MAX,
                    _ => u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
                };
                match bytes[3] % 4 {
                    0 => Ok(ScVal::Address(contract)),
                    1 => Ok(ScVal::Address(account)),
                    2 => make_muxed_address(&account, id),
                    _ => make_muxed_address(&contract, id),
                }
            }
        }
    }

    pub(super) fn args(
        &self,
        c: &crate::ir::Contract,
        params: &[(String, Type)],
    ) -> Result<Vec<ScVal>> {
        self.generate(c, params, true)
    }

    pub(super) fn simplest_args(
        c: &crate::ir::Contract,
        params: &[(String, Type)],
    ) -> Result<Vec<ScVal>> {
        Self::new(0, 0, "shrink").generate(c, params, false)
    }

    fn generate(
        &self,
        c: &crate::ir::Contract,
        params: &[(String, Type)],
        expand: bool,
    ) -> Result<Vec<ScVal>> {
        let mut budget = Budget {
            contract: c,
            sizes: BTreeMap::new(),
            spare: NODES,
        };
        // Reserve all required fields first. Optional children and collections
        // can spend the remainder without starving a later argument.
        for (name, ty) in params {
            let required = budget.minimum(ty, 0);
            budget.spare = budget.spare.checked_sub(required).ok_or_else(|| {
                format!("cannot generate {name}: {ty}: no value fits within depth {DEPTH} and {NODES} nodes")
            })?;
        }
        // Row zero normally explores the first declared variant, which may
        // itself be recursive. Shrinking should use only the reserved nodes.
        if !expand {
            budget.spare = 0;
        }
        params
            .iter()
            .enumerate()
            .map(|(i, (name, ty))| {
                sample(ty, self.child("arg", i), i, 0, &mut budget)
                    .map_err(|e| format!("cannot generate {name}: {ty}: {e}"))
            })
            .collect()
    }
}

const DEPTH: u8 = 8;
const NODES: usize = 512;

struct Budget<'a> {
    contract: &'a crate::ir::Contract,
    sizes: BTreeMap<(&'a str, u8), usize>,
    spare: usize,
}

impl<'a> Budget<'a> {
    fn fields(&mut self, fields: &'a [Type], depth: u8) -> usize {
        fields.iter().map(|t| self.minimum(t, depth + 1)).sum()
    }

    // A missing optional, empty collection or scalar takes one node. Memoize
    // named types at each depth to bound work on recursive union alternatives.
    fn minimum(&mut self, ty: &'a Type, depth: u8) -> usize {
        if depth > DEPTH {
            return NODES + 1;
        }
        if let Type::Tuple(fields) = ty {
            return 1 + self.fields(fields, depth);
        }
        let Some(name) = ty.name() else { return 1 };
        if let Some(&size) = self.sizes.get(&(name, depth)) {
            return size;
        }
        let c = self.contract;
        let children = match c.schemas.get(name) {
            Some(syntax::Schema::Tuple(fields)) => self.fields(fields, depth),
            Some(syntax::Schema::Union(cases)) => cases
                .iter()
                .map(|(_, fields)| self.fields(fields, depth))
                .min()
                .unwrap_or(NODES),
            _ => c
                .records
                .get(name)
                .into_iter()
                .flatten()
                .map(|(_, t)| self.minimum(t, depth + 1))
                .sum(),
        };
        let size = 1 + children.min(NODES);
        self.sizes.insert((name, depth), size);
        size
    }

    fn count(&mut self, ty: &'a Type, depth: u8, wanted: usize) -> usize {
        let cost = ty
            .children()
            .map(|t| self.minimum(t, depth + 1))
            .sum::<usize>();
        let n = wanted.min(self.spare / cost);
        self.spare -= n * cost;
        n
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

fn sample<'a>(
    t: &'a Type,
    seed: Seed,
    address_slot: usize,
    depth: u8,
    budget: &mut Budget<'a>,
) -> Result<ScVal> {
    let c = budget.contract;
    let row = seed.row;
    let bytes = seed.bits();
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
            // All 32 bytes supply a 256-bit sample. Draw the choice on its
            // own path so full-width values can have any leading byte.
            _ if seed.child("small", 0).bits()[0].is_multiple_of(2) => (bytes[1] % 16).into(),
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
    // Row one cycles through four addresses, starting each group of children
    // one slot after its parent. This boundary pattern never seeds random data.
    let mut child_slot = address_slot;
    let mut next = |ty: &'a Type, kind: &'static str, i: usize, budget: &mut Budget<'a>| {
        child_slot += 1;
        sample(ty, seed.child(kind, i), child_slot, depth + 1, budget)
    };
    Ok(match t {
        Type::Bool => ScVal::Bool(match row {
            0 => false,
            1 => true,
            _ => bytes[0] % 2 == 1,
        }),
        Type::Address | Type::MuxedAddress => seed.sample_address(t, address_slot, &bytes)?,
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
            if first || budget.count(t, depth, 1) == 0 {
                ScVal::Void
            } else {
                next(ty, "some", 0, budget)?
            }
        }
        Type::Vector(ty) => vector(
            (0..budget.count(t, depth, len))
                .map(|i| next(ty, "element", i, budget))
                .collect::<Result<_>>()?,
        )?,
        Type::Map(k, v) => {
            let mut pairs = BTreeMap::new();
            for i in 0..budget.count(t, depth, len) {
                pairs.insert(next(k, "key", i, budget)?, next(v, "value", i, budget)?);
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
                .map(|(i, x)| next(x, "tuple", i, budget))
                .collect::<Result<_>>()?,
        )?,
        Type::Named(t) if let Some(fields) = c.records.get(t) => {
            let mut entries = vec![];
            for (i, (n, ty)) in fields.iter().enumerate() {
                entries.push(ScMapEntry {
                    key: symbol(n)?,
                    val: next(ty, "field", i, budget)?,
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
        Type::Named(name) if let Some(schema) = c.schemas.get(name) => match schema {
            syntax::Schema::Tuple(xs) => vector(
                xs.iter()
                    .enumerate()
                    .map(|(i, ty)| next(ty, "tuple", i, budget))
                    .collect::<Result<_>>()?,
            )?,
            syntax::Schema::Numeric(xs) if !xs.is_empty() => ScVal::U32(xs[variant % xs.len()].1),
            syntax::Schema::Union(xs) if !xs.is_empty() => {
                let chosen = &xs[variant % xs.len()];
                let minimum = budget.minimum(t, depth) - 1;
                let extra = budget.fields(&chosen.1, depth) - minimum;
                let (tag, fields) = if extra <= budget.spare {
                    budget.spare -= extra;
                    chosen
                } else {
                    xs.iter()
                        .find(|(_, fields)| budget.fields(fields, depth) == minimum)
                        .expect("the smallest variant was reserved")
                };
                let mut args = vec![symbol(tag)?];
                for (i, ty) in fields.iter().enumerate() {
                    args.push(next(ty, "payload", i, budget)?);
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
        hex::encode(v.to_xdr(Limits::none()).unwrap())
    )
}

fn literal_inner(v: &ScVal, depth: usize, budget: &mut usize) -> String {
    match v {
        ScVal::Bool(x) => x.to_string(),
        ScVal::Void => "unit".into(),
        ScVal::U32(x) => x.to_string(),
        ScVal::Address(ScAddress::Contract(id)) if id.0.0[..31] == [0; 31] => {
            format!("env::address({})", id.0.0[31])
        }
        ScVal::Address(ScAddress::Contract(id)) => format!("env::address(\"{id}\")"),
        ScVal::Address(ScAddress::Account(id)) => format!("env::address(\"{id}\")"),
        ScVal::Address(ScAddress::MuxedAccount(id)) => {
            format!("env::muxed_address(\"{id}\")")
        }
        ScVal::Address(ScAddress::MuxedContract(id)) => {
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
                    .map(|item| literal_inner(item, depth - 1, budget))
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
                            literal_inner(&entry.key, depth - 1, budget),
                            literal_inner(&entry.val, depth - 1, budget)
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        _ => xdr_literal(v),
    }
}

pub(super) fn literal(v: &ScVal) -> String {
    let mut budget = 64;
    literal_inner(v, 6, &mut budget)
}

pub(super) fn no_larger(candidate: &ScVal, original: &ScVal) -> bool {
    literal(candidate).len() <= literal(original).len()
}

#[test]
fn full_width_integers_can_start_with_zero_even_at_256_bits() {
    let c = syntax::parse("contract Example { pub fn noop() {} }", Path::new("."))
        .and_then(crate::ir::check)
        .unwrap()
        .contract;
    for ty in [Type::U32, Type::I32, Type::U256, Type::I256] {
        let params = [("n".into(), ty.clone())];
        let mut leading = std::collections::BTreeSet::new();
        let mut small = 0;
        for row in BOUNDARIES..1024 {
            let seed = Seed::new(42, row, "property");
            let args = seed.args(&c, &params).unwrap();
            assert_eq!(args, seed.args(&c, &params).unwrap());
            let xdr = args[0].to_xdr(Limits::none()).unwrap();
            let n = BigInt::from_bytes_be(num_bigint::Sign::Plus, &xdr[4..]);
            if n < 16.into() {
                small += 1;
            } else {
                leading.insert(xdr[4]);
            }
        }
        assert!((400..600).contains(&small), "{ty}: {small} small samples");
        assert!(leading.contains(&0) && leading.len() > 128, "{ty}");
    }
}

#[test]
fn bounded_unions_use_a_base_case_and_reserve_all_arguments() {
    let c = syntax::parse(
        "contract Example {
            union Tree { Pair(Tree, Tree), Leaf(u32) }
            pub fn f(a: Tree, b: Tree, tail: u32) {}
        }",
        Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    fn nodes(tree: &ScVal, depth: u8) -> usize {
        assert!(depth < DEPTH);
        let ScVal::Vec(Some(fields)) = tree else {
            panic!("expected union")
        };
        match fields.as_slice() {
            [tag, ScVal::U32(_)] if *tag == symbol("Leaf").unwrap() => 2,
            [tag, a, b] if *tag == symbol("Pair").unwrap() => {
                1 + nodes(a, depth + 1) + nodes(b, depth + 1)
            }
            _ => panic!("invalid tree"),
        }
    }
    let params = &c.functions[0].params;
    let args = Seed::new(0, 0, "property").args(&c, params).unwrap();
    let a = nodes(&args[0], 0);
    let b = nodes(&args[1], 0);
    assert!(a > b && b > 2 && a + b < NODES);
    assert_eq!(args[2], ScVal::U32(0));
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
            assert_eq!(args[0], address(&fixture_contract(1)));
            let pair = if row == 0 { [1, 1] } else { [3, 4] };
            let expected = pair.map(|i| address(&fixture_contract(i)));
            assert_eq!(args[1], vector(expected.into()).unwrap());
        }
    }
}

#[test]
fn address_and_muxed_generators_cover_variants() {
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
    let mut mux_kinds = [false; 4];
    for row in 0..BOUNDARIES {
        let args = Seed::new(0, row, "property").args(&plain, params).unwrap();
        match &args[0] {
            ScVal::Address(ScAddress::Contract(_)) => addr_kinds[0] = true,
            ScVal::Address(ScAddress::Account(_)) => addr_kinds[1] = true,
            other => panic!("unexpected Address sample: {other:?}"),
        }
        match &args[1] {
            ScVal::Address(ScAddress::Contract(_)) => mux_kinds[0] = true,
            ScVal::Address(ScAddress::Account(_)) => mux_kinds[1] = true,
            ScVal::Address(ScAddress::MuxedAccount(_)) => mux_kinds[2] = true,
            ScVal::Address(ScAddress::MuxedContract(_)) => mux_kinds[3] = true,
            other => panic!("unexpected MuxedAddress sample: {other:?}"),
        }
    }
    assert_eq!(addr_kinds, [true; 2]);
    assert_eq!(mux_kinds, [true; 4]);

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
            .with_adversary(true)
            .args(&with_iface, &with_iface.functions[0].params)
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
        .args(&with_iface, &with_iface.functions[0].params)
        .unwrap();
    assert!(matches!(row5[0], ScVal::Address(ScAddress::Account(_))));
}

#[test]
fn literal_formats_strkeys_and_composites() {
    let small_contract = address(&fixture_contract(3));
    assert_eq!(literal(&small_contract), "env::address(3)");

    let explicit_contract = address(&contract([7; 32]));
    let expected_c = format!("env::address(\"{}\")", contract([7; 32]));
    assert_eq!(literal(&explicit_contract), expected_c);

    let explicit_account = ScVal::Address(ScAddress::Account(AccountId(
        PublicKey::PublicKeyTypeEd25519(Uint256([9; 32])),
    )));
    let expected_g = format!(
        "env::address(\"{}\")",
        AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([9; 32])))
    );
    assert_eq!(literal(&explicit_account), expected_g);

    let mux_acct = make_muxed_address(&fixture_account(2), 42).unwrap();
    let ScVal::Address(ScAddress::MuxedAccount(ref m)) = mux_acct else {
        unreachable!()
    };
    assert_eq!(literal(&mux_acct), format!("env::muxed_address(\"{m}\")"));
    let mux_contract = make_muxed_address(&ScAddress::Contract(fixture_contract(2)), 99).unwrap();
    let ScVal::Address(ScAddress::MuxedContract(ref w)) = mux_contract else {
        unreachable!()
    };
    assert_eq!(
        literal(&mux_contract),
        format!("env::muxed_address(\"{w}\")")
    );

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
    let rendered = literal(&composite);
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
