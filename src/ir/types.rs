use super::*;

/// A Soro type. `Display` and serialization use the canonical lock spelling.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Type {
    /// No return value. Only valid as a function or operation result.
    Void,
    /// A first-class value represented by Soroban Void.
    Unit,
    /// A dynamic value, spelled `Any` in source.
    Val,
    Bool,
    U32,
    I32,
    U64,
    I64,
    U128,
    I128,
    U256,
    I256,
    Address,
    MuxedAddress,
    Symbol,
    String,
    Bytes,
    /// A declared record, enum or schema.
    Named(String),
    /// A byte string with a statically known length.
    Fixed(u32),
    Vector(Box<Type>),
    Optional(Box<Type>),
    Map(Box<Type>, Box<Type>),
    Tuple(Vec<Type>),
}

impl Type {
    pub(crate) fn builtin(name: &str) -> Option<Self> {
        Some(match name {
            "void" => Self::Void,
            "Unit" => Self::Unit,
            "Any" => Self::Val,
            "bool" => Self::Bool,
            "u32" => Self::U32,
            "i32" => Self::I32,
            "u64" => Self::U64,
            "i64" => Self::I64,
            "u128" => Self::U128,
            "i128" => Self::I128,
            "u256" => Self::U256,
            "i256" => Self::I256,
            "Address" => Self::Address,
            "MuxedAddress" => Self::MuxedAddress,
            "Symbol" => Self::Symbol,
            "String" => Self::String,
            "Bytes" => Self::Bytes,
            _ => Self::Fixed(byte_length(name)?),
        })
    }
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Named(name) => Some(name),
            _ => None,
        }
    }
    pub fn integer_bits(&self) -> Option<usize> {
        match self {
            Self::U32 | Self::I32 => Some(32),
            Self::U64 | Self::I64 => Some(64),
            Self::U128 | Self::I128 => Some(128),
            Self::U256 | Self::I256 => Some(256),
            _ => None,
        }
    }
    pub fn is_integer(&self) -> bool {
        self.integer_bits().is_some()
    }
    pub fn is_signed(&self) -> bool {
        matches!(self, Self::I32 | Self::I64 | Self::I128 | Self::I256)
    }
    pub fn map(key: Type, value: Type) -> Self {
        Self::Map(Box::new(key), Box::new(value))
    }
    pub fn children(&self) -> impl Iterator<Item = &Type> {
        let (first, rest): (Option<&Type>, &[Type]) = match self {
            Self::Vector(item) | Self::Optional(item) => (Some(item), &[]),
            Self::Map(key, value) => (Some(key), std::slice::from_ref(value)),
            Self::Tuple(fields) => (None, fields),
            _ => (None, &[]),
        };
        first.into_iter().chain(rest)
    }
    pub fn depth(&self) -> u8 {
        self.children().map(Type::depth).max().unwrap_or(0) + 1
    }
    // Keep the expanded-type limit independent of allocations. Include the
    // delimiters and separators in the canonical form of each container.
    pub(crate) fn expanded_len(&self) -> usize {
        let own = match self {
            Self::Named(name) => name.len(),
            Self::Fixed(n) => 6 + n.checked_ilog10().unwrap_or(0) as usize,
            Self::Vector(_) => "Vec<>".len(),
            Self::Optional(_) => "Option<>".len(),
            Self::Map(..) => "Map<,>".len(),
            Self::Tuple(fields) => "Tuple<>".len() + fields.len().saturating_sub(1),
            Self::Val | Self::U32 | Self::I32 | Self::U64 | Self::I64 => 3,
            Self::Void
            | Self::Unit
            | Self::Bool
            | Self::U128
            | Self::I128
            | Self::U256
            | Self::I256 => 4,
            Self::Bytes => 5,
            Self::Symbol | Self::String => 6,
            Self::Address => 7,
            Self::MuxedAddress => 12,
        };
        own + self.children().map(Type::expanded_len).sum::<usize>()
    }
    pub(crate) fn tuple_fields<'a>(&'a self, c: &'a Contract) -> Option<&'a [Type]> {
        match self {
            Self::Tuple(fields) => Some(fields),
            Self::Named(name) if let Some(Schema::Tuple(fields)) = c.schemas.get(name) => {
                Some(fields)
            }
            _ => None,
        }
    }
    pub fn vector(self) -> Self {
        Self::Vector(Box::new(self))
    }
    pub fn optional(self) -> Self {
        Self::Optional(Box::new(self))
    }
    pub fn item(&self) -> Option<&Type> {
        if let Self::Vector(t) = self {
            Some(t)
        } else {
            None
        }
    }
    pub fn entries(&self) -> Option<(&Type, &Type)> {
        if let Self::Map(k, v) = self {
            Some((k, v))
        } else {
            None
        }
    }
    pub(crate) fn valid(&self, c: &Contract) -> bool {
        match self {
            Self::Named(name) => {
                c.records.contains_key(name)
                    || c.enums.contains_key(name)
                    || c.schemas.contains_key(name)
            }
            Self::Void => false,
            Self::Optional(t) => t.option_element(c),
            Self::Map(k, v) => **k != Self::Unit && **v != Self::Unit && k.valid(c) && v.valid(c),
            _ => self.children().all(|t| t.valid(c)),
        }
    }
    pub(super) fn option_element(&self, c: &Contract) -> bool {
        !matches!(self, Self::Unit | Self::Val | Self::Optional(_)) && self.valid(c)
    }
}
// Canonical spelling for reports, proof fingerprints and lock serialization.
impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = match self {
            Self::Void => "void",
            Self::Unit => "Unit",
            Self::Val => "Val",
            Self::Bool => "bool",
            Self::U32 => "u32",
            Self::I32 => "i32",
            Self::U64 => "u64",
            Self::I64 => "i64",
            Self::U128 => "u128",
            Self::I128 => "i128",
            Self::U256 => "u256",
            Self::I256 => "i256",
            Self::Address => "Address",
            Self::MuxedAddress => "MuxedAddress",
            Self::Symbol => "Symbol",
            Self::String => "String",
            Self::Bytes => "Bytes",
            Self::Named(name) => name,
            Self::Fixed(n) => return write!(f, "Bytes{n}"),
            Self::Vector(t) => return write!(f, "Vec<{t}>"),
            Self::Optional(t) => return write!(f, "Option<{t}>"),
            Self::Map(k, v) => return write!(f, "Map<{k},{v}>"),
            Self::Tuple(fields) => {
                f.write_str("Tuple<")?;
                for (i, field) in fields.iter().enumerate() {
                    if i != 0 {
                        f.write_str(",")?;
                    }
                    write!(f, "{field}")?;
                }
                ">"
            }
        };
        f.write_str(text)
    }
}
impl serde::Serialize for Type {
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}
fn byte_length(t: &str) -> Option<u32> {
    let raw = t.strip_prefix("Bytes")?;
    if raw.starts_with('+') || raw.starts_with('0') && raw.len() != 1 {
        return None;
    }
    raw.parse().ok()
}
// Render the source spelling only at user-facing boundaries.
pub(crate) fn source_name(t: &Type) -> String {
    match t {
        Type::Vector(item) => format!("[{}]", source_name(item)),
        Type::Map(k, v) => format!("[{}: {}]", source_name(k), source_name(v)),
        Type::Optional(item) => format!("{}?", source_name(item)),
        Type::Tuple(items) => {
            let fields = items.iter().map(source_name).collect::<Vec<_>>();
            match fields.as_slice() {
                [one] => format!("({one},)"),
                _ => format!("({})", fields.join(", ")),
            }
        }
        Type::Val => "Any".into(),
        _ => t.to_string(),
    }
}
pub(crate) fn reserved(n: &str) -> bool {
    matches!(
        n,
        "fail"
            | "env"
            | "const"
            | "instance"
            | "auth"
            | "let"
            | "call"
            | "try"
            | "if"
            | "else"
            | "return"
            | "write"
            | "host"
            | "check"
            | "match"
            | "require"
            | "emit"
            | "delete"
            | "extend"
            | "true"
            | "false"
            | "self"
            | "unit"
            | "none"
            | "ledger_timestamp"
            | "network_id"
            | "ledger_sequence"
            | "max_live_until_ledger"
    )
}
#[test]
fn nested_types_have_distinct_source_and_lock_spellings() {
    let row = Type::Tuple(vec![
        Type::Named("Asset".into()),
        Type::Fixed(32),
        Type::Val,
    ]);
    let ty = Type::map(Type::Address, row.vector().optional());
    assert_eq!(source_name(&ty), "[Address: [(Asset, Bytes32, Any)]?]");
    assert_eq!(
        serde_json::to_string(&ty).unwrap(),
        r#""Map<Address,Option<Vec<Tuple<Asset,Bytes32,Val>>>>""#
    );
    assert_eq!(ty.depth(), 5);
    assert_eq!(ty.expanded_len(), ty.to_string().len());
    assert_eq!(Type::builtin("Bytes32"), Some(Type::Fixed(32)));
    assert_eq!(Type::builtin("Bytes032"), None);
}

#[test]
fn primitive_sizes_and_integer_properties_match_the_source_types() {
    for name in [
        "void",
        "Unit",
        "Any",
        "bool",
        "Address",
        "MuxedAddress",
        "Symbol",
        "String",
        "Bytes",
        "Bytes0",
        "Bytes4294967295",
        "u32",
        "i32",
        "u64",
        "i64",
        "u128",
        "i128",
        "u256",
        "i256",
    ] {
        let ty = Type::builtin(name).unwrap();
        assert_eq!(source_name(&ty), name);
        assert_eq!(ty.expanded_len(), ty.to_string().len());
        assert_eq!(ty.is_signed(), name.starts_with('i'));
        assert_eq!(ty.is_integer(), name.starts_with(['i', 'u']));
        if let Some(bits) = ty.integer_bits() {
            assert_eq!(bits.to_string(), &name[1..]);
        }
    }
}
