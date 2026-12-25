use super::*;

/// A Soro type. `Display` uses source syntax; Serde preserves the type structure.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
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
    pub(crate) fn depth(&self) -> usize {
        self.children().map(Type::depth).max().unwrap_or(0) + 1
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

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = match self {
            Self::Void => "void",
            Self::Unit => "Unit",
            Self::Val => "Any",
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
            Self::Vector(t) => return write!(f, "[{t}]"),
            Self::Optional(t) => return write!(f, "{t}?"),
            Self::Map(k, v) => return write!(f, "[{k}: {v}]"),
            Self::Tuple(fields) => {
                f.write_str("(")?;
                for (i, field) in fields.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{field}")?;
                }
                if fields.len() == 1 { ",)" } else { ")" }
            }
        };
        f.write_str(text)
    }
}

fn byte_length(t: &str) -> Option<u32> {
    let raw = t.strip_prefix("Bytes")?;
    if raw.starts_with('+') || raw.starts_with('0') && raw.len() != 1 {
        return None;
    }
    raw.parse().ok()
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
fn source_display_and_structural_serialization() {
    let row = Type::Tuple(vec![
        Type::Named("Asset".into()),
        Type::Fixed(32),
        Type::Val,
    ]);
    let ty = Type::map(Type::Address, row.vector().optional());
    assert_eq!(ty.to_string(), "[Address: [(Asset, Bytes32, Any)]?]");
    assert_eq!(Type::Tuple(vec![Type::Val]).to_string(), "(Any,)");
    assert_eq!(
        serde_json::to_value(&ty).unwrap(),
        serde_json::json!({"Map": ["Address", {"Optional": {"Vector": {
            "Tuple": [{"Named": "Asset"}, {"Fixed": 32}, "Val"]
        }}}]})
    );
    assert_eq!(ty.depth(), 5);
    let named = Type::Named("Bytes32".into());
    assert_eq!(named.to_string(), Type::Fixed(32).to_string());
    assert_ne!(serde_json::json!(named), serde_json::json!(Type::Fixed(32)));
    assert_eq!(Type::builtin("Bytes32"), Some(Type::Fixed(32)));
    assert_eq!(Type::builtin("Bytes032"), None);
}

#[test]
fn primitive_spellings_and_integer_properties_match_the_source_types() {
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
        assert_eq!(ty.to_string(), name);
        assert_eq!(ty.is_signed(), name.starts_with('i'));
        assert_eq!(ty.is_integer(), name.starts_with(['i', 'u']));
        if let Some(bits) = ty.integer_bits() {
            assert_eq!(bits.to_string(), &name[1..]);
        }
    }
}
