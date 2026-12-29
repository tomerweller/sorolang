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
    /// A Boolean value.
    Bool,
    /// An unsigned 32-bit integer.
    U32,
    /// A signed 32-bit integer.
    I32,
    /// An unsigned 64-bit integer.
    U64,
    /// A signed 64-bit integer.
    I64,
    /// An unsigned 128-bit integer.
    U128,
    /// A signed 128-bit integer.
    I128,
    /// An unsigned 256-bit integer.
    U256,
    /// A signed 256-bit integer.
    I256,
    /// An account or contract address.
    Address,
    /// An address that can carry a multiplexed account ID.
    MuxedAddress,
    /// A Soroban symbol.
    Symbol,
    /// A Soroban string.
    String,
    /// A variable-length byte string.
    Bytes,
    /// A declared record, enum or schema.
    Named(String),
    /// A byte string with a statically known length.
    Fixed(u32),
    /// A homogeneous vector `[T]`.
    Vector(Box<Type>),
    /// A value of type `T` or no value, written `T?`.
    Optional(Box<Type>),
    /// A map `[K: V]` with key and value types in that order.
    Map(Box<Type>, Box<Type>),
    /// An anonymous tuple in field order.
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
    /// The declaration name of a user-defined type.
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Named(name) => Some(name),
            _ => None,
        }
    }
    /// Width in bits for built-in integer types.
    pub fn integer_bits(&self) -> Option<usize> {
        match self {
            Self::U32 | Self::I32 => Some(32),
            Self::U64 | Self::I64 => Some(64),
            Self::U128 | Self::I128 => Some(128),
            Self::U256 | Self::I256 => Some(256),
            _ => None,
        }
    }
    /// Whether this is a built-in integer type.
    pub fn is_integer(&self) -> bool {
        self.integer_bits().is_some()
    }
    /// Whether this is a signed integer type.
    pub fn is_signed(&self) -> bool {
        matches!(self, Self::I32 | Self::I64 | Self::I128 | Self::I256)
    }
    /// Construct the map type `[key: value]`.
    pub fn map(key: Type, value: Type) -> Self {
        Self::Map(Box::new(key), Box::new(value))
    }
    /// Immediate component types in source order. Named types are leaves.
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
    /// Construct a vector type with this element type.
    pub fn vector(self) -> Self {
        Self::Vector(Box::new(self))
    }
    /// Construct the optional form of this type.
    pub fn optional(self) -> Self {
        Self::Optional(Box::new(self))
    }
    /// The element type of a vector.
    pub fn item(&self) -> Option<&Type> {
        if let Self::Vector(t) = self {
            Some(t)
        } else {
            None
        }
    }
    /// The key and value types of a map.
    pub fn entries(&self) -> Option<(&Type, &Type)> {
        if let Self::Map(k, v) = self {
            Some((k, v))
        } else {
            None
        }
    }
    #[doc(hidden)]
    pub fn valid(&self, c: &Contract) -> bool {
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

impl Contract {
    /// Records whose encoded maps must contain exactly the declared keys.
    /// Host comparisons, collection keys and storage indices observe every key.
    pub fn exact_records(&self) -> &std::collections::BTreeSet<String> {
        &self.exact_records
    }
    pub fn exact_record(&self, name: &str) -> bool {
        self.exact_records.contains(name)
    }
    pub(super) fn compute_exact_records(&self) -> std::collections::BTreeSet<String> {
        fn visit<'a>(e: &'a Expr, identities: &mut Vec<&'a Type>) {
            match e.kind {
                Kind::Compare(_) | Kind::Builtin(Op::In) => identities.push(&e.args[0].ty),
                Kind::Builtin(Op::IndexOf | Op::Put | Op::Erase | Op::LookupOr) => {
                    identities.push(&e.args[1].ty)
                }
                _ => {}
            }
            for arg in &e.args {
                visit(arg, identities);
            }
        }
        let mut identities: Vec<_> = self.storage.values().flat_map(|s| &s.indices).collect();
        for f in &self.functions {
            for e in f.expressions() {
                visit(e, &mut identities);
            }
        }
        self.named_types(identities, true)
            .into_iter()
            .map(str::to_owned)
            .collect()
    }
    // Layouts include collection elements. Private host validation checks
    // only the vector or map tag, deferring element checks to lookup.
    pub(crate) fn named_types<'a>(
        &'a self,
        mut work: Vec<&'a Type>,
        include_elements: bool,
    ) -> Set<&'a str> {
        let mut names = Set::new();
        while let Some(ty) = work.pop() {
            if !include_elements && matches!(ty, Type::Map(..) | Type::Vector(_)) {
                continue;
            }
            work.extend(ty.children());
            if let Some(name) = ty.name()
                && names.insert(name)
            {
                if let Some(fields) = self.records.get(name) {
                    work.extend(fields.iter().map(|(_, t)| t));
                } else if let Some(schema) = self.schemas.get(name) {
                    work.extend(schema.types());
                }
            }
        }
        names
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
