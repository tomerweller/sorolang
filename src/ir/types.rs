use super::*;

// Keep the canonical spelling for symbols, proof reports and lock serialization.
// Only the constructors below build it; consumers traverse the shape.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
#[serde(transparent)]
pub struct Type {
    name: String,
    #[serde(skip)]
    pub shape: Shape,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Shape {
    Atom,
    Fixed(u32),
    Vector(Box<Type>),
    Optional(Box<Type>),
    Map(Box<Type>, Box<Type>),
    Tuple(Vec<Type>),
}

impl From<&str> for Type {
    fn from(name: &str) -> Self {
        Self::named(name.into())
    }
}
impl Type {
    pub fn named(name: String) -> Self {
        // Source identifiers and compiler-generated names such as $event_Foo
        // cannot encode a collection. Enforce this in release builds too.
        assert!(
            !name.is_empty()
                && name
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$')),
            "expected a type identifier, got {name:?}"
        );
        Self {
            shape: byte_length(&name).map_or(Shape::Atom, Shape::Fixed),
            name,
        }
    }
    pub fn fixed(n: u32) -> Self {
        Self {
            name: format!("Bytes{n}"),
            shape: Shape::Fixed(n),
        }
    }
    pub fn map(key: Type, value: Type) -> Self {
        Self {
            name: format!("Map<{key},{value}>"),
            shape: Shape::Map(Box::new(key), Box::new(value)),
        }
    }
    pub fn children(&self) -> impl Iterator<Item = &Type> {
        let (first, rest): (Option<&Type>, &[Type]) = match &self.shape {
            Shape::Atom | Shape::Fixed(_) => (None, &[]),
            Shape::Vector(item) | Shape::Optional(item) => (Some(item), &[]),
            Shape::Map(key, value) => (Some(key), std::slice::from_ref(value)),
            Shape::Tuple(fields) => (None, fields),
        };
        first.into_iter().chain(rest)
    }
    pub fn depth(&self) -> u8 {
        self.children().map(Type::depth).max().unwrap_or(0) + 1
    }
    pub fn tuple_fields<'a>(&'a self, c: &'a Contract) -> Option<&'a [Type]> {
        match &self.shape {
            Shape::Tuple(fields) => Some(fields),
            Shape::Atom if let Some(Schema::Tuple(fields)) = c.schemas.get(self.as_str()) => {
                Some(fields)
            }
            _ => None,
        }
    }
    pub fn as_str(&self) -> &str {
        &self.name
    }
    pub fn tuple(fields: Vec<Type>) -> Self {
        let parts = fields.iter().map(Type::as_str).collect::<Vec<_>>();
        Self {
            name: format!("Tuple<{}>", parts.join(",")),
            shape: Shape::Tuple(fields),
        }
    }
    pub fn vector(self) -> Self {
        Self {
            name: format!("Vec<{}>", self.name),
            shape: Shape::Vector(Box::new(self)),
        }
    }
    pub fn optional(self) -> Self {
        Self {
            name: format!("Option<{}>", self.name),
            shape: Shape::Optional(Box::new(self)),
        }
    }
    pub fn item(&self) -> Option<&Type> {
        if let Shape::Vector(t) = &self.shape {
            Some(t)
        } else {
            None
        }
    }
    pub fn entries(&self) -> Option<(&Type, &Type)> {
        if let Shape::Map(k, v) = &self.shape {
            Some((k, v))
        } else {
            None
        }
    }
    pub fn valid(&self, c: &Contract) -> bool {
        match &self.shape {
            Shape::Atom => {
                builtin_atom(&self.name)
                    || c.records.contains_key(&self.name)
                    || c.enums.contains_key(&self.name)
                    || c.schemas.contains_key(&self.name)
            }
            Shape::Fixed(_) => true,
            Shape::Vector(t) => t.valid(c),
            Shape::Optional(t) => t.option_element(c),
            Shape::Map(k, v) => k.name != "Unit" && v.name != "Unit" && k.valid(c) && v.valid(c),
            Shape::Tuple(ts) => ts.iter().all(|t| t.valid(c)),
        }
    }
    pub fn option_element(&self, c: &Contract) -> bool {
        !matches!(self.as_str(), "Unit" | "Val")
            && !matches!(self.shape, Shape::Optional(_))
            && self.valid(c)
    }
}
impl std::ops::Deref for Type {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}
impl PartialEq<str> for Type {
    fn eq(&self, other: &str) -> bool {
        self.name == other
    }
}
impl PartialEq<&str> for Type {
    fn eq(&self, other: &&str) -> bool {
        self.name == *other
    }
}
fn byte_length(t: &str) -> Option<u32> {
    let raw = t.strip_prefix("Bytes")?;
    let len = raw.parse::<u32>().ok()?;
    (raw == len.to_string()).then_some(len)
}
// Render the source spelling only at user-facing boundaries.
pub(crate) fn source_name(t: &Type) -> String {
    match &t.shape {
        Shape::Vector(item) => format!("[{}]", source_name(item)),
        Shape::Map(k, v) => format!("[{}: {}]", source_name(k), source_name(v)),
        Shape::Optional(item) => format!("{}?", source_name(item)),
        Shape::Tuple(items) => {
            let fields = items.iter().map(source_name).collect::<Vec<_>>();
            match fields.as_slice() {
                [one] => format!("({one},)"),
                _ => format!("({})", fields.join(", ")),
            }
        }
        Shape::Atom if t == "Val" => "Any".into(),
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
pub fn integer(t: &str) -> bool {
    matches!(
        t,
        "u32" | "i32" | "u64" | "i64" | "u128" | "i128" | "u256" | "i256"
    )
}

pub fn builtin_type(t: &str) -> bool {
    builtin_atom(t) || byte_length(t).is_some()
}
fn builtin_atom(t: &str) -> bool {
    integer(t)
        || matches!(
            t,
            "bool" | "Address" | "Symbol" | "String" | "MuxedAddress" | "Unit" | "Bytes" | "Val"
        )
}

#[test]
#[should_panic(expected = "expected a type identifier")]
fn a_collection_spelling_cannot_be_an_atom() {
    let _ = Type::from("Vec<u32>");
}
