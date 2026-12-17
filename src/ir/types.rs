use super::*;

// Keep the internal spelling for symbols, proof reports and ABI emission.
// Type equality and collection operations use the checked structure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Type {
    name: String,
    pub shape: Shape,
}

#[derive(Debug, Clone, PartialEq, Eq)]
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
        let shape = if let Some(t) = element(name) {
            Shape::Vector(Box::new(t.into()))
        } else if let Some(t) = option_inner(name) {
            Shape::Optional(Box::new(t.into()))
        } else if let Some((k, v)) = map_types(name) {
            Shape::Map(Box::new(k.into()), Box::new(v.into()))
        } else if let Some(fields) = tuple_fields(name) {
            Shape::Tuple(fields.map(Type::from).collect())
        } else if let Some(n) = byte_length(name) {
            Shape::Fixed(n)
        } else {
            Shape::Atom
        };
        Self {
            name: name.into(),
            shape,
        }
    }
}
impl Type {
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
                builtin_type(&self.name)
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
impl PartialEq<&str> for Type {
    fn eq(&self, other: &&str) -> bool {
        self.name == *other
    }
}
pub fn byte_length(t: &str) -> Option<u32> {
    let raw = t.strip_prefix("Bytes")?;
    let len = raw.parse::<u32>().ok()?;
    (raw == len.to_string()).then_some(len)
}
pub fn map_types(t: &str) -> Option<(&str, &str)> {
    t.strip_prefix("Map<")?
        .strip_suffix('>')?
        .split_once(separator())
}
pub fn element(t: &str) -> Option<&str> {
    t.strip_prefix("Vec<")?.strip_suffix('>')
}
pub fn option_inner(t: &str) -> Option<&str> {
    t.strip_prefix("Option<")?.strip_suffix('>')
}
// Ignore commas inside nested type arguments.
fn separator() -> impl FnMut(char) -> bool {
    let mut depth = 0;
    move |ch| {
        match ch {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ => {}
        }
        ch == ',' && depth == 0
    }
}
pub fn tuple_fields(t: &str) -> Option<impl Iterator<Item = &str>> {
    let fields = t.strip_prefix("Tuple<")?.strip_suffix('>')?;
    Some(fields.split(separator()).filter(|field| !field.is_empty()))
}

// Render the source spelling only at user-facing boundaries.
pub(crate) fn source_name(t: &str) -> String {
    if let Some(item) = element(t) {
        format!("[{}]", source_name(item))
    } else if let Some((k, v)) = map_types(t) {
        format!("[{}: {}]", source_name(k), source_name(v))
    } else if let Some(item) = option_inner(t) {
        format!("{}?", source_name(item))
    } else if let Some(items) = tuple_fields(t) {
        let fields = items.map(source_name).collect::<Vec<_>>();
        match fields.as_slice() {
            [one] => format!("({one},)"),
            _ => format!("({})", fields.join(", ")),
        }
    } else if t == "Val" {
        "Any".into()
    } else {
        t.into()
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
    integer(t)
        || matches!(
            t,
            "bool" | "Address" | "Symbol" | "String" | "MuxedAddress" | "Unit" | "Bytes" | "Val"
        )
        || byte_length(t).is_some()
}
pub(super) fn valid_type(c: &Contract, t: &str) -> bool {
    Type::from(t).valid(c)
}
