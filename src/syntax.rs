use crate::Result;
use soroban_env_common::xdr::{SC_SPEC_DOC_LIMIT, StringM};
use std::collections::BTreeMap;

pub type Doc = StringM<SC_SPEC_DOC_LIMIT>;

#[derive(Clone, Copy, PartialEq)]
pub enum EventFormat {
    Map,
    Vec,
    Single,
}

pub struct Event {
    pub at: usize,
    pub prefix: Vec<String>,
    pub fields: Vec<(String, String)>,
    pub topics: usize,
    pub format: EventFormat,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub op: String,
    pub args: Vec<Expr>,
    pub at: usize,
    pub info: Option<crate::ir::Info>,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub op: String,
    pub name: String,
    pub args: Vec<Expr>,
    pub at: usize,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub public: bool,
    pub view: bool,
    pub params: Vec<(String, String)>,
    pub output: String,
    pub body: Vec<Stmt>,
    pub at: usize,
}

#[derive(Default)]
pub struct Contract {
    pub name: String,
    pub docs: BTreeMap<String, Doc>,
    pub events: BTreeMap<String, Event>,
    pub has_auth_context: bool,
    pub tests: Vec<(String, Vec<Expr>)>,
    pub modules: std::collections::BTreeMap<String, (String, usize, bool)>,
    pub exports: Vec<(String, String, usize)>,
    pub policies:
        std::collections::BTreeMap<String, std::collections::BTreeMap<String, Option<Stmt>>>,
    pub functions: Vec<Func>,
    pub interfaces: std::collections::BTreeMap<String, Func>,
    pub storage: std::collections::BTreeMap<String, Storage>,
    pub records: std::collections::BTreeMap<String, Vec<(String, String)>>,
    pub enums: std::collections::BTreeMap<String, Vec<String>>,
    pub schemas: std::collections::BTreeMap<String, Schema>,
    pub errors: std::collections::BTreeMap<String, u32>,
}

impl Contract {
    pub fn doc(&self, key: &str) -> Doc {
        self.docs.get(key).cloned().unwrap_or_default()
    }
    // Matching inspects the leading symbol without binding the payload.
    pub fn variants(&self, name: &str) -> Option<Vec<String>> {
        match self.schemas.get(name) {
            Some(Schema::Union(cases)) => Some(cases.iter().map(|(n, _)| n.clone()).collect()),
            _ => self.enums.get(name).cloned(),
        }
    }
}

pub enum Schema {
    Tuple(Vec<String>),
    Union(Vec<(String, Vec<String>)>),
    Numeric(Vec<(String, u32)>),
}

impl Schema {
    pub fn types(&self) -> Vec<&str> {
        match self {
            Self::Tuple(fields) => fields.iter().map(String::as_str).collect(),
            Self::Union(cases) => cases
                .iter()
                .flat_map(|(_, fields)| fields.iter().map(String::as_str))
                .collect(),
            Self::Numeric(_) => vec![],
        }
    }
}

pub struct Storage {
    pub key: String,
    pub class: i64,
    pub indices: Vec<String>,
    pub ty: String,
    pub at: usize,
}

struct Parser<'a> {
    tokens: Vec<(&'a str, usize)>,
    docs: BTreeMap<usize, String>,
    pos: usize,
    depth: usize,
}

pub fn lex(src: &str) -> Result<Vec<(&str, usize)>> {
    scan(src, &mut BTreeMap::new())
}

fn scan<'a>(src: &'a str, docs: &mut BTreeMap<usize, String>) -> Result<Vec<(&'a str, usize)>> {
    let mut tokens = vec![];
    let mut pending = Vec::new();
    let mut i = 0;
    let bytes = src.as_bytes();
    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        i += 1;
        if b.is_ascii_whitespace() {
            continue;
        }
        if src[start..].starts_with("//") {
            i = src[start..].find('\n').map_or(src.len(), |n| start + n);
            if let Some(text) = src[start..i]
                .strip_prefix("///")
                .filter(|v| !v.starts_with('/'))
            {
                pending.push(text.trim());
            } else {
                pending.clear();
            }
            continue;
        }
        if bytes[start..].starts_with(b"/*") {
            // Count nested comments without recursing. Scan bytes, since a
            // comment can contain UTF-8 even where identifiers are ASCII.
            i += 1;
            let mut depth = 1usize;
            while depth != 0 {
                match bytes.get(i..i + 2) {
                    Some(b"/*") => depth += 1,
                    Some(b"*/") => depth -= 1,
                    Some(_) => {
                        i += 1;
                        continue;
                    }
                    None => return Err((start, "unterminated block comment".into())),
                }
                i += 2;
            }
            let text = &src[start + 2..i - 2];
            if let Some(doc) = text.strip_prefix('*').filter(|v| !v.starts_with('*')) {
                pending.extend(doc.trim().lines().map(|line| {
                    let line = line.trim();
                    line.strip_prefix('*').unwrap_or(line).trim()
                }));
            } else {
                pending.clear();
            }
            continue;
        }
        if !pending.is_empty() {
            docs.insert(start, pending.join("\n"));
            pending.clear();
        }
        if b.is_ascii_alphanumeric() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1
            }
        } else if matches!(b, b'\'' | b'"') {
            while i < bytes.len() && bytes[i] != b && bytes[i] != b'\n' {
                i += 1
            }
            if bytes.get(i) != Some(&b) {
                return Err((start, "unterminated literal".into()));
            }
            i += 1;
        } else if ["->", "==", "!=", ">=", "<=", "??", "=>", "&&", "||"]
            .iter()
            .any(|s| src[start..].starts_with(s))
        {
            i += 1;
        } else if !b"{}()[]:;,.=+-*/<>!".contains(&b) {
            return Err((start, "unexpected character".into()));
        }
        tokens.push((&src[start..i], start));
    }
    tokens.push(("", src.len()));
    Ok(tokens)
}
pub fn parse(src: &str) -> Result<Contract> {
    let mut docs = BTreeMap::new();
    let tokens = scan(src, &mut docs)?;
    Parser {
        tokens,
        docs,
        pos: 0,
        depth: 0,
    }
    .contract()
}

impl<'a> Parser<'a> {
    fn document(&mut self, c: &mut Contract, at: usize, key: String) -> Result<()> {
        if let Some(text) = self.docs.remove(&at) {
            let doc = text.as_str().try_into().map_err(|_| {
                (
                    at,
                    format!("documentation exceeds {SC_SPEC_DOC_LIMIT} bytes"),
                )
            })?;
            c.docs.insert(key, doc);
        }
        Ok(())
    }
    fn token(&self) -> &'a str {
        self.tokens[self.pos].0
    }
    fn at(&self) -> usize {
        self.tokens[self.pos].1
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.token() != s {
            return false;
        }
        self.pos += 1;
        true
    }
    fn need(&mut self, s: &str) -> Result<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err((
                self.at(),
                format!("expected `{s}`, found `{}`", self.token()),
            ))
        }
    }
    fn ident(&mut self) -> Result<String> {
        let s = self.token();
        if !s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') || s.len() > 32 {
            return Err((
                self.at(),
                "expected identifier (up to 32 characters)".into(),
            ));
        }
        self.pos += 1;
        Ok(s.into())
    }
    fn type_name(&mut self) -> Result<String> {
        let n = self.ident()?;
        if n == "Map" {
            self.need("<")?;
            let key = self.ident()?;
            self.need(",")?;
            let value = if self.token() == "Vec" {
                self.type_name()?
            } else {
                self.ident()?
            };
            self.need(">")?;
            return Ok(format!("Map<{key},{value}>"));
        }
        if n == "Tuple" {
            self.need("<")?;
            let mut parts = Vec::new();
            loop {
                parts.push(if self.token() == "Vec" {
                    self.type_name()?
                } else {
                    self.ident()?
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.need(">")?;
            if parts.len() > 12 {
                return Err((self.at(), "at most 12 tuple fields".into()));
            }
            return Ok(format!("Tuple<{}>", parts.join(",")));
        }
        if n == "Vec" || n == "Option" {
            self.need("<")?;
            let inner = if self.token() == "Vec" {
                self.need("Vec")?;
                self.need("<")?;
                let item = self.ident()?;
                self.need(">")?;
                format!("Vec<{item}>")
            } else {
                self.ident()?
            };
            self.need(">")?;
            return Ok(format!("{n}<{inner}>"));
        }
        Ok(n)
    }
    fn payload(&mut self, c: &mut Contract, owner: Option<&str>) -> Result<Vec<String>> {
        self.need("(")?;
        let mut types = vec![];
        loop {
            if let Some(name) = owner {
                self.document(c, self.at(), format!("type {name}.{}", types.len()))?;
            }
            types.push(self.type_name()?);
            if !self.eat(",") {
                break;
            }
        }
        self.need(")")?;
        Ok(types)
    }
    fn params(&mut self, c: &mut Contract, owner: &str) -> Result<Vec<(String, String)>> {
        let mut items = vec![];
        self.need("(")?;
        if !self.eat(")") {
            loop {
                let at = self.at();
                let name = self.ident()?;
                self.document(c, at, format!("fn {owner}.{name}"))?;
                if items.iter().any(|(n, _)| *n == name) {
                    return Err((at, "duplicate parameter".into()));
                }
                self.need(":")?;
                items.push((name, self.type_name()?));
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(items)
    }
    fn event(&mut self, c: &mut Contract, at: usize) -> Result<()> {
        let name = self.ident()?;
        self.document(c, at, format!("event {name}"))?;
        self.need("(")?;
        let mut prefix = vec![];
        if !self.eat(")") {
            loop {
                let Some(symbol) = self
                    .token()
                    .strip_prefix('\'')
                    .and_then(|s| s.strip_suffix('\''))
                else {
                    return Err((self.at(), "expected event prefix symbol".into()));
                };
                if prefix.len() == 2
                    || symbol.len() > 32
                    || !symbol
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err((
                        self.at(),
                        "expected at most two valid event prefix symbols".into(),
                    ));
                }
                prefix.push(symbol.to_owned());
                self.pos += 1;
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        let format = if self.eat("single") {
            EventFormat::Single
        } else if self.eat("vec") {
            EventFormat::Vec
        } else {
            EventFormat::Map
        };
        self.need("{")?;
        let mut fields = vec![];
        let mut topics = 0;
        while !self.eat("}") {
            let pos = self.at();
            if self.eat("topic") {
                if topics != fields.len() {
                    return Err((pos, "event topics must precede data fields".into()));
                }
                topics += 1;
            }
            let field = self.ident()?;
            if field.len() > 30 || fields.iter().any(|(n, _)| n == &field) {
                return Err((pos, "invalid or duplicate event field".into()));
            }
            self.document(c, pos, format!("event {name}.{field}"))?;
            self.need(":")?;
            fields.push((field, self.type_name()?));
            if !self.eat(",") {
                self.need("}")?;
                break;
            }
        }
        if format == EventFormat::Single && fields.len() > topics + 1 {
            return Err((at, "single event accepts at most one data field".into()));
        }
        if c.events
            .insert(
                name,
                Event {
                    at,
                    prefix,
                    fields,
                    topics,
                    format,
                },
            )
            .is_some()
        {
            return Err((at, "duplicate event".into()));
        }
        Ok(())
    }
    fn contract(mut self) -> Result<Contract> {
        let mut c = Contract::default();
        self.need("contract")?;
        c.name = self.ident()?;
        self.need("{")?;
        while !self.eat("}") {
            let at = self.at();
            if self.eat("event") {
                self.event(&mut c, at)?;
                continue;
            }
            if self.eat("module") {
                let alias = self.ident()?;
                self.need("=")?;
                let lib = self.ident()?;
                self.need("(")?;
                let existing = self.eat("existing");
                self.need(")")?;
                if c.modules.insert(alias, (lib, at, existing)).is_some() {
                    return Err((at, "duplicate module".into()));
                }
                continue;
            }
            if self.eat("export") {
                let item = self.ident()?;
                self.need("from")?;
                c.exports.push((self.ident()?, item, at));
                continue;
            }
            if self.eat("policy") {
                let module = self.ident()?;
                self.need("{")?;
                let mut rules = std::collections::BTreeMap::new();
                while !self.eat("}") {
                    let guard = if self.eat("always") {
                        None
                    } else {
                        self.need("when")?;
                        let condition = self.expr(0)?;
                        self.need("else")?;
                        Some(Stmt {
                            op: "check".into(),
                            name: self.ident()?,
                            args: vec![condition],
                            at,
                        })
                    };
                    self.need(":")?;
                    loop {
                        let method = self.ident()?;
                        if rules.insert(method, guard.clone()).is_some() {
                            return Err((at, "overlapping policy".into()));
                        }
                        if !self.eat(",") {
                            break;
                        }
                    }
                }
                if c.policies.insert(module, rules).is_some() {
                    return Err((at, "duplicate policy".into()));
                }
                continue;
            }
            if self.eat("interface") {
                let interface = self.ident()?;
                self.need("{")?;
                while !self.eat("}") {
                    self.need("fn")?;
                    let name = self.ident()?;
                    let params = self.params(&mut c, &format!("{interface}.{name}"))?;
                    let output = if self.eat("->") {
                        self.type_name()?
                    } else {
                        "void".into()
                    };
                    let method = format!("{interface}.{name}");
                    let f = Func {
                        name,
                        params,
                        output,
                        view: false,
                        public: false,
                        body: vec![],
                        at,
                    };
                    if c.interfaces.insert(method, f).is_some() {
                        return Err((at, "duplicate method".into()));
                    }
                    self.eat(";");
                }
                continue;
            }
            if self.eat("error") {
                let name = self.ident()?;
                self.document(&mut c, at, format!("error {name}"))?;
                self.need("=")?;
                let code = self
                    .token()
                    .parse::<u32>()
                    .map_err(|_| (self.at(), "expected error number".into()))?;
                self.pos += 1;
                if c.errors.values().any(|&v| v == code) || c.errors.insert(name, code).is_some() {
                    return Err((at, "duplicate error".into()));
                }
                self.eat(";");
                continue;
            }
            if matches!(self.token(), "struct" | "enum" | "union") {
                let record = self.eat("struct");
                let union = !record && self.eat("union");
                if !record && !union {
                    self.need("enum")?
                }
                let n = self.ident()?;
                self.document(&mut c, at, format!("type {n}"))?;
                if c.records.contains_key(&n)
                    || c.enums.contains_key(&n)
                    || c.schemas.contains_key(&n)
                    || crate::ir::byte_length(&n).is_some()
                    || matches!(
                        n.as_str(),
                        "bool"
                            | "i32"
                            | "i64"
                            | "u64"
                            | "u128"
                            | "i256"
                            | "u256"
                            | "Bytes"
                            | "Val"
                            | "Unit"
                            | "BoolMap"
                            | "Pair"
                            | "AddressAmount"
                            | "MuxedAddress"
                            | "OptionalId"
                            | "AmountMap"
                            | "IndexMap"
                            | "WeightMap"
                            | "AddressListMap"
                            | "StringMap"
                            | "Map"
                            | "Outcome"
                            | "u32"
                            | "i128"
                            | "Address"
                            | "Symbol"
                            | "String"
                            | "Error"
                            | "void"
                    )
                {
                    return Err((at, "duplicate or reserved type".into()));
                }
                if record && self.token() == "(" {
                    let types = self.payload(&mut c, Some(&n))?;
                    c.schemas.insert(n, Schema::Tuple(types));
                    continue;
                }
                if union || (!record && self.eat(":")) {
                    if !union {
                        self.need("u32")?;
                    }
                    self.need("{")?;
                    let mut cases = vec![];
                    let mut numbers = vec![];
                    let mut seen = std::collections::BTreeSet::new();
                    loop {
                        let pos = self.at();
                        let tag = self.ident()?;
                        self.document(&mut c, pos, format!("type {n}.{tag}"))?;
                        if !seen.insert(tag.clone()) {
                            return Err((at, "duplicate variant".into()));
                        }
                        if union {
                            let fields = if self.token() == "(" {
                                self.payload(&mut c, None)?
                            } else {
                                vec![]
                            };
                            cases.push((tag, fields));
                        } else {
                            self.need("=")?;
                            let value = self
                                .token()
                                .parse::<u32>()
                                .map_err(|_| (at, "expected u32 discriminant".to_string()))?;
                            self.pos += 1;
                            if numbers.iter().any(|(_, v)| *v == value) {
                                return Err((at, "duplicate discriminant".into()));
                            }
                            numbers.push((tag, value));
                        }
                        if self.eat("}") {
                            break;
                        }
                        self.need(",")?;
                    }
                    c.schemas.insert(
                        n,
                        if union {
                            Schema::Union(cases)
                        } else {
                            Schema::Numeric(numbers)
                        },
                    );
                    continue;
                }
                self.need("{")?;
                let mut fields = vec![];
                loop {
                    let pos = self.at();
                    let field = self.ident()?;
                    self.document(&mut c, pos, format!("type {n}.{field}"))?;
                    if field.len() > 30 || fields.iter().any(|(f, _)| f == &field) {
                        return Err((at, "invalid or duplicate field".into()));
                    }
                    let t = if record {
                        self.need(":")?;
                        self.type_name()?
                    } else {
                        String::new()
                    };
                    fields.push((field, t));
                    if self.eat("}") {
                        break;
                    }
                    self.need(",")?;
                }
                if record {
                    c.records.insert(n, fields);
                } else {
                    c.enums
                        .insert(n, fields.into_iter().map(|(f, _)| f).collect());
                }
                continue;
            }
            if let Some(class) = ["temporary", "persistent", "instance"]
                .iter()
                .position(|&s| self.eat(s))
            {
                let name = self.ident()?;
                let mut indices = vec![];
                if self.eat("[") {
                    loop {
                        indices.push(self.ident()?);
                        if self.eat("]") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.need(":")?;
                let ty = self.type_name()?;
                let key = if self.eat("key") {
                    let tagged = self.eat("[");
                    let k = self.token();
                    if !k.starts_with('\'') {
                        return Err((self.at(), "expected symbol key".into()));
                    }
                    self.pos += 1;
                    let key = &k[1..k.len() - 1];
                    if tagged {
                        self.need("]")?;
                        if !indices.is_empty() {
                            return Err((at, "indexed keys already use vectors".into()));
                        }
                        format!("#{key}")
                    } else {
                        key.into()
                    }
                } else {
                    name.clone()
                };
                if c.storage.contains_key(&name)
                    || c.storage
                        .values()
                        .any(|v| v.key == key && v.class == class as i64)
                {
                    return Err((at, "duplicate storage name or key".into()));
                }
                c.storage.insert(
                    name,
                    Storage {
                        class: class as i64,
                        key,
                        indices,
                        ty,
                        at,
                    },
                );
                self.eat(";");
                continue;
            }
            let init = self.eat("init");
            let public = init || self.eat("pub");
            let view = self.eat("view");
            let name = if init {
                "__constructor".into()
            } else {
                self.need("fn")?;
                self.ident()?
            };
            if (!init && name.starts_with("__") && name != "__check_auth")
                || c.functions.iter().any(|f| f.name == name)
            {
                return Err((at, "duplicate or reserved function name".into()));
            }
            let generic = if self.eat("<") {
                if public {
                    return Err((at, "generic functions must be private".into()));
                }
                let t = self.ident()?;
                self.need(":")?;
                self.need("Ordered")?;
                self.need(">")?;
                Some(t)
            } else {
                None
            };
            self.document(&mut c, at, format!("fn {name}"))?;
            let params = self.params(&mut c, &name)?;
            let output = if self.eat("->") {
                if init {
                    return Err((at, "constructor must not return a value".into()));
                }
                self.type_name()?
            } else {
                "void".into()
            };
            self.need("{")?;
            let mut body = vec![];
            while !self.eat("}") {
                body.push(self.statement()?);
                self.eat(";");
            }
            let f = Func {
                name,
                public,
                view,
                params,
                output,
                body,
                at,
            };
            if let Some(param) = generic {
                for t in ["u32", "i128"] {
                    let mut specialized = f.clone();
                    specialized.name = format!("{}${t}", f.name);
                    for (_, ty) in &mut specialized.params {
                        if *ty == param {
                            *ty = t.into()
                        }
                    }
                    if specialized.output == param {
                        specialized.output = t.into()
                    }
                    if c.functions.iter().any(|old| old.name == specialized.name) {
                        return Err((at, "duplicate specialization".into()));
                    }
                    c.functions.push(specialized);
                }
            } else {
                c.functions.push(f)
            }
        }
        while self.eat("test") {
            let name = self.token();
            if !name.starts_with('"') {
                return Err((self.at(), "expected test title".into()));
            }
            self.pos += 1;
            self.need("{")?;
            let mut asserted = false;
            let checks = self.test_steps(&mut asserted, 0)?;
            if !asserted {
                return Err((self.at(), "test needs an assertion".into()));
            }
            c.tests.push((name.to_string(), checks));
        }
        if !self.token().is_empty() {
            return Err((self.at(), "unexpected tokens after contract".into()));
        }
        Ok(c)
    }
    fn test_steps(&mut self, asserted: &mut bool, depth: u8) -> Result<Vec<Expr>> {
        let mut checks = vec![];
        while !self.eat("}") {
            let at = self.at();
            if self.eat("for") {
                if depth > 0 {
                    return Err((at, "nested test loops are not supported".into()));
                }
                let index = self.ident()?;
                self.need("in")?;
                let count = self.expr(0)?;
                self.need("{")?;
                let mut args = vec![count];
                args.extend(self.test_steps(asserted, depth + 1)?);
                checks.push(Expr {
                    op: format!("for:{index}"),
                    args,
                    at,
                    info: None,
                });
                continue;
            }
            let op = if self.eat("let") {
                let name = self.ident()?;
                self.need("=")?;
                format!("let:{name}")
            } else if self.eat("assert") {
                *asserted = true;
                "assert".into()
            } else {
                "do".into()
            };
            let expr = Expr {
                op,
                at,
                args: vec![self.expr(0)?],
                info: None,
            };
            checks.push(expr);
            self.eat(";");
        }
        Ok(checks)
    }
    fn statement(&mut self) -> Result<Stmt> {
        let at = self.at();
        if self.token() == "call" {
            return Ok(Stmt {
                op: "do".into(),
                name: String::new(),
                args: vec![self.expr(0)?],
                at,
            });
        }
        let op = self.ident()?;
        if self.eat(".") {
            let method = self.ident()?;
            let call = Expr {
                op: format!("@{op}.{method}"),
                args: self.args()?,
                at,
                info: None,
            };
            return Ok(Stmt {
                op: "do".into(),
                name: String::new(),
                args: vec![call],
                at,
            });
        }
        let mut name = String::new();
        match op.as_str() {
            "check" => {
                let args = vec![self.expr(0)?];
                self.need("else")?;
                let name = if self.token().starts_with('"') {
                    let msg = self.token().to_string();
                    self.pos += 1;
                    msg
                } else {
                    self.ident()?
                };
                return Ok(Stmt { op, name, args, at });
            }
            "emit" => {
                if self.token() != "(" {
                    name = self.ident()?;
                    let args = self.args()?;
                    return Ok(Stmt { op, name, args, at });
                }
                self.need("(")?;
                self.need("topics")?;
                self.need(":")?;
                let mut args = self.indices()?;
                self.need(",")?;
                self.need("data")?;
                self.need(":")?;
                args.push(self.expr(0)?);
                self.need(")")?;
                return Ok(Stmt { op, name, args, at });
            }
            "delete" | "extend" => {
                name = self.ident()?;
                let mut args = self.indices()?;
                if op == "extend" {
                    self.need("(")?;
                    self.need("threshold")?;
                    self.need(":")?;
                    args.push(self.expr(0)?);
                    self.need(",")?;
                    self.need("to")?;
                    self.need(":")?;
                    args.push(self.expr(0)?);
                    self.need(")")?;
                }
                return Ok(Stmt { op, name, args, at });
            }
            _ if self.token() == "(" && !matches!(op.as_str(), "return" | "auth" | "let") => {
                let call = Expr {
                    op: format!("@{op}"),
                    args: self.args()?,
                    at,
                    info: None,
                };
                return Ok(Stmt {
                    op: "do".into(),
                    name,
                    args: vec![call],
                    at,
                });
            }
            "auth" => {
                let mut args = vec![self.expr(0)?];
                if self.eat("for") {
                    name = "scoped".into();
                    args.extend(self.args()?);
                }
                return Ok(Stmt { op, name, args, at });
            }
            "let" => {
                name = self.ident()?;
                self.need("=")?;
            }
            "return" => {}
            _ => {
                let mut args = self.indices()?;
                self.need("=")?;
                args.push(self.expr(0)?);
                return Ok(Stmt {
                    op: "write".into(),
                    name: op,
                    args,
                    at,
                });
            }
        }
        Ok(Stmt {
            op,
            name,
            args: vec![self.expr(0)?],
            at,
        })
    }
    fn indices(&mut self) -> Result<Vec<Expr>> {
        let mut args = vec![];
        if self.eat("[") {
            loop {
                args.push(self.expr(0)?);
                if self.eat("]") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(args)
    }
    fn args(&mut self) -> Result<Vec<Expr>> {
        let mut items = vec![];
        self.need("(")?;
        if !self.eat(")") {
            loop {
                items.push(self.expr(0)?);
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(items)
    }
    fn expr(&mut self, min: u8) -> Result<Expr> {
        let at = self.at();
        self.depth += 1;
        if self.depth > 64 {
            return Err((at, "expression too deeply nested".into()));
        }
        let mut lhs = if matches!(self.token(), "call" | "try") {
            let prefix = if self.eat("try") { "try:" } else { "call:" };
            self.need("call")?;
            let interface = self.ident()?;
            self.need("(")?;
            let mut args = vec![self.expr(0)?];
            self.need(")")?;
            self.need(".")?;
            let method = self.ident()?;
            args.extend(self.args()?);
            Expr {
                op: format!("{prefix}{interface}.{method}"),
                args,
                at,
                info: None,
            }
        } else if self.eat("require") {
            let target = self.expr(7)?;
            self.need("else")?;
            Expr {
                op: format!("require:{}", self.ident()?),
                args: vec![target],
                at,
                info: None,
            }
        } else if self.eat("if") {
            let cond = self.expr(0)?;
            self.need("{")?;
            let yes = self.expr(0)?;
            self.need("}")?;
            self.need("else")?;
            self.need("{")?;
            let no = self.expr(0)?;
            self.need("}")?;
            Expr {
                op: "if:".into(),
                args: vec![cond, yes, no],
                at,
                info: None,
            }
        } else if self.eat("match") {
            let mut args = vec![self.expr(0)?];
            self.need("{")?;
            loop {
                let at = self.at();
                let op = self.ident()?;
                let mut bindings = vec![];
                if self.eat("(") {
                    loop {
                        bindings.push(Expr {
                            at: self.at(),
                            op: self.ident()?,
                            args: vec![],
                            info: None,
                        });
                        if self.eat(")") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.need("=>")?;
                bindings.insert(0, self.expr(0)?);
                args.push(Expr {
                    op,
                    args: bindings,
                    at,
                    info: None,
                });
                if self.eat("}") {
                    break;
                }
                self.need(",")?;
            }
            Expr {
                op: "match:".into(),
                args,
                at,
                info: None,
            }
        } else if self.eat("!") {
            Expr {
                op: "!".into(),
                args: vec![self.expr(7)?],
                at,
                info: None,
            }
        } else if self.eat("(") {
            let e = self.expr(0)?;
            self.need(")")?;
            e
        } else {
            let token = self.token();
            let mut args = vec![];
            let mut op;
            if token.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '"') {
                op = token.into();
                self.pos += 1;
            } else {
                op = self.ident()?;
                if self.eat(":") {
                    self.need(":")?;
                    self.need("<")?;
                    if op == "empty_map" {
                        let key = self.ident()?;
                        self.need(",")?;
                        let value = if self.token() == "Vec" {
                            self.type_name()?
                        } else {
                            self.ident()?
                        };
                        op = format!("empty_map$Map<{key},{value}>");
                    } else if op == "none" && self.token() == "Vec" {
                        op = format!("none${}", self.type_name()?);
                    } else {
                        op = format!("{}${}", op, self.ident()?);
                    }
                    self.need(">")?;
                }
                if self.token() == "(" {
                    op.insert(0, '@');
                    args = self.args()?
                } else if self.token() == "[" {
                    op.insert(0, '#');
                    args = self.indices()?
                }
            }
            Expr {
                op,
                args,
                at,
                info: None,
            }
        };
        let mut chain = 0;
        loop {
            if self.eat(".") {
                if chain >= 64 {
                    return Err((at, "too many fields".into()));
                }
                chain += 1;
                let field = self.ident()?;
                let mut args = vec![lhs];
                if self.token() == "(" {
                    args.extend(self.args()?);
                    if args.len() == 1 {
                        return Err((at, "omit parentheses for a fieldless variant".into()));
                    }
                }
                lhs = Expr {
                    op: format!(".{field}"),
                    args,
                    at,
                    info: None,
                };
                continue;
            }
            let op = self.token();
            let prec = match op {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" | ">" | "<" | ">=" | "<=" => 3,
                "??" => 4,
                "+" | "-" => 5,
                "*" | "/" => 6,
                _ => break,
            };
            if prec < min {
                break;
            }
            chain += 1;
            if chain > 64 {
                return Err((at, "expression too long".into()));
            }
            let at = self.at();
            self.pos += 1;
            lhs = Expr {
                info: None,
                op: op.into(),
                args: vec![lhs, self.expr(prec + 1)?],
                at,
            };
        }
        self.depth -= 1;
        Ok(lhs)
    }
}
