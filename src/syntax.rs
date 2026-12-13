use crate::Result;
use soroban_env_common::xdr::{SC_SPEC_DOC_LIMIT, StringM};
use std::collections::BTreeMap;
mod declarations;
mod expressions;
mod imports;
use imports::Imports;
pub use imports::STANDARD;
mod lexer;
pub use lexer::lex;
use lexer::scan;

pub type Doc = StringM<SC_SPEC_DOC_LIMIT>;

#[derive(Clone, Copy, PartialEq)]
pub enum EventFormat {
    Map,
    Vec,
    Single,
}

#[derive(Clone)]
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

#[derive(Default, Clone)]
pub struct Contract {
    pub constants: BTreeMap<String, String>,
    pub name: String,
    pub docs: BTreeMap<String, Doc>,
    pub events: BTreeMap<String, Event>,
    pub has_auth_context: bool,
    pub tests: Vec<(String, Option<String>, Vec<Expr>)>,
    pub modules: BTreeMap<String, (Contract, usize, bool)>,
    pub groups: BTreeMap<String, Vec<String>>,
    imported: std::collections::BTreeSet<std::path::PathBuf>,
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
        if crate::ir::option_inner(name).is_some() {
            return Some(vec!["Some".into(), "None".into()]);
        }
        match self.schemas.get(name) {
            Some(Schema::Numeric(cases)) => Some(cases.iter().map(|(n, _)| n.clone()).collect()),
            Some(Schema::Union(cases)) => Some(cases.iter().map(|(n, _)| n.clone()).collect()),
            _ => self.enums.get(name).cloned(),
        }
    }
}

#[derive(Clone)]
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

#[derive(Clone)]
pub struct Storage {
    pub explicit_key: bool,
    pub key: String,
    pub class: i64,
    pub indices: Vec<String>,
    pub ty: String,
    pub at: usize,
}

struct Parser<'a> {
    src: &'a str,
    tokens: Vec<(&'a str, usize)>,
    docs: BTreeMap<usize, String>,
    pos: usize,
    depth: usize,
    import_site: Option<usize>,
}

pub fn parse(src: &str, dir: &std::path::Path) -> Result<Contract> {
    Parser::new(src, None)?.contract(&mut Imports::new(dir), dir)
}

pub fn parse_suite(
    src: &str,
    dir: &std::path::Path,
) -> Result<(Contract, BTreeMap<String, Contract>)> {
    let mut parser = Parser::new(src, None)?;
    let mut imports = Imports::new(dir);
    let mut base = parser.contract_body(&mut imports, dir)?;
    let mut tests = std::mem::take(&mut base.tests);
    let mut profiles = BTreeMap::new();
    while !parser.token().is_empty() {
        if parser.eat("test") {
            tests.push(parser.test_case()?);
            continue;
        }
        parser.need("fixture")?;
        let at = parser.at();
        let name = parser.ident()?;
        parser.need("{")?;
        let mut profile = base.clone();
        let mut fixture = Contract::default();
        parser.members(&mut fixture, &mut imports, dir, Some(&mut profile))?;
        parser.need("}")?;
        for f in fixture.functions {
            profile.functions.retain(|old| old.name != f.name);
            profile.functions.push(f);
        }
        profile.constants.extend(fixture.constants);
        profile.storage.extend(fixture.storage);
        profile.errors.extend(fixture.errors);
        profile.records.extend(fixture.records);
        profile.enums.extend(fixture.enums);
        profile.schemas.extend(fixture.schemas);
        profile.events.extend(fixture.events);
        profile.docs.extend(fixture.docs);
        if profiles.insert(name, profile).is_some() {
            return Err((at, "duplicate fixture".into()));
        }
    }
    parser.finish()?;
    base.tests = tests;
    Ok((base, profiles))
}

impl<'a> Parser<'a> {
    fn new(src: &'a str, import_site: Option<usize>) -> Result<Self> {
        let mut docs = BTreeMap::new();
        let tokens = scan(src, &mut docs)?;
        Ok(Self {
            src,
            tokens,
            docs,
            pos: 0,
            depth: 0,
            import_site,
        })
    }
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
        self.import_site.unwrap_or(self.offset())
    }
    // Documentation is indexed within the declaring source even when
    // diagnostics for an imported member point at the caller's use site.
    fn offset(&self) -> usize {
        self.tokens[self.pos].1
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.token() != s {
            return false;
        }
        self.pos += 1;
        true
    }
    fn newline(&self) -> bool {
        let (prev, pos) = self.tokens[self.pos - 1];
        self.src[pos + prev.len()..self.offset()].contains('\n')
    }
    fn terminate(&mut self) -> Result<()> {
        if !self.eat(";") && self.token() != "}" && !self.newline() {
            return Err((
                self.at(),
                "expected newline or `;` between statements".into(),
            ));
        }
        Ok(())
    }
    fn list_end(&mut self, close: &str) -> Result<bool> {
        if self.eat(close) {
            return Ok(true);
        }
        self.need(",")?;
        Ok(self.eat(close))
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
    fn map_type(&mut self, depth: u8) -> Result<String> {
        let key = self.item_type(depth)?;
        self.need(",")?;
        let value = self.item_type(depth)?;
        Ok(format!("Map<{key},{value}>"))
    }
    fn item_type(&mut self, depth: u8) -> Result<String> {
        if depth >= 8 {
            return Err((self.at(), "collection type nested too deeply".into()));
        }
        let n = self.ident()?;
        if !matches!(n.as_str(), "Map" | "Vec" | "Option" | "Tuple") {
            return Ok(n);
        }
        self.need("<")?;
        let ty = if n == "Map" {
            self.map_type(depth + 1)?
        } else {
            let mut parts = vec![self.item_type(depth + 1)?];
            while n == "Tuple" && self.eat(",") && self.token() != ">" {
                if parts.len() == 12 {
                    return Err((self.at(), "at most 12 tuple fields".into()));
                }
                parts.push(self.item_type(depth + 1)?);
            }
            format!("{n}<{}>", parts.join(","))
        };
        self.need(">")?;
        Ok(ty)
    }
    fn type_name(&mut self) -> Result<String> {
        self.item_type(0)
    }
    fn payload(&mut self, c: &mut Contract, owner: Option<&str>) -> Result<Vec<String>> {
        self.need("(")?;
        let mut types = vec![];
        loop {
            if let Some(name) = owner {
                self.document(c, self.offset(), format!("type {name}.{}", types.len()))?;
            }
            types.push(self.type_name()?);
            if !self.eat(",") || self.token() == ")" {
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
                let at = self.offset();
                let name = self.ident()?;
                self.document(c, at, format!("fn {owner}.{name}"))?;
                if name.len() > 30 {
                    return Err((at, "parameter name exceeds 30 characters".into()));
                }
                if items.iter().any(|(n, _)| *n == name) {
                    return Err((at, "duplicate parameter".into()));
                }
                self.need(":")?;
                items.push((name, self.type_name()?));
                if self.list_end(")")? {
                    break;
                }
            }
        }
        Ok(items)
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
            self.terminate()?;
        }
        Ok(checks)
    }
    // Balanced markers keep every branch visible to module expansion and
    // effect analysis, including branches never taken at runtime.
    fn block(&mut self, body: &mut Vec<Stmt>, depth: usize) -> Result<()> {
        if depth > 32 {
            return Err((self.at(), "statement nesting too deep".into()));
        }
        self.need("{")?;
        while !self.eat("}") {
            if self.eat("if") {
                self.conditional(body, depth)?;
            } else {
                body.push(self.statement()?);
            }
            self.terminate()?;
        }
        Ok(())
    }
    fn conditional(&mut self, body: &mut Vec<Stmt>, depth: usize) -> Result<()> {
        let at = self.at();
        let marker = |op: &str, args| Stmt {
            op: op.into(),
            args,
            at,
            name: String::new(),
        };
        body.push(marker("$if", vec![self.expr(0)?]));
        self.block(body, depth + 1)?;
        if self.eat("else") {
            body.push(marker("$else", vec![]));
            if self.eat("if") {
                self.conditional(body, depth + 1)?;
            } else {
                self.block(body, depth + 1)?;
            }
        }
        body.push(marker("$end", vec![]));
        Ok(())
    }
    fn failure_target(&mut self) -> Result<String> {
        if self.token().starts_with('"') {
            let msg = expressions::literal(self.token(), self.at())?;
            self.pos += 1;
            Ok(msg)
        } else {
            self.ident()
        }
    }
    fn statement(&mut self) -> Result<Stmt> {
        let at = self.at();
        if matches!(self.token(), "call" | "host") {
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
                let name = self.failure_target()?;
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
                if self.eat(",") && self.token() != ")" {
                    self.need("data")?;
                    self.need(":")?;
                    args.push(self.expr(0)?);
                    self.eat(",");
                } else {
                    args.push(Expr {
                        op: "@empty_map$Map<Symbol,Val>".into(),
                        args: vec![],
                        at,
                        info: None,
                    });
                }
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
                    self.eat(",");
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
            "_" => {
                self.need("=")?;
                return Ok(Stmt {
                    op: "discard".into(),
                    name,
                    args: vec![self.expr(0)?],
                    at,
                });
            }
            "write" => {
                let slot = self.ident()?;
                let mut args = self.indices()?;
                self.need("=")?;
                args.push(self.expr(0)?);
                return Ok(Stmt {
                    op: "write".into(),
                    name: slot,
                    args,
                    at,
                });
            }
            _ => {
                return Err((
                    at,
                    "expected statement; use `write slot = value` for storage".into(),
                ));
            }
        }
        Ok(Stmt {
            op,
            name,
            args: vec![self.expr(0)?],
            at,
        })
    }
}
