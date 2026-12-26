use crate::{Result, diagnostic::SourceMap, ir::Type};
pub use soroban_env_common::StorageType as StorageClass;
use soroban_env_common::xdr::{SC_SPEC_DOC_LIMIT, StringM};
use std::collections::BTreeMap;
mod declarations;
mod errors;
pub use errors::Errors;
mod expressions;
mod imports;
mod native;
pub mod test_helpers;
use imports::Imports;
pub use imports::STANDARD;
mod lexer;
pub use lexer::lex;
use lexer::scan_at;

pub type Doc = StringM<SC_SPEC_DOC_LIMIT>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EventFormat {
    Map,
    Vec,
    Single,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Event {
    pub at: usize,
    pub prefix: Vec<String>,
    pub fields: Vec<(String, Type)>,
    pub topics: usize,
    pub format: EventFormat,
}

impl Event {
    pub fn same_shape(&self, other: &Self) -> bool {
        self.prefix == other.prefix
            && self.fields == other.fields
            && self.topics == other.topics
            && self.format == other.format
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntLit {
    pub digits: String,
    pub suffix: Option<Type>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    In,
    Concat,
}

impl BinaryOp {
    pub fn token(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::And => "&&",
            Self::Or => "||",
            Self::In => "in",
            Self::Concat => "++",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallScope {
    /// Unresolved source call `name(...)`.
    Local,
    /// Resolved module-qualified function call; never resolves to a builtin.
    Module,
    /// Builtin or non-function call frozen from an imported module.
    Builtin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Namespace {
    Env,
    Host,
    Interop,
}

impl Namespace {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Env => "env",
            Self::Host => "host",
            Self::Interop => "interop",
        }
    }
}

#[derive(Clone, Debug)]
pub struct StorageTarget {
    pub at: usize,
    pub name: String,
    pub keys: Vec<Expr>,
}

#[derive(Clone, Debug)]
pub enum ReadMode {
    Optional,
    Default(Box<Expr>),
    Require(String),
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    pub at: usize,
    pub variant: String,
    pub bindings: MatchBindings,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum MatchBindings {
    Fields(Vec<(String, usize)>),
    Discard,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub at: usize,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Bool(bool),
    Int(IntLit),
    Symbol(String),
    Str(String),
    Ident(String),
    None(Option<Box<Type>>),
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: Box<Type>,
    },
    Call {
        name: String,
        scope: CallScope,
        args: Vec<Expr>,
    },
    NamespacedCall {
        ns: Namespace,
        name: String,
        args: Vec<Expr>,
    },
    ModuleCall {
        module: String,
        method: String,
        args: Vec<Expr>,
    },
    InterfaceCall {
        try_call: bool,
        method: String,
        target: Box<Expr>,
        args: Vec<Expr>,
    },
    Member {
        base: Box<Expr>,
        name: String,
        args: Option<Vec<Expr>>,
    },
    Index {
        base: Box<Expr>,
        indices: Vec<Expr>,
    },
    FieldArg {
        name: String,
        value: Box<Expr>,
    },
    Spread(String),
    Tuple(Vec<Expr>),
    Vec {
        items: Vec<Expr>,
        annotation: Option<Box<Type>>,
    },
    Map {
        entries: Vec<(Expr, Expr)>,
        annotation: Option<Box<Type>>,
    },
    StorageExists(StorageTarget),
    StorageRead {
        target: StorageTarget,
        mode: ReadMode,
    },
    Default {
        value: Box<Expr>,
        fallback: Box<Expr>,
    },
    Demand {
        value: Box<Expr>,
        error: String,
    },
    Fail(String),
    If {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Bind {
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Authorize {
        method: String,
        target: Box<Expr>,
        args: Vec<Expr>,
    },
    AuthArgs {
        method: String,
        args: Vec<Expr>,
    },
    Upgrade(Box<Expr>),
    MockAuth,
    DenyAuth,
    Setup {
        slot: String,
        indices: Vec<Expr>,
        value: Box<Expr>,
    },
    Inspect {
        slot: String,
        indices: Vec<Expr>,
    },
    MockCall {
        method: String,
        target: Box<Expr>,
        args: Vec<Expr>,
        response: Box<Expr>,
    },
    For {
        index: String,
        count: Box<Expr>,
        body: Vec<Expr>,
    },
    TestLet {
        name: String,
        annotation: Option<Box<Type>>,
        value: Box<Expr>,
    },
    Assume(Box<Expr>),
    Discard(Box<Expr>),
    Assert(Box<Expr>),
    Do(Box<Expr>),
}

impl Expr {
    pub fn new(at: usize, kind: ExprKind) -> Self {
        Self { at, kind }
    }

    pub fn try_visit_children<E>(
        &self,
        f: &mut impl FnMut(&Expr) -> std::result::Result<(), E>,
    ) -> std::result::Result<(), E> {
        use ExprKind::*;
        match &self.kind {
            Bool(_) | Int(_) | Symbol(_) | Str(_) | Ident(_) | None(_) | Spread(_) | Fail(_)
            | MockAuth | DenyAuth => Ok(()),
            Unary { operand: a, .. }
            | Cast { expr: a, .. }
            | FieldArg { value: a, .. }
            | Demand { value: a, .. }
            | Upgrade(a)
            | TestLet { value: a, .. }
            | Assume(a)
            | Discard(a)
            | Assert(a)
            | Do(a) => f(a),
            Binary {
                left: a, right: b, ..
            }
            | Default {
                value: a,
                fallback: b,
            }
            | Bind {
                value: a, body: b, ..
            } => {
                f(a)?;
                f(b)
            }
            If {
                cond,
                then_expr,
                else_expr,
            } => {
                f(cond)?;
                f(then_expr)?;
                f(else_expr)
            }
            Call { args, .. }
            | NamespacedCall { args, .. }
            | ModuleCall { args, .. }
            | AuthArgs { args, .. }
            | Tuple(args)
            | Vec { items: args, .. }
            | StorageExists(StorageTarget { keys: args, .. })
            | Inspect { indices: args, .. } => args.iter().try_for_each(f),
            Map { entries, .. } => entries.iter().try_for_each(|(k, v)| {
                f(k)?;
                f(v)
            }),
            InterfaceCall { target, args, .. } | Authorize { target, args, .. } => {
                f(target)?;
                args.iter().try_for_each(f)
            }
            MockCall {
                target,
                args,
                response,
                ..
            } => {
                f(target)?;
                args.iter().try_for_each(&mut *f)?;
                f(response)
            }
            Member { base, args, .. } => {
                f(base)?;
                if let Some(args) = args {
                    args.iter().try_for_each(f)?;
                }
                Ok(())
            }
            Index { base, indices } => {
                f(base)?;
                indices.iter().try_for_each(f)
            }
            StorageRead { target, mode } => {
                target.keys.iter().try_for_each(&mut *f)?;
                if let ReadMode::Default(fallback) = mode {
                    f(fallback)?;
                }
                Ok(())
            }
            Match { scrutinee, arms } => {
                f(scrutinee)?;
                arms.iter().try_for_each(|arm| f(&arm.body))
            }
            Setup { indices, value, .. } => {
                indices.iter().try_for_each(&mut *f)?;
                f(value)
            }
            For { count, body, .. } => {
                f(count)?;
                body.iter().try_for_each(f)
            }
        }
    }

    pub fn try_visit_children_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut Expr) -> std::result::Result<(), E>,
    ) -> std::result::Result<(), E> {
        use ExprKind::*;
        match &mut self.kind {
            Bool(_) | Int(_) | Symbol(_) | Str(_) | Ident(_) | None(_) | Spread(_) | Fail(_)
            | MockAuth | DenyAuth => Ok(()),
            Unary { operand: a, .. }
            | Cast { expr: a, .. }
            | FieldArg { value: a, .. }
            | Demand { value: a, .. }
            | Upgrade(a)
            | TestLet { value: a, .. }
            | Assume(a)
            | Discard(a)
            | Assert(a)
            | Do(a) => f(a),
            Binary {
                left: a, right: b, ..
            }
            | Default {
                value: a,
                fallback: b,
            }
            | Bind {
                value: a, body: b, ..
            } => {
                f(a)?;
                f(b)
            }
            If {
                cond,
                then_expr,
                else_expr,
            } => {
                f(cond)?;
                f(then_expr)?;
                f(else_expr)
            }
            Call { args, .. }
            | NamespacedCall { args, .. }
            | ModuleCall { args, .. }
            | AuthArgs { args, .. }
            | Tuple(args)
            | Vec { items: args, .. }
            | StorageExists(StorageTarget { keys: args, .. })
            | Inspect { indices: args, .. } => args.iter_mut().try_for_each(f),
            Map { entries, .. } => entries.iter_mut().try_for_each(|(k, v)| {
                f(k)?;
                f(v)
            }),
            InterfaceCall { target, args, .. } | Authorize { target, args, .. } => {
                f(target)?;
                args.iter_mut().try_for_each(f)
            }
            MockCall {
                target,
                args,
                response,
                ..
            } => {
                f(target)?;
                args.iter_mut().try_for_each(&mut *f)?;
                f(response)
            }
            Member { base, args, .. } => {
                f(base)?;
                if let Some(args) = args {
                    args.iter_mut().try_for_each(f)?;
                }
                Ok(())
            }
            Index { base, indices } => {
                f(base)?;
                indices.iter_mut().try_for_each(f)
            }
            StorageRead { target, mode } => {
                target.keys.iter_mut().try_for_each(&mut *f)?;
                if let ReadMode::Default(fallback) = mode {
                    f(fallback)?;
                }
                Ok(())
            }
            Match { scrutinee, arms } => {
                f(scrutinee)?;
                arms.iter_mut().try_for_each(|arm| f(&mut arm.body))
            }
            Setup { indices, value, .. } => {
                indices.iter_mut().try_for_each(&mut *f)?;
                f(value)
            }
            For { count, body, .. } => {
                f(count)?;
                body.iter_mut().try_for_each(f)
            }
        }
    }
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct Stmt<E = Expr, S = String, T = S, F = String> {
    #[serde(skip)]
    pub at: usize,
    pub kind: StmtKind<E, S, T, F>,
}

#[derive(Clone, Debug, serde::Serialize)]
pub enum StmtKind<E = Expr, S = String, T = S, F = String> {
    Let {
        #[serde(skip)] // Checked references use lexical slots.
        name: String,
        #[serde(skip)] // The checked value carries the resolved type.
        annotation: Option<Type>,
        value: E,
    },
    Discard(E),
    Do(E),
    Return(E),
    If {
        condition: E,
        then_body: Vec<Stmt<E, S, T, F>>,
        // An explicit empty else still has a WASM instruction and a policy lock entry.
        else_body: Option<Vec<Stmt<E, S, T, F>>>,
    },
    Check {
        condition: E,
        error: F,
    },
    Auth {
        principal: E,
        scope: Option<Vec<E>>,
    },
    Write {
        target: S,
        keys: Vec<E>,
        value: E,
    },
    Delete {
        target: S,
        keys: Vec<E>,
    },
    Extend {
        target: T,
        keys: Vec<E>,
        ttl: [E; 2],
    },
    Emit {
        event: Option<String>,
        args: Vec<E>,
    },
}

#[derive(Clone)]
pub struct Guard {
    pub at: usize,
    pub condition: Expr,
    pub error: String,
}

impl<E, S, T, F> Stmt<E, S, T, F> {
    /// Direct operands in source order. For an if this is just the condition.
    pub fn expressions(&self) -> impl Iterator<Item = &E> {
        use StmtKind::*;
        use std::slice::from_ref;
        let (first, rest): (&[E], &[E]) = match &self.kind {
            Let { value, .. } | Discard(value) | Do(value) | Return(value) => {
                (from_ref(value), &[])
            }
            If { condition, .. } | Check { condition, .. } => (from_ref(condition), &[]),
            Auth { principal, scope } => {
                (from_ref(principal), scope.as_deref().unwrap_or_default())
            }
            Write { keys, value, .. } => (keys, from_ref(value)),
            Delete { keys, .. } => (keys, &[]),
            Extend { keys, ttl, .. } => (keys, ttl),
            Emit { args, .. } => (args, &[]),
        };
        first.iter().chain(rest)
    }

    pub fn expressions_mut(&mut self) -> impl Iterator<Item = &mut E> {
        use StmtKind::*;
        use std::slice::from_mut;
        let (first, rest): (&mut [E], &mut [E]) = match &mut self.kind {
            Let { value, .. } | Discard(value) | Do(value) | Return(value) => {
                (from_mut(value), &mut [])
            }
            If { condition, .. } | Check { condition, .. } => (from_mut(condition), &mut []),
            Auth { principal, scope } => (
                from_mut(principal),
                scope.as_deref_mut().unwrap_or_default(),
            ),
            Write { keys, value, .. } => (keys, from_mut(value)),
            Delete { keys, .. } => (keys, &mut []),
            Extend { keys, ttl, .. } => (keys, ttl),
            Emit { args, .. } => (args, &mut []),
        };
        first.iter_mut().chain(rest)
    }
}

/// A body consisting solely of an unconditional return.
pub fn single_return<E, S, T, F>(body: &[Stmt<E, S, T, F>]) -> Option<&E> {
    let [stmt] = body else { return None };
    match &stmt.kind {
        StmtKind::Return(value) => Some(value),
        _ => None,
    }
}

/// Visit every statement in source order, including both arms of each if.
pub fn statements<E, S, T, F>(
    body: &[Stmt<E, S, T, F>],
) -> impl Iterator<Item = &Stmt<E, S, T, F>> {
    let mut blocks = vec![body.iter()];
    std::iter::from_fn(move || {
        loop {
            if let Some(stmt) = blocks.last_mut()?.next() {
                if let StmtKind::If {
                    then_body,
                    else_body,
                    ..
                } = &stmt.kind
                {
                    if let Some(otherwise) = else_body {
                        blocks.push(otherwise.iter());
                    }
                    blocks.push(then_body.iter());
                }
                return Some(stmt);
            }
            blocks.pop();
        }
    })
}

#[derive(Clone, Debug)]
pub enum Throws {
    Group { name: String, panics: Vec<String> },
    HostError,
}

#[derive(Clone, Debug)]
pub struct Func<S = Stmt> {
    pub name: String,
    pub public: bool,
    pub view: bool,
    pub imported: bool,
    pub params: Vec<(String, Type)>,
    pub output: Type,
    pub throws: Option<Throws>,
    pub tuple_success: bool,
    pub body: Vec<S>,
    pub at: usize,
}

impl<S> Func<S> {
    pub fn same_signature<T>(&self, other: &Func<T>) -> bool {
        self.name == other.name && self.params == other.params && self.output == other.output
    }

    pub fn with_body<T>(self, body: Vec<T>) -> Func<T> {
        Func {
            name: self.name,
            public: self.public,
            view: self.view,
            imported: self.imported,
            params: self.params,
            output: self.output,
            throws: self.throws,
            tuple_success: self.tuple_success,
            body,
            at: self.at,
        }
    }
}

// ScSpecTypeTuple.valueTypes is bounded independently of named tuple structs.
pub const MAX_TUPLE_FIELDS: usize = 12;

pub fn valid_symbol(s: &str) -> bool {
    s.len() <= 32 && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[derive(Clone, Debug, serde::Serialize)]
pub enum RuleStep<V, Binding> {
    Assume(V),
    Symbolic {
        name: String,
        ty: Type,
    },
    Let {
        name: String,
        ty: Binding,
        value: V,
    },
    Call {
        binding: Option<String>,
        #[serde(skip)]
        annotation: Option<Type>,
        method: String,
        args: Vec<V>,
    },
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct ProofRule<T, V = T, Binding = Option<Type>> {
    #[serde(skip)]
    pub at: usize,
    pub params: Vec<(String, Type)>,
    pub assumptions: Vec<T>,
    pub steps: Vec<RuleStep<V, Binding>>,
    pub goal: RuleGoal<T>,
}

#[derive(Clone, Debug, serde::Serialize)]
pub enum RuleGoal<T> {
    Assert(T),
    Satisfy(T),
    Reject,
}

#[derive(Default, Clone)]
pub struct Spec {
    pub rules: BTreeMap<String, ProofRule<Expr>>,
    pub invariants: Vec<Expr>,
    pub methods: BTreeMap<String, (usize, Vec<String>, Vec<Expr>)>,
}

#[derive(Default, Clone)]
pub struct TestCase {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub fixture: Option<String>,
    pub checks: Vec<Expr>,
}

#[derive(Clone)]
pub struct Export {
    pub module: String,
    pub item: String,
    pub at: usize,
    pub doc: Option<Doc>,
}

impl Export {
    pub fn methods<'a>(&'a self, groups: &'a BTreeMap<String, Vec<String>>) -> &'a [String] {
        groups
            .get(&self.item)
            .map_or(std::slice::from_ref(&self.item), Vec::as_slice)
    }
}

#[derive(Default, Clone)]
pub struct Contract {
    pub sdk_linker: bool,
    // One leading check in the expanded method per guarded path, in order.
    pub boundaries: BTreeMap<String, Vec<(String, bool)>>,
    pub spec: Option<Spec>,
    pub exports_sep41: bool,
    pub constants: BTreeMap<String, IntLit>,
    pub name: String,
    pub docs: BTreeMap<String, Doc>,
    pub public_types: std::collections::BTreeSet<String>,
    pub local_records: std::collections::BTreeSet<String>,
    pub error_groups: BTreeMap<String, Vec<String>>,
    pub events: BTreeMap<String, Event>,
    pub has_auth_context: bool,
    pub modules: BTreeMap<String, (Contract, usize, bool)>,
    pub groups: BTreeMap<String, Vec<String>>,
    imported: std::collections::BTreeSet<std::path::PathBuf>,
    pub exports: Vec<Export>,
    pub error_docs: Vec<Export>,
    pub policies:
        std::collections::BTreeMap<String, std::collections::BTreeMap<String, Option<Guard>>>,
    pub functions: Vec<Func>,
    pub interfaces: std::collections::BTreeMap<String, Func>,
    pub storage: std::collections::BTreeMap<String, Storage>,
    pub records: std::collections::BTreeMap<String, Vec<(String, Type)>>,
    pub enums: std::collections::BTreeMap<String, Vec<String>>,
    pub schemas: std::collections::BTreeMap<String, Schema>,
    pub errors: Errors,
}

impl Contract {
    fn has_type(&self, name: &str) -> bool {
        self.records.contains_key(name)
            || self.enums.contains_key(name)
            || self.schemas.contains_key(name)
    }

    // Modules and test fixtures can import the same wire declarations.
    // Merge only identical definitions, never their source positions.
    pub fn merge_declarations(&mut self, source: &mut Self, at: usize) -> Result<()> {
        use std::mem::take;
        self.public_types.append(&mut source.public_types);
        if self.records.keys().any(|n| {
            source.records.contains_key(n)
                && self.local_records.contains(n) != source.local_records.contains(n)
        }) {
            return Err((at, "local record collision".into()));
        }
        self.local_records.append(&mut source.local_records);
        if self.error_groups.keys().any(|n| source.has_type(n))
            || source.error_groups.keys().any(|n| self.has_type(n))
        {
            return Err((at, "error group collision".into()));
        }
        for (group, cases) in take(&mut source.error_groups) {
            let existing = self.error_groups.entry(group.clone()).or_default();
            let composed = !existing.is_empty() && *existing != cases;
            if group != "Error" && composed {
                return Err((at, "error group collision".into()));
            }
            for case in cases {
                if !existing.contains(&case) {
                    existing.push(case);
                }
            }
            // A composed default enum has no single declaration order.
            if composed {
                existing.sort();
            }
        }
        for (name, interface) in take(&mut source.interfaces) {
            if self
                .interfaces
                .get(&name)
                .is_some_and(|old| !old.same_signature(&interface))
            {
                return Err((at, "interface collision".into()));
            }
            self.interfaces.entry(name).or_insert(interface);
        }
        for (name, event) in take(&mut source.events) {
            if self
                .events
                .get(&name)
                .is_some_and(|old| !old.same_shape(&event))
            {
                return Err((at, "event collision".into()));
            }
            self.events.entry(name).or_insert(event);
        }
        self.errors.merge(take(&mut source.errors), at)?;
        for (name, fields) in take(&mut source.records) {
            if self.enums.contains_key(&name)
                || self.schemas.contains_key(&name)
                || self.records.get(&name).is_some_and(|old| old != &fields)
            {
                return Err((at, "record collision".into()));
            }
            self.records.insert(name, fields);
        }
        for (name, variants) in take(&mut source.enums) {
            if self.records.contains_key(&name)
                || self.schemas.contains_key(&name)
                || self.enums.get(&name).is_some_and(|old| old != &variants)
            {
                return Err((at, "enum collision".into()));
            }
            self.enums.insert(name, variants);
        }
        for (name, schema) in take(&mut source.schemas) {
            if self.enums.contains_key(&name)
                || self.records.contains_key(&name)
                || self.schemas.get(&name).is_some_and(|old| old != &schema)
            {
                return Err((at, "schema collision".into()));
            }
            self.schemas.insert(name, schema);
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub enum Schema {
    Tuple(Vec<Type>),
    Union(Vec<(String, Vec<Type>)>),
    Numeric(Vec<(String, u32)>),
}

impl Schema {
    pub fn types(&self) -> Vec<&Type> {
        match self {
            Self::Tuple(fields) => fields.iter().collect(),
            Self::Union(cases) => cases.iter().flat_map(|(_, fields)| fields.iter()).collect(),
            Self::Numeric(_) => vec![],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub enum BareIndex {
    Address,
    U64,
    U128,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub enum StorageKey {
    /// Only implicit symbols are prefixed during module expansion.
    #[serde(rename = "Symbol")] // Both encode the same symbol after expansion.
    ImplicitSymbol(String),
    Symbol(String),
    String(String),
    U32(u32),
    /// A one-element vector containing a symbol, e.g. `['Admin']`.
    Singleton(String),
    /// A symbol followed by all indices in declaration order.
    Tagged(String),
    Bare(BareIndex),
    WrappedAddress,
}

impl StorageKey {
    pub fn valid(&self) -> bool {
        match self {
            Self::ImplicitSymbol(s) | Self::Symbol(s) | Self::Singleton(s) | Self::Tagged(s) => {
                valid_symbol(s)
            }
            Self::String(_) | Self::U32(_) | Self::Bare(_) | Self::WrappedAddress => true,
        }
    }

    // A bare symbol and an indexed tag reserve the same name, even for
    // different index lists. A singleton symbol vector is a separate key.
    fn conflicts(&self, other: &Self) -> bool {
        use StorageKey::*;
        match (self, other) {
            (
                ImplicitSymbol(a) | Symbol(a) | Tagged(a),
                ImplicitSymbol(b) | Symbol(b) | Tagged(b),
            ) => a == b,
            _ => self == other,
        }
    }

    /// Published audit locks use these spellings. They are
    /// output only; ledger operations use the key variants directly.
    pub fn lock_name(&self) -> String {
        match self {
            Self::ImplicitSymbol(s) | Self::Symbol(s) | Self::Tagged(s) => s.clone(),
            Self::Singleton(s) => format!("#{s}"),
            Self::String(s) => format!("\"{s}"),
            Self::U32(n) => format!(":{n}"),
            Self::Bare(BareIndex::Address) => "!Address".into(),
            Self::Bare(BareIndex::U64) => "!u64".into(),
            Self::Bare(BareIndex::U128) => "!u128".into(),
            Self::WrappedAddress => "@".into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Storage {
    pub path: String,
    pub key: StorageKey,
    pub class: StorageClass,
    pub indices: Vec<Type>,
    pub ty: Type,
    pub at: usize,
}

impl Storage {
    pub fn conflicts(&self, other: &Self) -> bool {
        self.class == other.class && self.key.conflicts(&other.key)
    }
}

struct Parser<'a> {
    src: &'a str,
    base: usize,
    tokens: Vec<(&'a str, usize)>,
    docs: BTreeMap<usize, String>,
    pos: usize,
    depth: usize,
    testing: bool,
}

pub fn parse_with_sources(
    src: &str,
    dir: &std::path::Path,
) -> std::result::Result<(Contract, SourceMap), (SourceMap, (usize, String))> {
    let mut imports = Imports::new(dir, src);
    let result = Parser::new_at(src, 0).and_then(|parser| parser.contract(&mut imports, dir));
    match result {
        Ok(contract) => Ok((contract, imports.sources)),
        Err(err) => Err((imports.sources, err)),
    }
}

pub fn parse(src: &str, dir: &std::path::Path) -> Result<Contract> {
    parse_with_sources(src, dir)
        .map(|(contract, _)| contract)
        .map_err(|(_, err)| err)
}

/// The protocol belongs to the companion, not the contract language. Keep
/// the original source boundary for audit locations and translation checks.
pub struct SuiteSource {
    pub text: String,
    // Only file-based suites have a separately buildable contract.
    contract_len: Option<usize>,
    companion_header: String,
    pub protocol: u32,
}

impl SuiteSource {
    pub fn inline(text: String) -> Self {
        Self {
            text,
            contract_len: None,
            companion_header: String::new(),
            protocol: crate::DEFAULT_PROTOCOL,
        }
    }

    pub fn new(text: String, companion: Option<&str>) -> std::result::Result<Self, String> {
        let mut suite = Self::inline(text);
        suite.contract_len = Some(suite.text.len());
        if let Some(sidecar) = companion {
            let diagnostic =
                |(at, msg)| format!("companion:{}", crate::format_error(sidecar, at, msg));
            let tokens = lex(sidecar).map_err(diagnostic)?;
            let body = if tokens[0].0 == "protocol" {
                let literal = tokens[1].0;
                suite.protocol = literal
                    .parse::<u32>()
                    .ok()
                    .filter(|n| n.to_string() == literal)
                    .ok_or_else(|| {
                        diagnostic((tokens[1].1, "expected a protocol number".into()))
                    })?;
                crate::validate_protocol(suite.protocol)
                    .map_err(|msg| diagnostic((tokens[1].1, msg)))?;
                suite.companion_header.push_str(&sidecar[..tokens[2].1]);
                &sidecar[tokens[2].1..]
            } else {
                sidecar
            };
            suite.text.push('\n');
            suite.text.push_str(body);
        }
        Ok(suite)
    }

    pub fn contract(&self) -> &str {
        &self.text[..self.contract_len.unwrap_or(self.text.len())]
    }

    fn format_root_location(&self, at: usize) -> String {
        let end = self.contract().len();
        if at > end && at <= self.text.len() {
            // Suite hashes and replay offsets omit the protocol header. Restore
            // it only for diagnostics in the original companion file.
            let mut companion = self.companion_header.clone();
            companion.push_str(&self.text[end + 1..]);
            let offset = self.companion_header.len() + at - end - 1;
            let (line, col) = crate::diagnostic::line_col(&companion, offset);
            return format!("companion:{line}:{col}");
        }
        let (line, col) = crate::diagnostic::line_col(self.contract(), at);
        format!("{line}:{col}")
    }

    pub fn diagnostic(&self, (at, msg): (usize, String)) -> String {
        format!("{}: {msg}", self.format_root_location(at))
    }

    pub fn diagnostic_in(&self, sources: &SourceMap, (at, msg): (usize, String)) -> String {
        sources.format_with(at, &msg, |offset| self.format_root_location(offset))
    }

    pub fn parse(&self, dir: &std::path::Path) -> std::result::Result<SuiteAst, String> {
        let mut imports = Imports::new(dir, &self.text);
        match parse_suite(&self.text, dir, self.contract_len, &mut imports) {
            Ok((contract, fixtures, tests)) => Ok(SuiteAst {
                contract,
                fixtures,
                tests,
                sources: imports.sources,
            }),
            Err(e) => Err(self.diagnostic_in(&imports.sources, e)),
        }
    }
}

pub struct Fixture {
    pub at: usize,
    pub contract: Contract,
}

pub struct SuiteAst {
    pub contract: Contract,
    pub fixtures: BTreeMap<String, Fixture>,
    pub tests: Vec<TestCase>,
    pub sources: SourceMap,
}

fn parse_suite(
    src: &str,
    dir: &std::path::Path,
    contract_len: Option<usize>,
    imports: &mut Imports,
) -> Result<(Contract, BTreeMap<String, Fixture>, Vec<TestCase>)> {
    let mut parser = Parser::new_at(src, 0)?;
    let root_error = |(at, msg)| match contract_len {
        Some(end) if at > end && at <= src.len() => {
            (end, "incomplete contract before companion".into())
        }
        _ => (at, msg),
    };
    let base = parser.contract_body(imports, dir).map_err(root_error)?;
    let mut tests = Vec::new();
    if let Some(end) = contract_len {
        while parser.at() < end && parser.eat("test") {
            tests.push(parser.test_case().map_err(root_error)?);
        }
        if parser.tokens[parser.pos - 1].1 >= end {
            return Err((end, "incomplete contract before companion".into()));
        }
        if parser.at() < end && !parser.token().is_empty() {
            return Err((parser.at(), "unexpected tokens after contract".into()));
        }
        if end < src.len() && src[..end].contains("/*") {
            // Block comments can cross a newline without producing a token.
            // A trailing one must close in the root file too.
            lex(&src[..end])?;
        }
    }
    let mut profiles = BTreeMap::new();
    while !parser.token().is_empty() {
        if parser.eat("test") {
            tests.push(parser.test_case()?);
            continue;
        }
        let at = parser.at();
        parser.need("fixture")?;
        let name = parser.ident()?;
        parser.need("{")?;
        let mut profile = base.clone();
        let mut fixture = Contract::default();
        parser.members(&mut fixture, imports, dir, Some(&mut profile))?;
        parser.need("}")?;
        profile.has_auth_context |= fixture.has_auth_context;
        profile.merge_declarations(&mut fixture, at)?;
        for f in fixture.functions {
            profile.functions.retain(|old| old.name != f.name);
            profile.functions.push(f);
        }
        for (n, v) in fixture.constants {
            if profile.constants.insert(n, v).is_some() {
                return Err((at, "duplicate constant in fixture".into()));
            }
        }
        for (n, st) in fixture.storage {
            if profile.storage.contains_key(&n)
                || profile.storage.values().any(|v| v.conflicts(&st))
            {
                return Err((st.at, "duplicate storage name or key in fixture".into()));
            }
            profile.storage.insert(n, st);
        }
        for (n, module) in fixture.modules {
            if profile.modules.insert(n, module).is_some() {
                return Err((at, "duplicate module in fixture".into()));
            }
        }
        for (n, group) in fixture.groups {
            if profile.groups.insert(n, group).is_some() {
                return Err((at, "duplicate export group in fixture".into()));
            }
        }
        for (n, policy) in fixture.policies {
            if profile.policies.insert(n, policy).is_some() {
                return Err((at, "duplicate policy in fixture".into()));
            }
        }
        profile.exports.extend(fixture.exports);
        profile.error_docs.extend(fixture.error_docs);
        profile.docs.extend(fixture.docs);
        let fixture = Fixture {
            at,
            contract: profile,
        };
        if profiles.insert(name, fixture).is_some() {
            return Err((at, "duplicate fixture".into()));
        }
    }
    parser.finish()?;
    for test in &mut tests {
        let schema = test
            .fixture
            .as_ref()
            .and_then(|n| profiles.get(n))
            .map(|fixture| &fixture.contract)
            .unwrap_or(&base);
        for step in &mut test.checks {
            native::resolve_test(step, schema)
        }
    }
    Ok((base, profiles, tests))
}

const MAX_TYPE_DEPTH: usize = 8;

// The parser bounds recursion, but inferred types can also grow across
// statements. In particular, (x, x) doubles the expanded type of x.
pub fn check_type_limits(ty: &Type, at: usize) -> Result<()> {
    // Count the canonical source spelling without allocating an unbounded string.
    struct Budget(usize);
    impl std::fmt::Write for Budget {
        fn write_str(&mut self, s: &str) -> std::fmt::Result {
            self.0 = self.0.checked_sub(s.len()).ok_or(std::fmt::Error)?;
            Ok(())
        }
    }
    if std::fmt::write(&mut Budget(4096), format_args!("{ty}")).is_err() {
        return Err((at, "expanded type exceeds 4096 bytes".into()));
    }
    if ty.depth() > MAX_TYPE_DEPTH {
        return Err((at, "collection type nested too deeply".into()));
    }
    Ok(())
}

impl<'a> Parser<'a> {
    fn new_at(src: &'a str, base: usize) -> Result<Self> {
        let mut docs = BTreeMap::new();
        let tokens = scan_at(src, base, &mut docs)?;
        Ok(Self {
            src,
            base,
            tokens,
            docs,
            pos: 0,
            depth: 0,
            testing: false,
        })
    }
    fn checked_doc(text: &str, at: usize) -> Result<Doc> {
        text.try_into().map_err(|_| {
            (
                at,
                format!("documentation exceeds {SC_SPEC_DOC_LIMIT} bytes"),
            )
        })
    }
    fn document(&mut self, c: &mut Contract, at: usize, key: String) -> Result<()> {
        if let Some(text) = self.docs.remove(&at) {
            c.docs.insert(key, Self::checked_doc(&text, at)?);
        }
        Ok(())
    }
    fn token(&self) -> &'a str {
        self.tokens[self.pos].0
    }
    fn at(&self) -> usize {
        self.tokens[self.pos].1
    }
    fn between(&self, start: usize, end: usize) -> &'a str {
        &self.src[start - self.base..end - self.base]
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
        self.between(pos + prev.len(), self.at()).contains('\n')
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
        self.identifier(32)
    }
    fn udt_name(&mut self) -> Result<String> {
        // Soro's type-name limit is independent of the runtime Symbol bound.
        self.identifier(60)
    }
    fn error_case(&mut self) -> Result<String> {
        // ScSpecUdtErrorEnumCaseV0.name is not a Soroban Symbol.
        self.identifier(60)
    }
    fn identifier(&mut self, limit: usize) -> Result<String> {
        let s = self.token();
        if !s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') || s.len() > limit {
            return Err((
                self.at(),
                format!("expected identifier (up to {limit} characters)"),
            ));
        }
        self.pos += 1;
        Ok(s.into())
    }
    fn item_type(&mut self, depth: usize) -> Result<Type> {
        if depth >= MAX_TYPE_DEPTH {
            return Err((self.at(), "collection type nested too deeply".into()));
        }
        let ty = if self.eat("[") {
            let first = self.item_type(depth + 1)?;
            let ty = if self.eat(":") {
                Type::map(first, self.item_type(depth + 1)?)
            } else {
                first.vector()
            };
            self.need("]")?;
            ty
        } else if self.eat("(") {
            let mut fields = vec![];
            loop {
                if fields.len() == MAX_TUPLE_FIELDS {
                    return Err((self.at(), "at most 12 tuple fields".into()));
                }
                fields.push(self.item_type(depth + 1)?);
                if self.list_end(")")? {
                    break;
                }
            }
            Type::Tuple(fields)
        } else {
            let at = self.at();
            let name = self.udt_name()?;
            match name.as_str() {
                "Val" => return Err((at, "use `Any` for a dynamic value".into())),
                "Map" | "Vec" | "Option" | "Tuple" => {
                    return Err((
                        at,
                        "use `[K: V]`, `[T]`, `T?` or `(A, B)` for collection types".into(),
                    ));
                }
                _ => Type::builtin(&name).unwrap_or(Type::Named(name)),
            }
        };
        Ok(if self.eat("?") { ty.optional() } else { ty })
    }
    fn type_name(&mut self) -> Result<Type> {
        let at = self.at();
        let ty = self.item_type(0)?;
        check_type_limits(&ty, at)?;
        Ok(ty)
    }
    fn payload(&mut self, c: &mut Contract, owner: Option<&str>) -> Result<Vec<Type>> {
        self.need("(")?;
        let limit = if owner.is_some() { 40 } else { 12 };
        let mut types = vec![];
        loop {
            if types.len() == limit {
                return Err((
                    self.at(),
                    if owner.is_some() {
                        "at most 40 tuple struct fields"
                    } else {
                        "at most 12 union payload fields"
                    }
                    .into(),
                ));
            }
            if let Some(name) = owner {
                self.document(c, self.at(), format!("type {name}.{}", types.len()))?;
            }
            types.push(self.type_name()?);
            if !self.eat(",") || self.token() == ")" {
                break;
            }
        }
        self.need(")")?;
        Ok(types)
    }
    fn params(&mut self, c: &mut Contract, owner: &str) -> Result<Vec<(String, Type)>> {
        let mut items = vec![];
        self.need("(")?;
        if !self.eat(")") {
            loop {
                let at = self.at();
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
    fn binding_type(&mut self) -> Result<Option<Type>> {
        self.eat(":").then(|| self.type_name()).transpose()
    }
    fn test_steps(&mut self, asserted: &mut bool, depth: u8, property: bool) -> Result<Vec<Expr>> {
        let mut checks = vec![];
        let mut prefix = depth == 0;
        while !self.eat("}") {
            let at = self.at();
            prefix &= self.token() == "assume";
            if self.eat("for") {
                if depth > 0 {
                    return Err((at, "nested test loops are not supported".into()));
                }
                let index = self.ident()?;
                self.need("in")?;
                let count = Box::new(self.expr(0)?);
                self.need("{")?;
                let body = self.test_steps(asserted, depth + 1, property)?;
                checks.push(Expr::new(at, ExprKind::For { index, count, body }));
                continue;
            }
            let kind = if self.eat("let") {
                let name = self.ident()?;
                let annotation = self.binding_type()?.map(Box::new);
                self.need("=")?;
                ExprKind::TestLet {
                    name,
                    annotation,
                    value: Box::new(self.test_value()?),
                }
            } else if self.eat("assume") {
                if !property {
                    return Err((at, "assume requires test parameters".into()));
                }
                if !prefix {
                    return Err((at, "put assumptions first in a parameterized test".into()));
                }
                ExprKind::Assume(Box::new(self.test_value()?))
            } else if self.token() == "_" && self.tokens[self.pos + 1].0 == "=" {
                self.pos += 2;
                ExprKind::Discard(Box::new(self.test_value()?))
            } else if self.eat("assert") {
                *asserted = true;
                ExprKind::Assert(Box::new(self.test_value()?))
            } else {
                let value = self.test_value()?;
                if !matches!(
                    value.kind,
                    ExprKind::MockAuth
                        | ExprKind::DenyAuth
                        | ExprKind::Setup { .. }
                        | ExprKind::MockCall { .. }
                        | ExprKind::Call { .. }
                        | ExprKind::NamespacedCall { .. }
                        | ExprKind::InterfaceCall {
                            try_call: false,
                            ..
                        }
                ) {
                    return Err((at, "unused test expression; use assert or `_ =`".into()));
                }
                ExprKind::Do(Box::new(value))
            };
            checks.push(Expr::new(at, kind));
            self.terminate()?;
        }
        Ok(checks)
    }
    fn block(&mut self, depth: usize) -> Result<Vec<Stmt>> {
        if depth > 32 {
            return Err((self.at(), "statement nesting too deep".into()));
        }
        self.need("{")?;
        let mut body = vec![];
        while !self.eat("}") {
            body.push(if self.eat("if") {
                self.conditional(depth)?
            } else {
                let at = self.at();
                Stmt {
                    at,
                    kind: self.statement(at)?,
                }
            });
            self.terminate()?;
        }
        Ok(body)
    }
    fn conditional(&mut self, depth: usize) -> Result<Stmt> {
        let at = self.at();
        let condition = self.expr(0)?;
        let then_body = self.block(depth + 1)?;
        let else_body = if !self.eat("else") {
            None
        } else if self.eat("if") {
            Some(vec![self.conditional(depth + 1)?])
        } else {
            Some(self.block(depth + 1)?)
        };
        Ok(Stmt {
            at,
            kind: StmtKind::If {
                condition,
                then_body,
                else_body,
            },
        })
    }
    fn failure_target(&mut self) -> Result<String> {
        if self.token().starts_with('"') {
            let msg = expressions::string_literal(self.token(), self.at())?;
            self.pos += 1;
            Ok(format!("\"{msg}\""))
        } else if self.tokens.get(self.pos + 1).is_some_and(|t| t.0 == ".") {
            let name = self.ident()?;
            self.need(".")?;
            Ok(format!("{name}.{}", self.error_case()?))
        } else {
            self.error_case()
        }
    }
    fn statement(&mut self, at: usize) -> Result<StmtKind> {
        use StmtKind::*;
        if self.token() == "authorize" && self.tokens[self.pos + 1].0 == "call" {
            self.pos += 1;
            let call = self.expr(0)?;
            let ExprKind::InterfaceCall {
                try_call: false,
                method,
                target,
                args,
            } = call.kind
            else {
                return Err((at, "expected a typed subcall".into()));
            };
            return Ok(Do(Expr::new(
                at,
                ExprKind::Authorize {
                    method,
                    target,
                    args,
                },
            )));
        }
        if self.token() == "upgrade" && self.tokens[self.pos + 1].0 != "(" {
            self.pos += 1;
            return Ok(Do(Expr::new(
                at,
                ExprKind::Upgrade(Box::new(self.expr(0)?)),
            )));
        }
        if matches!(self.token(), "call" | "host" | "interop") {
            return Ok(Do(self.expr(0)?));
        }
        let op = self.ident()?;
        if self.eat(".") {
            let method = self.ident()?;
            return Ok(Do(Expr::new(
                at,
                ExprKind::ModuleCall {
                    module: op,
                    method,
                    args: self.args()?,
                },
            )));
        }
        Ok(match op.as_str() {
            "check" => {
                let condition = self.expr(0)?;
                self.need("else")?;
                Check {
                    condition,
                    error: self.failure_target()?,
                }
            }
            "emit" if self.token() != "(" => Emit {
                event: Some(self.ident()?),
                args: self.args()?,
            },
            "emit" => {
                self.need("(")?;
                self.need("topics")?;
                self.need(":")?;
                self.need("[")?;
                let mut args = vec![];
                if !self.eat("]") {
                    loop {
                        args.push(self.expr(0)?);
                        if self.list_end("]")? {
                            break;
                        }
                    }
                }
                if self.eat(",") && self.token() != ")" {
                    self.need("data")?;
                    self.need(":")?;
                    args.push(self.expr(0)?);
                    self.eat(",");
                } else {
                    args.push(Expr::new(
                        at,
                        ExprKind::Map {
                            entries: vec![],
                            annotation: Some(Box::new(Type::map(Type::Symbol, Type::Val))),
                        },
                    ));
                }
                self.need(")")?;
                Emit { event: None, args }
            }
            "delete" => Delete {
                target: self.ident()?,
                keys: self.indices()?,
            },
            "extend" => {
                let name = self.ident()?;
                let keys = self.indices()?;
                self.need("to")?;
                let target = self.expr(0)?;
                self.need("threshold")?;
                Extend {
                    target: name,
                    keys,
                    ttl: [target, self.expr(0)?],
                }
            }
            _ if self.token() == "(" && !matches!(op.as_str(), "return" | "auth" | "let") => {
                Do(Expr::new(
                    at,
                    ExprKind::Call {
                        name: op,
                        scope: CallScope::Local,
                        args: self.args()?,
                    },
                ))
            }
            "auth" => {
                let principal = self.expr(0)?;
                let scope = self.eat("for").then(|| self.args()).transpose()?;
                Auth { principal, scope }
            }
            "let" => {
                let name = self.ident()?;
                let annotation = self.binding_type()?;
                self.need("=")?;
                Let {
                    name,
                    annotation,
                    value: self.expr(0)?,
                }
            }
            "return" => Return(self.expr(0)?),
            "_" => {
                self.need("=")?;
                Discard(self.expr(0)?)
            }
            "write" => {
                let name = self.ident()?;
                let keys = self.indices()?;
                self.need("=")?;
                Write {
                    target: name,
                    keys,
                    value: self.expr(0)?,
                }
            }
            _ => {
                return Err((
                    at,
                    "expected statement; use `write slot = value` for storage".into(),
                ));
            }
        })
    }
}
