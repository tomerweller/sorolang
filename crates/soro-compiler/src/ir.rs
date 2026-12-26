//! Source-located, structured contract IR. No WASM or host ABI details.
use crate::{
    Result,
    syntax::{self, *},
};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
use std::sync::Arc;
mod effects;
pub use effects::Effect;
use effects::{Environment, Scope, Trap};
mod expressions;
mod native;
pub(crate) use expressions::integer_literal;
pub(crate) use native::context;
mod signatures;
pub use signatures::Builtin as Op;

/// Source names and fixed type signatures. Generic operations have no single fixed signature.
pub fn builtin_signatures() -> impl Iterator<Item = String> {
    Op::ALL.iter().filter_map(|&(name, op)| {
        let name = name.strip_prefix('@')?;
        let name = match op {
            Op::Decode => "value as T",
            Op::Fixed => "data as Bytes32",
            _ => name,
        };
        Some(match signatures::signature(op) {
            Some((args, result, _)) => {
                let args = args.iter().map(Type::to_string).collect::<Vec<_>>();
                format!("{name}({}) → {result}", args.join(", "))
            }
            None => name.to_owned(),
        })
    })
}
mod local;
pub(crate) use local::infer as infer_local;
mod types;
pub use types::Type;
pub(crate) use types::reserved;

// Recoverable calls to void methods expose this enum in the contract ABI.
pub(crate) const OUTCOME: &str = "Outcome";

pub const OUTCOMES: [&str; 4] = ["Ok", "ContractError", "InvokeError", "DecodeError"];
mod body;
pub use body::{
    Arithmetic, Comparison, Expr, Failure, FuncId, Kind, Label, Literal, LocalId, Logic, Method,
    Stmt, StorageRef,
};

#[derive(Clone)]
pub struct Func {
    pub name: String,
    pub public: bool,
    pub view: bool,
    pub imported: bool,
    pub params: Vec<(String, Type)>,
    pub output: Type,
    pub throws: Option<Throws>,
    pub tuple_success: bool,
    pub body: Vec<Stmt>,
    pub at: usize,
}
impl Func {
    pub fn expressions(&self) -> impl Iterator<Item = &Expr> {
        statements(&self.body).flat_map(Stmt::expressions)
    }

    fn signature(f: syntax::Func) -> Self {
        Self {
            name: f.name,
            public: f.public,
            view: f.view,
            imported: f.imported,
            params: f.params,
            output: f.output,
            throws: f.throws,
            tuple_success: f.tuple_success,
            at: f.at,
            body: vec![],
        }
    }
}

#[derive(Clone)]
pub struct Guard {
    pub method: FuncId,
    pub predicate: FuncId,
    pub negated: bool,
    pub error: Failure,
}

#[derive(Clone)]
pub struct Contract {
    pub sdk_linker: bool,
    pub boundaries: Map<String, Vec<(String, Option<Guard>)>>,
    pub spec: Option<Spec>,
    pub exports_sep41: bool,
    pub constants: Map<String, String>,
    pub name: String,
    pub docs: Map<String, Doc>,
    pub public_types: Set<String>,
    pub local_records: Set<String>,
    pub error_groups: Map<String, Vec<String>>,
    pub events: Map<String, Event>,
    pub has_auth_context: bool,
    pub functions: Vec<Func>,
    pub interfaces: Map<String, Func>,
    pub storage: Map<String, Arc<Storage>>,
    pub records: Map<String, Vec<(String, Type)>>,
    pub enums: Map<String, Vec<String>>,
    pub schemas: Map<String, Schema>,
    pub errors: Errors,
}
impl Contract {
    // Move the declarations first so every body sees all the signatures,
    // including forward references. Keep parser-only state out of the IR.
    fn declarations(c: syntax::Contract) -> (Self, Vec<Vec<syntax::Stmt>>) {
        let (functions, bodies) = c
            .functions
            .into_iter()
            .map(|mut f| {
                let body = std::mem::take(&mut f.body);
                (Func::signature(f), body)
            })
            .unzip();
        let interfaces = c
            .interfaces
            .into_iter()
            .map(|(n, f)| (n, Func::signature(f)))
            .collect();
        let storage = c
            .storage
            .into_iter()
            .map(|(n, slot)| (n, Arc::new(slot)))
            .collect();
        (
            Self {
                functions,
                interfaces,
                storage,
                sdk_linker: c.sdk_linker,
                boundaries: Map::new(),
                spec: c.spec,
                exports_sep41: c.exports_sep41,
                constants: c.constants,
                name: c.name,
                docs: c.docs,
                public_types: c.public_types,
                local_records: c.local_records,
                error_groups: c.error_groups,
                events: c.events,
                has_auth_context: c.has_auth_context,
                records: c.records,
                enums: c.enums,
                schemas: c.schemas,
                errors: c.errors,
            },
            bodies,
        )
    }
    pub fn doc(&self, key: &str) -> Doc {
        self.docs.get(key).cloned().unwrap_or_default()
    }
    pub(crate) fn record(&self, ty: &Type) -> Option<&[(String, Type)]> {
        self.records.get(ty.name()?).map(Vec::as_slice)
    }
    pub(crate) fn schema(&self, ty: &Type) -> Option<&Schema> {
        self.schemas.get(ty.name()?)
    }
    fn is_local(&self, ty: &Type) -> bool {
        ty.name()
            .is_some_and(|name| self.local_records.contains(name))
    }
    pub fn variants(&self, ty: &Type) -> Option<Vec<Label>> {
        if matches!(ty, Type::Optional(_)) {
            return Some(vec![Label::Some, Label::None]);
        }
        let name = ty.name()?;
        Some(match self.schemas.get(name) {
            Some(Schema::Numeric(cases)) => cases
                .iter()
                .map(|(n, v)| Label::Numeric(n.clone(), *v))
                .collect(),
            Some(Schema::Union(cases)) => cases
                .iter()
                .map(|(n, fields)| Label::Union(n.clone(), fields.clone()))
                .collect(),
            _ => self
                .enums
                .get(name)?
                .iter()
                .enumerate()
                .map(|(i, n)| Label::Enum(n.clone(), i))
                .collect(),
        })
    }
}
pub struct Typed {
    pub contract: Contract,
    pub spec: crate::spec::Checked,
    pub effects: Map<String, Set<Effect>>,
}
impl Typed {
    // Stable report order, independent of enum declaration order. Sort on
    // checked names before the audit substitutes module-qualified paths.
    pub fn sorted_effects(&self, name: &str) -> Vec<&Effect> {
        let mut effects: Vec<_> = self.effects[name].iter().collect();
        effects.sort_unstable_by_key(|effect| effect.label());
        effects
    }

    pub fn report(&self) -> String {
        let mut out = String::new();
        for name in self.effects.keys() {
            let labels = self
                .sorted_effects(name)
                .into_iter()
                .map(|effect| match effect.label() {
                    (kind, Some(value)) => format!("{kind}:{value}"),
                    (kind, None) => kind.to_owned(),
                })
                .collect::<Vec<_>>();
            out += &format!("{name}: {}\n", labels.join(", "));
        }
        out
    }
}
struct Checker<'a> {
    c: &'a Contract,
    imported: bool,
    locals: Map<String, (LocalId, Type)>,
    effects: Set<Effect>,
    calls: Set<String>,
}
fn expect(t: &Type, want: &Type, at: usize) -> Result<()> {
    if t == want {
        Ok(())
    } else {
        Err((at, format!("expected {want}, found {t}")))
    }
}
impl Checker<'_> {
    fn error(&mut self, n: &str, at: usize) -> Result<Failure> {
        if n == "trap" || n.starts_with('"') {
            self.effects.insert(Effect::Trap(Trap::Explicit));
            return Ok(if n == "trap" {
                Failure::Trap
            } else {
                Failure::Message(n[1..n.len() - 1].into())
            });
        }
        let Some((_, &code)) = self.c.errors.resolve(n).map_err(|msg| (at, msg))? else {
            return Err((at, format!("unknown error `{n}`")));
        };
        self.effects.insert(Effect::Fail(n.into()));
        Ok(Failure::Contract {
            name: n.into(),
            code,
        })
    }
    fn args(
        &mut self,
        args: &mut [syntax::Expr],
        params: &[(String, Type)],
        at: usize,
    ) -> Result<Vec<Expr>> {
        if args.len() != params.len() {
            return Err((at, "wrong argument count".into()));
        }
        args.iter_mut()
            .zip(params)
            .map(|(arg, (_, t))| self.typed(arg, t))
            .collect()
    }
    fn key(
        &mut self,
        name: &str,
        args: &mut [syntax::Expr],
        at: usize,
    ) -> Result<(Arc<Storage>, Vec<Expr>)> {
        let st = self
            .c
            .storage
            .get(name)
            .ok_or((at, format!("unknown storage `{name}`")))?;
        if st.indices.len() != args.len() {
            return Err((at, "storage key arity mismatch".into()));
        }
        let keys = args
            .iter_mut()
            .zip(&st.indices)
            .map(|(arg, t)| self.typed(arg, t))
            .collect::<Result<_>>()?;
        Ok((st.clone(), keys))
    }
    fn read(&mut self, target: &mut syntax::Expr, at: usize) -> Result<Expr> {
        let name = target.op.trim_start_matches('#').to_owned();
        let (slot, keys) = self.key(&name, &mut target.args, at)?;
        self.effects.insert(Effect::Read(name.clone()));
        let ty = slot.ty.clone().optional();
        Ok(Expr::new(target.at, Kind::Read { name, slot }, ty, keys))
    }
    fn value(&mut self, e: &mut syntax::Expr) -> Result<Expr> {
        let value = self.expr(e)?;
        if value.ty == Type::Void {
            return Err((e.at, "void is not a value".into()));
        }
        Ok(value)
    }
    fn bind(&mut self, name: &str, ty: Type, at: usize) -> Result<LocalId> {
        let id = LocalId(self.locals.len());
        if self.binding_conflicts(name) || self.locals.insert(name.into(), (id, ty)).is_some() {
            return Err((at, "duplicate binding".into()));
        }
        Ok(id)
    }
    fn binding_conflicts(&self, n: &str) -> bool {
        reserved(n)
            || (!self.imported
                && (self.c.constants.contains_key(n) || self.c.storage.contains_key(n)))
    }
    fn typed(&mut self, e: &mut syntax::Expr, want: &Type) -> Result<Expr> {
        if *want == Type::Val && e.op == "unit" {
            e.op = "@interop::void_val".into()
        }
        native::context(e, want, false);
        if let Some(error) = e.op.strip_prefix("fail:") {
            return Ok(Expr::new(
                e.at,
                Kind::Fail(self.error(error, e.at)?),
                want.clone(),
                vec![],
            ));
        }
        let value = self.expr(e)?;
        expect(&value.ty, want, e.at)?;
        Ok(value)
    }
    // Lower a checked event to the same topics and payload as a raw emit.
    // The WASM backend and ABI encoder then share the exact same field order.
    fn event(&mut self, name: &str, fields: &mut [syntax::Expr], at: usize) -> Result<Vec<Expr>> {
        let event = self
            .c
            .events
            .get(name)
            .ok_or_else(|| (at, format!("unknown event `{name}`")))?;
        let mut args = self.args(fields, &event.fields, at)?;
        let mut data = args.split_off(event.topics);
        args.splice(
            ..0,
            event.prefix.iter().map(|symbol| {
                Expr::new(
                    at,
                    Kind::Literal(Literal::Symbol(symbol.clone())),
                    Type::Symbol,
                    vec![],
                )
            }),
        );
        let (kind, ty) = match event.format {
            EventFormat::Single => {
                if let Some(value) = data.pop() {
                    args.push(value);
                    return Ok(args);
                }
                (Kind::Builtin(Op::Unit), Type::Unit)
            }
            EventFormat::Map if data.is_empty() => (
                Kind::Builtin(Op::EmptyMap),
                Type::map(Type::Symbol, Type::Val),
            ),
            EventFormat::Map => (Kind::Construct, Type::Named(format!("$event_{name}"))),
            EventFormat::Vec if data.is_empty() => {
                (Kind::Builtin(Op::EmptyVec), Type::Val.vector())
            }
            EventFormat::Vec => {
                let fields = event.fields[event.topics..]
                    .iter()
                    .map(|(_, t)| t.clone())
                    .collect::<Vec<_>>();
                (Kind::Construct, Type::Tuple(fields))
            }
        };
        args.push(Expr::new(at, kind, ty, data));
        Ok(args)
    }
    /// Check both arms for effects and errors. Only a return on every path
    /// makes the next statement unreachable.
    fn block(&mut self, body: Vec<syntax::Stmt>, f: &Func) -> Result<(Vec<Stmt>, bool)> {
        let mut checked = Vec::with_capacity(body.len());
        let mut done = false;
        for stmt in body {
            if done {
                return Err((stmt.at, "unreachable statement".into()));
            }
            let (stmt, returns) = self.stmt(stmt, f)?;
            checked.push(stmt);
            done = returns;
        }
        Ok((checked, done))
    }
    fn stmt(&mut self, s: syntax::Stmt, f: &Func) -> Result<(Stmt, bool)> {
        use StmtKind::*;
        let at = s.at;
        let mut done = false;
        let kind = match s.kind {
            If {
                mut condition,
                then_body,
                else_body,
            } => {
                let condition = self.typed(&mut condition, &Type::Bool)?;
                let locals = self.locals.clone();
                let (then_body, yes) = self.block(then_body, f)?;
                let else_body = if let Some(otherwise) = else_body {
                    self.locals.clone_from(&locals);
                    let (other, no) = self.block(otherwise, f)?;
                    done = yes && no;
                    Some(other)
                } else {
                    None
                };
                self.locals = locals;
                If {
                    condition,
                    then_body,
                    else_body,
                }
            }
            Let {
                name,
                annotation,
                mut value,
            } => {
                let value = if let Some(ty) = &annotation {
                    if !ty.valid(self.c) {
                        return Err((at, format!("invalid binding type {ty}")));
                    }
                    self.typed(&mut value, ty)?
                } else {
                    self.expr(&mut value)?
                };
                if value.ty == Type::Void {
                    return Err((at, "cannot bind void; use a statement".into()));
                }
                self.bind(&name, value.ty.clone(), at)?;
                Let {
                    name,
                    annotation,
                    value,
                }
            }
            Discard(mut value) => Discard(self.expr(&mut value)?),
            Do(mut value) => Do(self.typed(&mut value, &Type::Void)?),
            Return(mut value) => {
                if f.name == "__constructor" {
                    return Err((at, "constructors cannot return early".into()));
                }
                done = true;
                Return(self.typed(&mut value, &f.output)?)
            }
            Write {
                target: name,
                mut keys,
                mut value,
            } => {
                let (slot, keys) = self.key(&name, &mut keys, at)?;
                let value = self.typed(&mut value, &slot.ty)?;
                self.effects.insert(Effect::Write(name.clone()));
                Write {
                    target: StorageRef { name, slot },
                    keys,
                    value,
                }
            }
            Delete {
                target: name,
                mut keys,
            } => {
                let (slot, keys) = self.key(&name, &mut keys, at)?;
                self.effects.insert(Effect::Delete(name.clone()));
                Delete {
                    target: StorageRef { name, slot },
                    keys,
                }
            }
            Extend {
                target: name,
                mut keys,
                mut ttl,
            } => {
                let (target, keys) = if name == "instance" && keys.is_empty() {
                    self.effects.insert(Effect::ExtendInstance);
                    (None, vec![])
                } else {
                    let (slot, keys) = self.key(&name, &mut keys, at)?;
                    if slot.class == StorageClass::Instance {
                        return Err((at, "use extend instance".into()));
                    }
                    self.effects.insert(Effect::Extend(name.clone()));
                    (Some(StorageRef { name, slot }), keys)
                };
                let ttl = [
                    self.typed(&mut ttl[0], &Type::U32)?,
                    self.typed(&mut ttl[1], &Type::U32)?,
                ];
                Extend { target, keys, ttl }
            }
            Emit { event, mut args } => {
                let args = if let Some(name) = &event {
                    self.event(name, &mut args, at)?
                } else {
                    args.iter_mut()
                        .map(|arg| self.value(arg))
                        .collect::<Result<_>>()?
                };
                self.effects.insert(Effect::Emit);
                Emit { event, args }
            }
            Check {
                mut condition,
                error,
            } => {
                let condition = self.typed(&mut condition, &Type::Bool)?;
                let error = self.error(&error, at)?;
                Check { condition, error }
            }
            Auth {
                mut principal,
                scope,
            } => {
                let principal = self.typed(&mut principal, &Type::Address)?;
                let scope = if let Some(scope) = scope {
                    let mut args = Vec::with_capacity(scope.len());
                    for mut arg in scope {
                        let arg = self.value(&mut arg)?;
                        if !matches!(arg.kind, Kind::Literal(_))
                            && !matches!(arg.kind, Kind::Local(id) if id.0 < f.params.len())
                        {
                            return Err((arg.at, "scope requires parameters or literals".into()));
                        }
                        args.push(arg);
                    }
                    Some(args)
                } else {
                    None
                };
                self.effects.insert(Effect::Auth(if scope.is_some() {
                    Scope::Scoped
                } else {
                    Scope::Full
                }));
                Auth { principal, scope }
            }
        };
        Ok((Stmt { at, kind }, done))
    }
}

pub fn check(mut source: syntax::Contract) -> Result<Typed> {
    let mut boundaries = std::mem::take(&mut source.boundaries);
    let (mut c, source_bodies) = Contract::declarations(source);
    for (name, value) in &c.constants {
        if reserved(name) || c.storage.contains_key(name) {
            return Err((0, "invalid constant name".into()));
        }
        let mut checker = Checker {
            c: &c,
            imported: false,
            locals: Map::new(),
            effects: Set::new(),
            calls: Set::new(),
        };
        checker.expr(&mut syntax::Expr::node(0, value, vec![]))?;
    }
    if c.enums.contains_key(OUTCOME)
        || c.records.contains_key(OUTCOME)
        || c.schemas.contains_key(OUTCOME)
    {
        return Err((0, format!("reserved type {OUTCOME}")));
    }
    if !c.interfaces.is_empty() {
        c.enums
            .insert(OUTCOME.into(), OUTCOMES.map(String::from).into());
    }
    for (name, event) in &c.events {
        if c.records.contains_key(name)
            || c.enums.contains_key(name)
            || c.schemas.contains_key(name)
            || name == "Error"
            || event.fields.iter().any(|(_, ty)| !ty.valid(&c))
        {
            return Err((
                event.at,
                format!("invalid or conflicting event declaration `{name}`"),
            ));
        }
        if event.format == EventFormat::Map && event.fields.len() > event.topics {
            c.records.insert(
                format!("$event_{name}"),
                event.fields[event.topics..].to_vec(),
            );
        }
    }
    let valid = |t: &Type| t.valid(&c);
    for schema in c.schemas.values() {
        if schema.types().iter().any(|t| !valid(t)) {
            return Err((0, "invalid ABI schema field type".into()));
        }
    }
    let mut graph = Map::new();
    for (n, st) in &c.storage {
        if reserved(n) || !valid(&st.ty) || st.indices.iter().any(|t| !valid(t)) || !st.key.valid()
        {
            return Err((st.at, "invalid storage declaration".into()));
        }
    }
    for fields in c.records.values() {
        if fields.iter().any(|(_, t)| !valid(t)) {
            return Err((0, "unknown record field type".into()));
        }
    }
    for f in c.interfaces.values() {
        if f.params.len() > 32
            || f.params.iter().any(|(_, t)| !valid(t))
            || f.output != Type::Void && !valid(&f.output)
        {
            return Err((f.at, "invalid interface signature".into()));
        }
    }
    let mut bodies = vec![];
    for (f, source) in c.functions.iter().zip(source_bodies) {
        if c.sdk_linker && f.public && f.name == "_" {
            return Err((
                f.at,
                "linker marker conflicts with public function `_`".into(),
            ));
        }
        if f.params.len() > 32
            || f.name == "memory"
            || c.records.contains_key(&f.name)
            || c.schemas.contains_key(&f.name)
        {
            return Err((
                f.at,
                "function conflicts with ABI or exceeds 32 arguments".into(),
            ));
        }
        if f.name == "__check_auth"
            && (!f.public
                || f.params.len() != 3
                || f.params[0].1 != Type::Fixed(32)
                || !f.params[2].1.item().is_some_and(|t| {
                    *t == Type::Val || c.has_auth_context && t.name() == Some("Context")
                })
                || !(f.output == Type::Void || f.output == Type::Unit && f.throws.is_some()))
        {
            return Err((
                f.at,
                "invalid custom account authentication signature".into(),
            ));
        }
        // `auth` starts a statement, but is unambiguous as a parameter
        // in an expression. Preserve that name in imported SDK interfaces.
        if f.params.iter().any(|(n, t)| {
            (reserved(n) && n != "auth")
                || (!f.imported && (c.constants.contains_key(n) || c.storage.contains_key(n)))
                || !valid(t)
        }) || f.output != Type::Void && !valid(&f.output)
        {
            return Err((f.at, "invalid signature or shadowed storage".into()));
        }
        let mut checker = Checker {
            c: &c,
            imported: f.imported,
            locals: f
                .params
                .iter()
                .enumerate()
                .map(|(i, (n, t))| (n.clone(), (LocalId(i), t.clone())))
                .collect(),
            effects: Set::new(),
            calls: Set::new(),
        };
        let (body, done) = checker.block(source, f)?;
        if !done && f.output != Type::Void {
            return Err((f.at, "missing return".into()));
        }
        if f.view
            && c.functions
                .iter()
                .any(|g| !g.view && checker.calls.contains(&g.name))
        {
            return Err((f.at, "view cannot call a non-view function".into()));
        }
        graph.insert(f.name.clone(), (checker.effects, checker.calls));
        bodies.push(body);
    }
    // Check every declaration, but ship only entry points and their transitive
    // callees. The checked call graph includes fold callbacks and policy guards.
    let mut pending: Vec<_> = c
        .functions
        .iter()
        .filter(|f| f.public)
        .map(|f| f.name.clone())
        .collect();
    let mut reachable = Set::new();
    while let Some(name) = pending.pop() {
        if reachable.insert(name.clone()) {
            pending.extend(graph[&name].1.iter().cloned());
        }
    }
    let mut effects: Map<String, Set<Effect>> = Map::new();
    while !graph.is_empty() {
        let Some(name) = graph
            .iter()
            .find(|(_, (_, calls))| calls.iter().all(|n| effects.contains_key(n)))
            .map(|(n, _)| n.clone())
        else {
            return Err((
                0,
                format!(
                    "recursive call cycle involving {}",
                    graph.keys().cloned().collect::<Vec<_>>().join(", ")
                ),
            ));
        };
        let (mut all, calls) = graph.remove(&name).unwrap();
        for n in calls {
            all.extend(effects[&n].iter().cloned())
        }
        effects.insert(name, all);
    }
    for (f, body) in c.functions.iter_mut().zip(bodies) {
        if let Some(Throws::Group {
            name: group,
            panics,
        }) = &f.throws
        {
            let known = c.error_groups.contains_key(group);
            if !known {
                return Err((f.at, format!("unknown error group `{group}`")));
            }
            let mut extra = Map::new();
            for effect in &effects[&f.name] {
                let Effect::Fail(case) = effect else { continue };
                // Two SDK enums can share a case, but matching names alone
                // do not guarantee the same contract error on the wire.
                let short = case.rsplit('.').next().unwrap();
                let declared = c.errors.get(&format!("{group}.{short}"));
                if declared.is_none() || declared != c.errors.get(case) {
                    extra.insert(*c.errors.get(case).unwrap(), case);
                }
            }
            for case in panics {
                let Some(code) = c.errors.get(case) else {
                    return Err((f.at, format!("unknown panic case `{case}`")));
                };
                if extra.remove(code).is_none() {
                    return Err((f.at, format!("redundant or unused panic case `{case}`")));
                }
            }
            if let Some(case) = extra.values().next() {
                return Err((f.at, format!("error `{case}` is not in `{group}`")));
            }
        }
        if f.view && !effects[&f.name].iter().all(Effect::allowed_in_view) {
            return Err((f.at, "effect forbidden in view".into()));
        }
        f.body = body;
    }
    local::check(&c)?;
    c.retain_reachable(&reachable);
    // Expansion prepends checks in boundary order. Read the final, remapped
    // operands so proofs and execution always refer to the same predicate.
    for (i, f) in c.functions.iter().enumerate() {
        let Some(chain) = boundaries.remove(&f.name) else {
            continue;
        };
        let mut checks = f.body.iter();
        let mut rules = Vec::new();
        for (path, guarded) in chain {
            let guard = if guarded {
                let Some(Stmt {
                    kind: StmtKind::Check { condition, error },
                    ..
                }) = checks.next()
                else {
                    return Err((f.at, "missing policy check".into()));
                };
                let negated = condition.kind == Kind::Logic(Logic::Not);
                let pred = if negated {
                    &condition.args[0]
                } else {
                    condition
                };
                let Kind::LocalCall(predicate) = pred.kind else {
                    return Err((pred.at, "guard needs a zero-argument view predicate".into()));
                };
                Some(Guard {
                    method: FuncId(i),
                    predicate,
                    negated,
                    error: error.clone(),
                })
            } else {
                None
            };
            rules.push((path, guard));
        }
        c.boundaries.insert(f.name.clone(), rules);
    }
    // The audit also lists unreachable paths.
    for (name, chain) in boundaries {
        c.boundaries.insert(
            name,
            chain.into_iter().map(|(path, _)| (path, None)).collect(),
        );
    }
    effects.retain(|name, _| reachable.contains(name));
    Ok(Typed {
        spec: crate::spec::check(&c)?,
        contract: c,
        effects,
    })
}
