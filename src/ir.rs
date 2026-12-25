//! Source-located, structured contract IR. No WASM or host ABI details.
use crate::{Result, syntax::*};
use std::collections::{BTreeMap as Map, BTreeSet as Set};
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
            Op::Deploy => "deploy",
            _ => name,
        };
        Some(match signatures::signature(op) {
            Some((args, result, _)) => {
                let args = args
                    .iter()
                    .map(|t| types::source_name(t))
                    .collect::<Vec<_>>();
                format!(
                    "{name}({}) → {}",
                    args.join(", "),
                    types::source_name(result)
                )
            }
            None => name.to_owned(),
        })
    })
}
mod local;
pub(crate) use local::infer as infer_local;
mod types;
use types::valid_type;
pub use types::{Shape, Type};
pub use types::{
    builtin_type, byte_length, element, integer, map_types, option_inner, tuple_fields,
};
pub(crate) use types::{reserved, source_name};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kind {
    Builtin(Op),
    Call,
    TryCall,
    Value,
    Read,
    Default,
    Require,
    Fail,
    Checked,
    LocalCall,
    Construct,
    Field,
    Variant,
    Match,
    Branch,
    Compare,
    Logic,
}
#[derive(Debug, Clone)]
pub struct Info {
    pub ty: Type,
    pub kind: Kind,
}
impl Expr {
    pub fn kind(&self) -> Kind {
        self.info.as_ref().expect("checked expression").kind
    }
    pub fn ty(&self) -> &Type {
        &self.info.as_ref().expect("checked expression").ty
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
    locals: Map<String, Type>,
    effects: Set<Effect>,
    calls: Set<String>,
}
fn expect(t: &str, want: &str, at: usize) -> Result<()> {
    if t == want {
        Ok(())
    } else {
        Err((
            at,
            format!("expected {}, found {}", source_name(want), source_name(t)),
        ))
    }
}
fn mark(e: &mut Expr, kind: Kind, ty: impl Into<Type>) {
    e.info = Some(Info {
        kind,
        ty: ty.into(),
    })
}
impl Checker<'_> {
    fn error(&mut self, n: &str, at: usize) -> Result<()> {
        if n == "trap" || n.starts_with('"') {
            self.effects.insert(Effect::Trap(Trap::Explicit));
            return Ok(());
        }
        if self.c.errors.resolve(n).map_err(|msg| (at, msg))?.is_none() {
            return Err((at, format!("unknown error `{n}`")));
        }
        self.effects.insert(Effect::Fail(n.into()));
        Ok(())
    }
    fn args(&mut self, args: &mut [Expr], params: &[(String, String)], at: usize) -> Result<()> {
        if args.len() != params.len() {
            return Err((at, "wrong argument count".into()));
        }
        for (arg, (_, t)) in args.iter_mut().zip(params) {
            self.typed(arg, t)?
        }
        Ok(())
    }
    fn key(&mut self, name: &str, args: &mut [Expr], at: usize) -> Result<String> {
        let st = self
            .c
            .storage
            .get(name)
            .ok_or((at, format!("unknown storage `{name}`")))?;
        if st.indices.len() != args.len() {
            return Err((at, "storage key arity mismatch".into()));
        }
        for (arg, t) in args.iter_mut().zip(&st.indices) {
            self.typed(arg, t)?
        }
        Ok(st.ty.clone())
    }
    fn value(&mut self, e: &mut Expr) -> Result<Type> {
        let t = self.expr(e)?;
        if t == "void" {
            return Err((e.at, "void is not a value".into()));
        }
        Ok(t)
    }
    fn binding_conflicts(&self, n: &str) -> bool {
        reserved(n)
            || (!self.imported
                && (self.c.constants.contains_key(n) || self.c.storage.contains_key(n)))
    }
    fn typed(&mut self, e: &mut Expr, want: &str) -> Result<()> {
        if want == "Val" && e.op == "unit" {
            e.op = "@interop::void_val".into()
        }
        native::context(e, want);
        if let Some(error) = e.op.strip_prefix("fail:") {
            self.error(error, e.at)?;
            mark(e, Kind::Fail, want);
            return Ok(());
        }
        let t = self.expr(e)?;
        expect(&t, want, e.at)
    }
    // Lower a checked event to the same topics and payload as a raw emit.
    // The WASM backend and ABI encoder then share the exact same field order.
    fn event(&mut self, name: &str, args: &mut Vec<Expr>, at: usize) -> Result<()> {
        let event = self
            .c
            .events
            .get(name)
            .ok_or_else(|| (at, format!("unknown event `{name}`")))?;
        self.args(args, &event.fields, at)?;
        let mut data = args.split_off(event.topics);
        let mut prefix = Vec::new();
        for symbol in &event.prefix {
            let mut e = Expr {
                op: format!("'{symbol}'"),
                args: vec![],
                at,
                info: None,
            };
            mark(&mut e, Kind::Value, "Symbol");
            prefix.push(e);
        }
        args.splice(..0, prefix);
        let (op, kind, ty) = match event.format {
            EventFormat::Single => {
                if let Some(value) = data.pop() {
                    args.push(value);
                    return Ok(());
                }
                ("unit".into(), Kind::Builtin(Op::Unit), "Unit".into())
            }
            EventFormat::Map if data.is_empty() => (
                "empty-map:".into(),
                Kind::Builtin(Op::EmptyMap),
                "Map<Symbol,Val>".into(),
            ),
            EventFormat::Map => (
                format!("@$event_{name}"),
                Kind::Construct,
                format!("$event_{name}"),
            ),
            EventFormat::Vec if data.is_empty() => (
                "empty-vec:".into(),
                Kind::Builtin(Op::EmptyVec),
                "Vec<Val>".into(),
            ),
            EventFormat::Vec => {
                let fields = event.fields[event.topics..]
                    .iter()
                    .map(|(_, t)| t.as_str())
                    .collect::<Vec<_>>();
                (
                    "tuple:".into(),
                    Kind::Construct,
                    format!("Tuple<{}>", fields.join(",")),
                )
            }
        };
        let mut payload = Expr {
            op,
            args: data,
            at,
            info: None,
        };
        mark(&mut payload, kind, ty.as_str());
        args.push(payload);
        Ok(())
    }
    /// Check both arms for effects and errors. Only a return on every path
    /// makes the next statement unreachable.
    fn block(&mut self, body: &mut [Stmt], f: &Func) -> Result<bool> {
        let mut done = false;
        for stmt in body {
            if done {
                return Err((stmt.at, "unreachable statement".into()));
            }
            done = self.stmt(stmt, f)?;
        }
        Ok(done)
    }
    fn stmt(&mut self, s: &mut Stmt, f: &Func) -> Result<bool> {
        use StmtKind::*;
        let at = s.at;
        match &mut s.kind {
            If {
                condition,
                then_body,
                else_body,
            } => {
                self.typed(condition, "bool")?;
                let locals = self.locals.clone();
                let yes = self.block(then_body, f)?;
                let no = if let Some(otherwise) = else_body {
                    self.locals.clone_from(&locals);
                    self.block(otherwise, f)?
                } else {
                    false
                };
                self.locals = locals;
                return Ok(yes && no);
            }
            Let {
                name: n,
                annotation,
                value,
            } => {
                let t = if let Some(ty) = annotation {
                    if !valid_type(self.c, ty) {
                        return Err((at, format!("invalid binding type {}", source_name(ty))));
                    }
                    self.typed(value, ty)?;
                    Type::from(ty.as_str())
                } else {
                    self.expr(value)?
                };
                if t.as_str() == "void" {
                    return Err((at, "cannot bind void; use a statement".into()));
                }
                if self.binding_conflicts(n) || self.locals.insert(n.clone(), t).is_some() {
                    return Err((at, "duplicate binding".into()));
                }
            }
            Discard(value) => {
                self.expr(value)?;
            }
            Do(value) => self.typed(value, "void")?,
            Return(value) => {
                if f.name == "__constructor" {
                    return Err((at, "constructors cannot return early".into()));
                }
                self.typed(value, &f.output)?;
                return Ok(true);
            }
            Write { name, keys, value } => {
                let t = self.key(name, keys, at)?;
                self.typed(value, &t)?;
                self.effects.insert(Effect::Write(name.clone()));
            }
            Delete { name, keys } => {
                self.key(name, keys, at)?;
                self.effects.insert(Effect::Delete(name.clone()));
            }
            Extend { name, keys, ttl } => {
                let effect = if name == "instance" && keys.is_empty() {
                    Effect::ExtendInstance
                } else {
                    self.key(name, keys, at)?;
                    if self.c.storage[name].class == 2 {
                        return Err((at, "use extend instance".into()));
                    }
                    Effect::Extend(name.clone())
                };
                for arg in ttl {
                    self.typed(arg, "u32")?
                }
                self.effects.insert(effect);
            }
            Emit { event, args } => {
                if let Some(name) = event {
                    self.event(name, args, at)?;
                } else {
                    for arg in args {
                        self.value(arg)?;
                    }
                }
                self.effects.insert(Effect::Emit);
            }
            Check { condition, error } => {
                self.typed(condition, "bool")?;
                self.error(error, at)?;
            }
            Auth { principal, scope } => {
                self.typed(principal, "Address")?;
                for arg in scope.iter_mut().flatten() {
                    self.value(arg)?;
                    let literal = expressions::signed_literal(&arg.op)
                        || matches!(arg.op.as_str(), "true" | "false")
                        || arg.op.starts_with(['\'', '"']);
                    if arg.kind() != Kind::Value
                        || !(f.params.iter().any(|(n, _)| n == &arg.op) || literal)
                    {
                        return Err((arg.at, "scope requires parameters or literals".into()));
                    }
                }
                self.effects.insert(Effect::Auth(if scope.is_some() {
                    Scope::Scoped
                } else {
                    Scope::Full
                }));
            }
        }
        Ok(false)
    }
}

pub fn check(mut c: Contract) -> Result<Typed> {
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
        checker.expr(&mut Expr {
            op: value.clone(),
            args: vec![],
            at: 0,
            info: None,
        })?;
    }
    if c.enums.contains_key("Outcome")
        || c.records.contains_key("Outcome")
        || c.schemas.contains_key("Outcome")
    {
        return Err((0, "reserved type Outcome".into()));
    }
    if !c.interfaces.is_empty() {
        c.enums.insert(
            "Outcome".into(),
            ["Ok", "ContractError", "InvokeError", "DecodeError"]
                .map(String::from)
                .into(),
        );
    }
    for (name, event) in &c.events {
        if c.records.contains_key(name)
            || c.enums.contains_key(name)
            || c.schemas.contains_key(name)
            || name == "Error"
            || event.fields.iter().any(|(_, ty)| !valid_type(&c, ty))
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
    let valid = |t: &str| valid_type(&c, t);
    for schema in c.schemas.values() {
        if schema.types().iter().any(|t| !valid(t)) {
            return Err((0, "invalid ABI schema field type".into()));
        }
    }
    let mut graph = Map::new();
    for (n, st) in &c.storage {
        if reserved(n)
            || !valid(&st.ty)
            || st.indices.iter().any(|t| !valid(t))
            || !valid_storage_key(&st.key)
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
            || f.output != "void" && !valid(&f.output)
        {
            return Err((f.at, "invalid interface signature".into()));
        }
    }
    let mut bodies = vec![];
    for f in &c.functions {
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
                || f.params[0].1 != "Bytes32"
                || !(f.params[2].1 == "Vec<Val>"
                    || c.has_auth_context && f.params[2].1 == "Vec<Context>")
                || !(f.output == "void" || f.output == "Unit" && f.throws.is_some()))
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
        }) || f.output != "void" && !valid(&f.output)
        {
            return Err((f.at, "invalid signature or shadowed storage".into()));
        }
        let mut checker = Checker {
            c: &c,
            imported: f.imported,
            locals: f
                .params
                .iter()
                .map(|(n, t)| (n.clone(), Type::from(t.as_str())))
                .collect(),
            effects: Set::new(),
            calls: Set::new(),
        };
        let mut body = f.body.clone();
        if !checker.block(&mut body, f)? && f.output != "void" {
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
    c.functions.retain(|f| reachable.contains(&f.name));
    effects.retain(|name, _| reachable.contains(name));
    Ok(Typed {
        spec: crate::spec::check(&c)?,
        contract: c,
        effects,
    })
}
