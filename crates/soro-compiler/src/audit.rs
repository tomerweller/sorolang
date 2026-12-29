//! The checked call graph supplies the conservative effect set. A separate,
//! bounded traversal explains individual sites; it never certifies authority.
use crate::{
    ir::{Arithmetic, Contract, Effect, Expr, Func, Kind, LocalId, Op, Stmt, Type, Typed},
    syntax::{Schema, StmtKind, StorageClass},
};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

// Keep knowledge about a value separate from its human-readable label.
#[derive(Clone, Copy, Default)]
struct Facts {
    number: Option<u32>,
    unknown: bool,
}
type Value = (String, Facts);
const MAX_LABEL: usize = 180;

fn unknown() -> Value {
    (
        "?".into(),
        Facts {
            unknown: true,
            number: None,
        },
    )
}

fn site(path: &str, keys: &[String]) -> String {
    if keys.is_empty() {
        path.into()
    } else {
        format!("{path}[{}]", keys.join(", "))
    }
}

fn footprint(ir: &Typed, f: &Func) -> String {
    let mut groups: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for effect in ir.sorted_effects(&f.name) {
        let (kind, value) = effect.label();
        let values = groups.entry(kind).or_default();
        if let Some(value) = value {
            values.push(match effect {
                Effect::Read(n) | Effect::Write(n) | Effect::Delete(n) | Effect::Extend(n) => {
                    &ir.contract.storage[n].path
                }
                _ => value,
            });
        }
    }
    let list = groups
        .into_iter()
        .map(|(k, v)| {
            if v.is_empty() {
                k.into()
            } else {
                format!("{k}({})", v.join(", "))
            }
        })
        .collect::<Vec<_>>();
    if list.is_empty() {
        "may {}".into()
    } else {
        format!("may {{ {} }}", list.join(", "))
    }
}

#[derive(Default, Clone)]
struct Context {
    vars: BTreeMap<LocalId, Value>,
    // Different index expressions may alias, so version the entire field.
    revisions: BTreeMap<String, usize>,
    match_depth: usize,
    auth: Vec<String>,
    invocation: BTreeSet<String>,
    checks: Vec<String>,
    loops: Vec<String>,
}
impl Context {
    fn stored(&self, field: &str, path: &str) -> String {
        match self.revisions.get(field) {
            Some(version) => format!("stored({path})@{version}"),
            None => format!("stored({path})"),
        }
    }

    // Only possible writes escape a conditional path. Auth and checks must
    // already hold on entry to be available after the branches rejoin.
    fn merge_writes(&mut self, branch: Self) {
        for (field, revision) in branch.revisions {
            let current = self.revisions.entry(field).or_default();
            *current = (*current).max(revision);
        }
    }

    fn authority(&self) -> String {
        if self.auth.is_empty() {
            "unknown (no preceding local auth established)".into()
        } else {
            self.auth.join(", ")
        }
    }
}

struct Review<'a> {
    ir: &'a Typed,
    entry: &'a Func,
    details: Vec<String>,
    findings: BTreeSet<String>,
    budget: usize,
    counts: BTreeMap<&'static str, BTreeMap<String, usize>>,
    sites: BTreeMap<String, usize>,
}

impl Review<'_> {
    fn count(&mut self, kind: &'static str, ctx: &Context) {
        let factor = ctx.loops.join(" * ");
        *self
            .counts
            .entry(kind)
            .or_default()
            .entry(factor)
            .or_default() += 1;
    }
    fn note(&mut self, line: String) {
        self.details.push(line.replace(['\r', '\n'], " "));
    }
    fn review(&mut self, rule: &str, msg: impl AsRef<str>) {
        self.findings.insert(format!("{rule}: {}", msg.as_ref()));
    }
    fn expr(&mut self, e: &Expr, ctx: &mut Context) -> Value {
        if self.budget == 0 {
            return unknown();
        }
        self.budget -= 1;
        if let Kind::Arm { label, bindings } = &e.kind {
            // Each arm receives its own context. Identify payloads by lexical
            // depth and position, independent of spelling or prior locals.
            let depth = ctx.match_depth;
            ctx.match_depth += 1;
            for (i, id) in bindings.iter().enumerate() {
                ctx.vars
                    .insert(*id, (format!("${depth}[{i}]"), Facts::default()));
            }
            let (body, facts) = self.expr(&e.args[0], ctx);
            return (format!("{}({body})", label.name()), facts);
        }
        if let Kind::Builtin(Op::Bind(id)) = e.kind {
            let value = self.expr(&e.args[0], ctx);
            ctx.vars.insert(id, value);
            let result = self.expr(&e.args[1], ctx);
            ctx.vars.remove(&id);
            return result;
        }
        if let Kind::Builtin(
            operation @ (Op::Fold | Op::Repeat | Op::RepeatWhile | Op::BufferedRange),
        ) = e.kind
        {
            let op = operation.label();
            let (n, facts) = self.expr(&e.args[0], ctx);
            self.expr(&e.args[1], ctx);
            let bound = if e.kind == Kind::Builtin(Op::Fold) {
                format!("len({n})")
            } else {
                n
            };
            self.note(format!("iterations <= {bound} per {op}"));
            let nested = !ctx.loops.is_empty();
            if facts.number.is_none() || nested {
                self.review(
                    "resource-growth",
                    format!("check work per iteration and nesting: {bound}"),
                );
            }
            // Even the first callback we inspect can follow a previous
            // iteration's write. Keep immutable values bound outside the loop.
            for cb in &e.args[2..] {
                let f = &self.ir.contract.functions[cb.callback().0];
                for effect in &self.ir.effects[&f.name] {
                    if let Effect::Write(field) | Effect::Delete(field) = effect {
                        *ctx.revisions.entry(field.clone()).or_default() += 1;
                    }
                }
            }
            for cb in &e.args[2..] {
                let mut inner = ctx.clone();
                inner.loops.push(bound.clone());
                self.expr(cb, &mut inner);
            }
            return unknown();
        }
        let mut args = vec![];
        let mut facts = vec![];
        let mut joined = None;
        for (index, arg) in e.args.iter().enumerate() {
            // Conditions, scrutinees and left operands always run. Visit
            // conditional sites without carrying their checks past the choice.
            let conditional = match e.kind {
                Kind::Branch | Kind::Logic(_) | Kind::Match => index > 0,
                Kind::Default | Kind::Builtin(Op::OrElse) => index == 1,
                Kind::Builtin(Op::LookupOr) => index == 2,
                _ => false,
            };
            let (label, info) = if conditional {
                let mut arm = ctx.clone();
                let value = self.expr(arg, &mut arm);
                joined.get_or_insert_with(|| ctx.clone()).merge_writes(arm);
                value
            } else {
                self.expr(arg, ctx)
            };
            args.push(label);
            facts.push(info);
        }
        if let Some(next) = joined {
            *ctx = next;
        }
        // Map keys are observable, including on records used in raw events.
        // Match each value to the same checked field as the WASM encoder.
        if e.kind == Kind::Construct
            && let Some(fields) = self.ir.contract.record(&e.ty)
        {
            for ((key, _), value) in fields.iter().zip(&mut args) {
                *value = format!("{key}: {value}");
            }
        }
        let joined = args.join(", ");
        let result = match e.kind {
            Kind::Local(id) => return ctx.vars.get(&id).cloned().unwrap_or_else(unknown),
            Kind::Literal(ref v) if e.ty.is_integer() && e.ty != Type::U32 => {
                format!("{v}{}", e.ty)
            }
            Kind::Literal(ref v) => v.to_string(),
            // Bound the quoted argument before allocating its hex encoding.
            Kind::Bytes(ref bytes) if bytes.len() > (MAX_LABEL - 2) / 2 => {
                return (
                    "hex(?)".into(),
                    Facts {
                        unknown: true,
                        number: None,
                    },
                );
            }
            Kind::Bytes(ref bytes) => format!("hex(\"{}\")", hex::encode(bytes)),
            Kind::Read { ref name, ref slot } => {
                self.count("reads", ctx);
                let path = site(&slot.path, &args);
                self.note(format!("read {path}"));
                ctx.stored(name, &path)
            }
            Kind::Project(index) => format!("get({joined}, {index})"),
            Kind::Field(index) => format!(
                "{}.{}",
                args[0],
                self.ir.contract.record(&e.args[0].ty).unwrap()[index].0
            ),
            Kind::Require(_) => args[0].clone(),
            Kind::Builtin(operation @ (Op::AuthorizeCalls | Op::DelegateAuth)) => {
                let op = operation.label();
                self.note(format!("{op}({joined})"));
                self.review(
                    "delegated-authority",
                    "review principal and authorized child calls",
                );
                "unit".into()
            }
            Kind::LocalCall(id) | Kind::Callback(id) => {
                let f = &self.ir.contract.functions[id.0];
                let mut local = ctx.clone();
                local.vars = (0..f.params.len())
                    .map(|i| {
                        (
                            LocalId(i),
                            args.get(i)
                                .map(|s| (s.clone(), facts[i]))
                                .unwrap_or_else(unknown),
                        )
                    })
                    .collect();
                let value = self.walk(f, &mut local);
                // A loop callback may run zero times.
                if matches!(e.kind, Kind::LocalCall(_)) {
                    ctx.revisions = local.revisions;
                    ctx.auth = local.auth;
                    ctx.invocation = local.invocation;
                    ctx.checks = local.checks;
                }
                return value;
            }
            Kind::Call(_) | Kind::TryCall(_) | Kind::Builtin(Op::Invoke) => {
                let op = match &e.kind {
                    Kind::Call(m) | Kind::TryCall(m) => &m.qualified,
                    _ => Op::Invoke.label(),
                };
                self.count("calls", ctx);
                let mode = if matches!(e.kind, Kind::TryCall(_)) {
                    "recover"
                } else {
                    "propagate"
                };
                let target = &args[0];
                let origin = if self.entry.params.iter().any(|(name, _)| name == target) {
                    "parameter"
                } else if target.starts_with("stored(") {
                    "storage"
                } else {
                    "unknown"
                };
                self.note(format!(
                    "call {op} target {target} ({origin}) args ({}) failure {mode}",
                    args[1..].join(", ")
                ));
                self.review(
                    "external-dependency",
                    format!("{op}: {origin} target, behavior unverified"),
                );
                if matches!(&e.kind, Kind::Call(m) | Kind::TryCall(m) if m.wire == "transfer_from")
                    && args
                        .get(2)
                        .is_some_and(|x| self.entry.params.iter().any(|(n, _)| n == x))
                {
                    self.review(
                        "delegated-source",
                        "check caller control of the debited address and spender allowance",
                    );
                }
                let call = format!("{mode} {op} {target} ({})", args[1..].join(", "));
                let digest = Sha256::digest(call.as_bytes());
                let hash = u64::from_be_bytes(digest[..8].try_into().unwrap());
                let seen = self.sites.entry(call).or_default();
                *seen += 1;
                let occurrence = *seen;
                if occurrence == 1 {
                    format!("external_result#{hash:016x}")
                } else {
                    format!("external_result#{hash:016x}:{occurrence}")
                }
            }
            Kind::Builtin(Op::Upgrade) => {
                self.note(format!("upgrade {joined} after {}", ctx.authority()));
                if !ctx.checks.is_empty() {
                    self.note(format!("preceding checks {}", ctx.checks.join(", ")))
                }
                if ctx.auth.is_empty() {
                    self.review(
                        "upgrade-authority",
                        "unknown; check governance or missing authorization",
                    )
                } else if !ctx.invocation.iter().any(|x| x.starts_with("stored(")) {
                    self.review(
                        "upgrade-authority",
                        "check principal provenance and hash scope",
                    );
                }
                "unit".into()
            }
            Kind::Builtin(Op::Deploy) => {
                self.note(format!("deploy ({joined}) after {}", ctx.authority()));
                self.review("deployment", "review code hash, salt and initialization");
                "deployed_address".into()
            }
            Kind::Checked(op) => {
                let op = op.token();
                if e.kind == Kind::Checked(Arithmetic::Mul)
                    && args.iter().any(|x| x.contains(" / "))
                {
                    self.review("rounding", "division before multiplication")
                }
                if e.kind == Kind::Checked(Arithmetic::Div) {
                    self.review("division", "check denominator, rounding and zero output")
                }
                format!("({} {op} {})", args[0], args[1])
            }
            Kind::Compare(op) => format!("({} {} {})", args[0], op.token(), args[1]),
            Kind::Builtin(Op::In) => format!("({} in {})", args[0], args[1]),
            Kind::Logic(op) => format!("{}({joined})", op.token()),
            Kind::Builtin(op) => format!("{}({joined})", op.label()),
            Kind::Fail(ref error) => format!("fail:{error}()"),
            Kind::Construct if matches!(e.ty, Type::Tuple(_)) => {
                format!("tuple:({joined})")
            }
            Kind::Construct => {
                let name = e.ty.name().unwrap();
                if let Some(event) = name.strip_prefix("$event_") {
                    // An event payload is only used at this emit site. Keep all
                    // keys even when the individually bounded values add up.
                    return (format!("{event}({joined})"), Facts::default());
                }
                format!("{name}({joined})")
            }
            Kind::Variant(ref label) => format!("{}.{}({joined})", e.ty, label.name()),
            Kind::Branch => format!("if:({joined})"),
            Kind::Match => format!("match:({joined})"),
            Kind::Default => format!("read-default:({joined})"),
            Kind::Arm { .. } => unreachable!(),
        };
        if result.len() > MAX_LABEL {
            unknown()
        } else {
            (
                result,
                Facts {
                    number: e.u32_literal(),
                    unknown: facts.iter().any(|f| f.unknown)
                        || matches!(
                            e.kind,
                            Kind::Call(_)
                                | Kind::TryCall(_)
                                | Kind::Builtin(Op::Invoke | Op::Deploy)
                        ),
                },
            )
        }
    }

    fn walk(&mut self, f: &Func, ctx: &mut Context) -> Value {
        let mut early = None;
        let result = self.block(&f.body, ctx, &mut early);
        if let Some(mut prefix) = early {
            // A caller sees writes from every possible return, but can
            // rely only on the checks before the first conditional return.
            prefix.merge_writes(std::mem::take(ctx));
            *ctx = prefix;
            unknown()
        } else {
            result.unwrap_or_else(|| ("unit".into(), Facts::default()))
        }
    }

    fn block(
        &mut self,
        body: &[Stmt],
        ctx: &mut Context,
        early: &mut Option<Context>,
    ) -> Option<Value> {
        use StmtKind::*;
        for s in body {
            if self.budget == 0 {
                return Some(unknown());
            }
            self.budget -= 1;
            let (a, facts): (Vec<_>, Vec<_>) = s.expressions().map(|e| self.expr(e, ctx)).unzip();
            match &s.kind {
                If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let mut next = ctx.clone();
                    let mut falls_through = else_body.is_none();
                    for body in std::iter::once(then_body).chain(else_body) {
                        let mut arm = ctx.clone();
                        let mut exits = None;
                        if self.block(body, &mut arm, &mut exits).is_some() {
                            exits.get_or_insert_with(|| ctx.clone()).merge_writes(arm);
                        } else {
                            falls_through = true;
                            next.merge_writes(arm);
                        }
                        if let Some(exit) = exits {
                            early.get_or_insert_with(|| ctx.clone()).merge_writes(exit);
                        }
                    }
                    if !falls_through {
                        return Some(unknown());
                    }
                    *ctx = next;
                }
                Let { .. } => {
                    ctx.vars
                        .insert(LocalId(ctx.vars.len()), (a[0].clone(), facts[0]));
                }
                Return(_) => return Some((a[0].clone(), facts[0])),
                Check { .. } => {
                    if ctx.checks.len() < 12 {
                        ctx.checks.push(a[0].clone());
                    }
                    if a[0].contains("stored(") && a[0].contains(" == ") {
                        self.note(format!("check {}", a[0]));
                    }
                }
                Auth { scope, .. } => {
                    let scope = if scope.is_some() {
                        let excluded = self
                            .entry
                            .params
                            .iter()
                            .map(|(p, _)| p)
                            .filter(|p| !a[1..].contains(p))
                            .cloned()
                            .collect::<Vec<_>>();
                        self.review(
                            "authorization-scope",
                            format!("{}: inputs not listed directly [{}]; check influence on protected effects", a[0],excluded.join(", ")),
                        );
                        format!("({})", a[1..].join(", "))
                    } else {
                        if !facts[0].unknown {
                            ctx.invocation.insert(a[0].clone());
                        }
                        "invocation".into()
                    };
                    let principal = format!("{} for {scope}", a[0]);
                    self.note(format!("auth {principal}"));
                    ctx.auth.push(principal);
                }
                Write { target, keys, .. } | Delete { target, keys } => {
                    let write = matches!(s.kind, Write { .. });
                    let action = if write { "write" } else { "delete" };
                    self.count(if write { "writes" } else { "deletes" }, ctx);
                    let keys = &a[..keys.len()];
                    let path = site(&target.slot.path, keys);
                    let init = self.entry.name == "__constructor";
                    let authority = if init {
                        "construction".into()
                    } else if !self.ir.effects[&self.entry.name]
                        .iter()
                        .any(|effect| matches!(effect, Effect::Auth(_)))
                    {
                        "no local auth".into()
                    } else {
                        ctx.authority()
                    };
                    self.note(format!("{action} {path} after {authority}"));
                    if !keys.is_empty() && write {
                        self.count(
                            if target.slot.class == StorageClass::Temporary {
                                "temporary_keys"
                            } else {
                                "persistent_keys"
                            },
                            ctx,
                        );
                    }
                    if !init && ctx.auth.is_empty() {
                        self.review(
                            "public-mutation",
                            format!("{path}: review permissionless or conditional access"),
                        );
                    }
                    if !init
                        && !keys.is_empty()
                        && keys
                            .iter()
                            .any(|k| self.entry.params.iter().any(|(p, _)| p == k))
                        && !keys.iter().any(|k| ctx.invocation.contains(k))
                    {
                        self.review(
                            "mapping-authority",
                            format!("{path}: check delegated or third-party access"),
                        );
                    }
                    let storage = &target.slot;
                    if !init
                        && storage.ty == Type::Address
                        && matches!(
                            storage.path.rsplit('.').next(),
                            Some("admin" | "owner" | "next_owner")
                        )
                    {
                        if facts[..keys.len()].iter().any(|f| f.unknown)
                            || !ctx.invocation.contains(&ctx.stored(&target.name, &path))
                        {
                            self.review(
                                "admin-authority",
                                format!("{path}: check outgoing authority or pending handover"),
                            );
                        }
                        if !write {
                            self.review(
                                "admin-removal",
                                format!("{path}: check recovery or intentional renunciation"),
                            );
                        } else if facts[keys.len()].unknown
                            || !ctx.invocation.contains(&a[keys.len()])
                        {
                            self.review(
                                "admin-acceptance",
                                format!("{path}: check incoming acceptance or two-step handover"),
                            );
                        }
                    }
                    *ctx.revisions.entry(target.name.clone()).or_default() += 1;
                }
                Extend { target, keys, .. } => {
                    let n = target.as_ref().map_or("instance", |t| t.slot.path.as_str());
                    let i = keys.len();
                    let path = site(n, &a[..i]);
                    self.note(format!(
                        "renew {path} threshold {} target {}",
                        a[i + 1],
                        a[i]
                    ));
                    match (facts[i + 1].number, facts[i].number) {
                        (Some(t), Some(u)) if t >= u => self.review("ineffective-ttl", path),
                        (Some(_), Some(_)) => (),
                        _ => {
                            self.review("dynamic-ttl", format!("{path}: check threshold < target"))
                        }
                    }
                }
                Emit { .. } => {
                    self.count("events", ctx);
                    self.note(format!("emit ({})", a.join(", ")))
                }
                Discard(value) if matches!(value.kind, Kind::TryCall(_)) => {
                    self.review("ignored-outcome", "recoverable call result discarded")
                }
                Do(_) | Discard(_) => (),
            }
        }
        None
    }
}

fn inspect<'a>(ir: &'a Typed, f: &'a Func) -> Review<'a> {
    let mut review = Review {
        ir,
        entry: f,
        details: vec![footprint(ir, f)],
        findings: BTreeSet::new(),
        budget: 32768,
        counts: BTreeMap::new(),
        sites: BTreeMap::new(),
    };
    let mut ctx = Context {
        vars: f
            .params
            .iter()
            .enumerate()
            .map(|(i, (name, _))| (LocalId(i), (name.clone(), Facts::default())))
            .collect(),
        ..Context::default()
    };
    review.walk(f, &mut ctx);
    if review.budget == 0 {
        review.note("partial_sites // traversal limit; remaining authority unknown".into());
        review.review("coverage", "site limit reached; inspect transitive effects");
    } else if review
        .details
        .iter()
        .any(|line| line.starts_with("iterations "))
    {
        for (kind, terms) in &review.counts {
            let sum = terms
                .iter()
                .map(|(k, n)| {
                    if k.is_empty() {
                        n.to_string()
                    } else {
                        format!("{n} * {k}")
                    }
                })
                .collect::<Vec<_>>()
                .join(" + ");
            review.details.push(format!("local {kind} <= {sum}"));
        }
    }
    let fx = &ir.effects[&f.name];
    let writes = fx
        .iter()
        .any(|x| matches!(x, Effect::Write(_) | Effect::Delete(_)));
    if writes && f.name != "__constructor" {
        if !fx.contains(&Effect::Emit) {
            review.review("storage-events", "no local event site")
        }
        if f.name.starts_with("init") {
            review.review(
                "public-initialization",
                "check first caller and repeatability",
            )
        }
    }
    if fx.contains(&Effect::Upgrade) {
        review.review(
            "Upgradeable",
            "review authority changes and migration compatibility",
        )
    }
    if matches!(f.name.as_str(), "pause" | "unpause") {
        review.review("Pausable", "check authority and guarded operations")
    }
    if matches!(
        f.name.as_str(),
        "set_admin" | "transfer_ownership" | "accept_ownership"
    ) {
        review.review("Ownable", "check outgoing authority and successor")
    }
    if ir.contract.exports_sep41
        && matches!(
            f.name.as_str(),
            "transfer" | "transfer_from" | "approve" | "burn" | "burn_from" | "mint"
        )
    {
        review.review(
            "Fungible",
            "check event topics and payload against accounting",
        );
        if f.name.ends_with("_from") {
            review.review(
                "delegated-spending",
                "check spender, live allowance and independent execution without owner",
            )
        }
    }
    review
}

fn type_list(types: &[Type]) -> String {
    types
        .iter()
        .map(Type::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn declaration(c: &Contract, name: &str) -> String {
    if let Some(fields) = c.records.get(name) {
        let fields = fields
            .iter()
            .map(|(field, ty)| format!("{field}: {ty}"))
            .collect::<Vec<_>>();
        return format!("struct {name} {{ {} }}", fields.join(", "));
    }
    match c.schemas.get(name) {
        Some(Schema::Tuple(types)) => format!("struct {name}({})", type_list(types)),
        Some(Schema::Union(cases)) => {
            let tags = cases
                .iter()
                .map(|(tag, types)| {
                    if types.is_empty() {
                        tag.clone()
                    } else {
                        format!("{tag}({})", type_list(types))
                    }
                })
                .collect::<Vec<_>>();
            format!("union {name} {{ {} }}", tags.join(", "))
        }
        Some(Schema::Numeric(cases)) => {
            let tags = cases
                .iter()
                .map(|(tag, value)| format!("{tag} = {value}"))
                .collect::<Vec<_>>();
            format!("enum {name}: u32 {{ {} }}", tags.join(", "))
        }
        None => format!("enum {name} {{ {} }}", c.enums[name].join(", ")),
    }
}

pub fn report(ir: &Typed, sources: &crate::diagnostic::SourceMap) -> (String, String) {
    let mut out = format!(
        "{} — static review, not proofs. Sites may be conditional; ? means unknown.\n",
        ir.contract.name
    );
    // Both lock checks compare the entire snapshot. Bump the header when
    // effect semantics change: an old body can match after a read disappears.
    let mut baseline = format!("// soro-audit-lock v4\naudit {} {{\n", ir.contract.name);
    for (key, chain) in &ir.contract.boundaries {
        for (path, rule) in chain {
            let status = if !ir.effects.contains_key(key) {
                "unreachable"
            } else if rule.is_some() {
                "guarded"
            } else {
                "always"
            };
            writeln!(out, "policy {path} {status}").unwrap();
            writeln!(baseline, "    policy {path} {status}").unwrap();
        }
    }
    let mut storage_types = vec![];
    for (n, st) in &ir.contract.storage {
        storage_types.extend(&st.indices);
        storage_types.push(&st.ty);
        let mut writers = vec![];
        let mut renewed = false;
        let write = Effect::Write(n.clone());
        let delete = Effect::Delete(n.clone());
        let renewal = if st.class == StorageClass::Instance {
            Effect::ExtendInstance
        } else {
            Effect::Extend(n.clone())
        };
        for f in ir.contract.functions.iter().filter(|f| f.public) {
            let fx = &ir.effects[&f.name];
            if fx.contains(&write) || fx.contains(&delete) {
                writers.push(f.name.as_str());
            }
            renewed |= fx.contains(&renewal);
        }
        let class = match st.class {
            StorageClass::Temporary => "temporary",
            StorageClass::Persistent => "persistent",
            StorageClass::Instance => "instance",
        };
        writeln!(
            baseline,
            "    {class} {}[{}]: {} key {:?}",
            st.path,
            type_list(&st.indices),
            st.ty,
            st.key.lock_name()
        )
        .unwrap();
        writeln!(
            out,
            "{class} {}: possible mutations [{}], renewal site {renewed}",
            st.path,
            writers.join(", ")
        )
        .unwrap();
        if st.class == StorageClass::Temporary && st.ty == Type::Address {
            writeln!(
                out,
                "  review temporary-authority: check behavior after expiry"
            )
            .unwrap();
        }
        if !renewed && st.class != StorageClass::Instance && !writers.is_empty() {
            writeln!(
                out,
                "  review lifetime: check external renewal, restoration or intended expiry"
            )
            .unwrap();
        }
    }
    for name in ir.contract.named_types(storage_types, true) {
        writeln!(baseline, "    {}", declaration(&ir.contract, name)).unwrap();
    }
    for name in ir.contract.exact_records() {
        if ir.contract.records.contains_key(name) {
            writeln!(baseline, "    exact {name}").unwrap();
        }
    }
    for f in ir.contract.functions.iter().filter(|f| f.public) {
        let review = inspect(ir, f);
        let view = if f.view { "view " } else { "" };
        writeln!(baseline, "\n    {view}{} {{", f.name).unwrap();
        writeln!(
            out,
            "\n{}",
            sources.format(f.at, &format!("entry {}", f.name))
        )
        .unwrap();
        for line in review.details {
            writeln!(out, "  {line}").unwrap();
            writeln!(baseline, "        {line}").unwrap();
        }
        writeln!(baseline, "    }}").unwrap();
        for finding in review.findings {
            writeln!(out, "  review {finding}").unwrap();
        }
    }
    baseline.push_str("}\n");
    (out, baseline)
}
