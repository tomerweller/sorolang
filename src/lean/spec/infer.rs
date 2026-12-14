//! Symbolically summarize a bounded straight-line fragment. Inference only
//! proposes statements: the execution rules must still prove them.
use super::*;
use crate::ir::integer;

#[derive(Clone)]
struct Value {
    term: Term,
    lean: String,
    text: String,
    origin: Origin,
}

#[derive(Clone, Default)]
enum Origin {
    #[default]
    Other,
    Nonnegative,
    Constant(bool),
    ZeroDefault(String),
    Increment(String, String, String, Option<bool>),
}

impl Value {
    fn new(lean: String, text: String) -> Self {
        Self {
            term: Term::Literal(text.clone()),
            lean,
            text,
            origin: Origin::Other,
        }
    }
}

type Env = BTreeMap<String, Value>;

#[derive(Default)]
struct Summary {
    runtime: BTreeMap<usize, Observation>,
    facts: Vec<(String, String)>,
    auth: Vec<String>,
    write: Option<String>,
    budget: usize,
    events: usize,
    event_topics: Vec<String>,
    external: bool,
    stored: Option<(usize, String, String, String)>,
    monotone: bool,
}

// Keep executable observations attached to the same facts as the proof
// statements. Never parse lock notation or evaluate a lock as input.
#[derive(Clone)]
pub(crate) enum Observation {
    Upgrade,
    TokenEvent(usize, usize, bool),
    Allowance(String),
    Predicate(Term),
    Fits(String, Term),
    Store(String, Vec<Term>, Term),
    Present(Term),
    Auth(Term, Option<Vec<(String, Term)>>),
    Events(usize),
    Unchanged(String, Option<Term>),
}

pub(crate) fn observations(ir: &Typed) -> BTreeMap<String, Vec<(String, Observation)>> {
    let c = &ir.contract;
    c.functions
        .iter()
        .filter(|f| f.public)
        .map(|f| {
            let mut checks = profiles::select(ir, f)
                .map(|p| p.observations)
                .unwrap_or_default();
            if let Some(summary) = summarize(c, f) {
                checks.extend(
                    summary
                        .runtime
                        .into_iter()
                        .map(|(i, check)| (format!("ensures {}", summary.facts[i].0), check)),
                );
            }
            (f.name.clone(), checks)
        })
        .collect()
}

// Only skip evaluated operands if the entire tree is locally effect-free.
// Checked arithmetic can trap, but these summaries concern successful calls.
fn skippable(e: &Expr) -> bool {
    e.info.as_ref().is_some_and(|info| {
        matches!(
            info.kind,
            Kind::Value
                | Kind::Builtin(B::SelfAddress | B::EmptyMap | B::EmptyVec)
                | Kind::Read
                | Kind::Construct
                | Kind::Field
                | Kind::Variant
                | Kind::Checked
                | Kind::Compare
                | Kind::Logic
                | Kind::Default
                | Kind::Require
        )
    }) && e.args.iter().all(skippable)
}

impl Summary {
    fn fact(&mut self, text: String, lean: String) {
        self.facts.push((text, lean));
    }

    fn expr(&mut self, c: &Contract, env: &Env, e: &Expr) -> Option<Value> {
        self.budget = self.budget.checked_sub(1)?;
        let op = e.op.as_str();
        let args = &e.args;
        let value = match e.kind() {
            Kind::Value if env.contains_key(op) => env[op].clone(),
            Kind::Value if integer(typ(e)) => {
                let n = op.trim_end_matches(typ(e));
                Value {
                    term: Term::Literal(n.into()),
                    lean: format!("({n} : Int)"),
                    text: n.into(),
                    origin: if n.starts_with('-') {
                        Origin::Other
                    } else {
                        Origin::Constant(n != "0")
                    },
                }
            }
            Kind::Value if matches!(op, "true" | "false") => Value::new(op.into(), op.into()),
            Kind::Logic if op == "!" => {
                let x = self.expr(c, env, &args[0])?;
                Value {
                    term: Term::Unary("!".into(), Box::new(x.term)),
                    ..Value::new(format!("(!{})", x.lean), format!("!{}", x.text))
                }
            }
            Kind::Require if self.write.is_none() && typ(e) == "Address" => {
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == 0 {
                    return None;
                }
                let (access, label, k) = self.location(c, env, field, &key.args)?;
                let term = Term::Read {
                    old: true,
                    name: field.into(),
                    getter: None,
                    keys: k.into_iter().map(|v| v.term).collect(),
                    default: None,
                };
                self.runtime
                    .insert(self.facts.len(), Observation::Present(term.clone()));
                self.fact(
                    format!("old(present({label}))"),
                    format!("({access}).isSome = true"),
                );
                Value {
                    term,
                    ..Value::new(format!("(({access}).getD \"\")"), format!("old({label})"))
                }
            }
            Kind::Default if self.write.is_none() => {
                // A present key skips the fallback. Only summarize a value
                // already in scope or a literal, never conditional effects or
                // preconditions (such as the range of checked arithmetic).
                if args[1].kind() != Kind::Value {
                    return None;
                }
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == 0 {
                    return None;
                }
                let (access, label, k) = self.location(c, env, field, &key.args)?;
                let d = self.expr(c, env, &args[1])?;
                Value {
                    term: Term::Read {
                        old: true,
                        name: field.into(),
                        getter: None,
                        keys: k.into_iter().map(|v| v.term).collect(),
                        default: Some(Box::new(d.term)),
                    },
                    lean: format!("(({access}).getD {})", d.lean),
                    text: format!("old(read_or({label}, {}))", d.text),
                    origin: if d.text == "0" {
                        Origin::ZeroDefault(access)
                    } else {
                        Origin::Other
                    },
                }
            }
            Kind::Checked | Kind::Compare
                if matches!(op, "+" | "-" | "*" | "<" | ">" | "<=" | ">=" | "==" | "!=") =>
            {
                let x = self.expr(c, env, &args[0])?;
                let y = self.expr(c, env, &args[1])?;
                let mut lean = format!("({} {op} {})", x.lean, y.lean);
                let text = format!("({} {op} {})", x.text, y.text);
                let term = Term::Binary(op.into(), Box::new(x.term), Box::new(y.term));
                if matches!(op, "<" | ">" | "<=" | ">=") {
                    lean = format!("(decide {lean})");
                }
                if e.kind() == Kind::Checked {
                    let t = typ(e);
                    self.runtime
                        .insert(self.facts.len(), Observation::Fits(t.into(), term.clone()));
                    self.fact(
                        format!("fits({t}, {text})"),
                        format!("inRange {} {} {lean} = true", &t[1..], t.starts_with('i')),
                    );
                }
                let origin = match (op, x.origin, y.origin) {
                    ("+", Origin::ZeroDefault(loc), Origin::Nonnegative) => {
                        Origin::Increment(loc, y.lean, y.text, None)
                    }
                    ("+", Origin::ZeroDefault(loc), Origin::Constant(positive)) => {
                        Origin::Increment(loc, y.lean, y.text, Some(positive))
                    }
                    _ => Origin::Other,
                };
                Value {
                    lean,
                    text,
                    origin,
                    term,
                }
            }
            Kind::LocalCall => {
                let f = c.functions.iter().find(|f| f.name == op[1..])?;
                let mut locals = Env::new();
                locals.insert("$scope".into(), env.get("$scope")?.clone());
                locals.insert("$entry".into(), env.get("$entry")?.clone());
                for ((p, _), a) in f.params.iter().zip(args) {
                    locals.insert(p.clone(), self.expr(c, env, a)?);
                }
                self.body(c, f, locals)?
            }
            _ => return None,
        };
        (value.lean.len() < 4096).then_some(value)
    }

    fn location(
        &mut self,
        c: &Contract,
        env: &Env,
        field: &str,
        keys: &[Expr],
    ) -> Option<(String, String, Option<Value>)> {
        let access = format!("s.s_{}", id(field));
        let field = c.storage.get(field)?.path.as_str();
        match keys {
            [] => Some((access, field.into(), None)),
            // Locations are projected from the pre-state. Computing an index
            // must not change that state before a read or consume a write.
            [k] if typ(k) == "Address" && skippable(k) => {
                let key = self.expr(c, env, k)?;
                Some((
                    format!("{access} {}", key.lean),
                    format!("{field}[{}]", key.text),
                    Some(key),
                ))
            }
            _ => None,
        }
    }

    fn body(&mut self, c: &Contract, f: &Func, mut env: Env) -> Option<Value> {
        let mut body = f.body.as_slice();
        if let [guard, renew, end, rest @ ..] = body
            && guard.op == "$if"
            && guard.args[0].op == "@present"
            && guard.args[0].args.iter().all(skippable)
            && renew.op == "extend"
            && renew.args.iter().all(skippable)
            && end.op == "$end"
        {
            body = rest;
        }
        for stmt in body {
            self.budget = self.budget.checked_sub(1)?;
            let a = &stmt.args;
            let n = &stmt.name;
            match stmt.op.as_str() {
                "let" => {
                    let x = self.expr(c, &env, &a[0])?;
                    env.insert(n.clone(), x);
                }
                "return" => return self.expr(c, &env, &a[0]),
                "check" => {
                    let x = self.expr(c, &env, &a[0])?;
                    self.runtime
                        .insert(self.facts.len(), Observation::Predicate(x.term));
                    self.fact(x.text, format!("{} = true", x.lean));
                }
                "auth" => {
                    let who = self.expr(c, &env, &a[0])?;
                    let mut scope = vec![];
                    let mut labels = vec![];
                    let mut terms = vec![];
                    if n == "scoped" {
                        for e in &a[1..] {
                            let x = self.expr(c, &env, e)?;
                            scope.push(observe(c, typ(e), &x.lean));
                            labels.push(x.text);
                            terms.push((typ(e).to_string(), x.term));
                        }
                    }
                    let scope = if n == "scoped" {
                        format!("[{}]", scope.join(", "))
                    } else {
                        env.get("$scope")?.lean.clone()
                    };
                    let label = if n == "scoped" {
                        format!("({})", labels.join(", "))
                    } else {
                        "invocation".into()
                    };
                    self.runtime.insert(
                        self.facts.len(),
                        Observation::Auth(who.term, (n == "scoped").then_some(terms)),
                    );
                    self.fact(
                        format!("authorized({}) for {label}", who.text),
                        format!("(({}, {scope}) ∈ t.auth.drop s.auth.length ∧ Observation.auth s.self {} {} {} {scope} ∈ t.trace.drop s.trace.length)", who.lean,env["$entry"].lean,who.lean,n=="scoped"),
                    );
                    self.auth.push(format!("({}, {scope})", who.lean));
                }
                "write" if self.write.is_none() && c.storage[n].class != 0 => {
                    let (rhs, keys) = a.split_last()?;
                    let (before, label, key) = self.location(c, &env, n, keys)?;
                    let x = self.expr(c, &env, rhs)?;
                    // A key or RHS helper may have used our single write slot.
                    if self.write.is_some() {
                        return None;
                    }
                    let after = format!("t.{}", &before[2..]);
                    let index = self.facts.len();
                    self.runtime.insert(
                        index,
                        Observation::Store(
                            n.clone(),
                            key.iter().map(|k| k.term.clone()).collect(),
                            x.term,
                        ),
                    );
                    self.fact(
                        format!("{label} == {}", x.text),
                        format!("{after} = some {}", x.lean),
                    );
                    if let Some(k) = key {
                        self.runtime.insert(
                            self.facts.len(),
                            Observation::Unchanged(n.clone(), Some(k.term)),
                        );
                        self.fact(
                            format!("unchanged_except({}, {})", c.storage[n].path, k.text),
                            format!(
                                "(∀ other, other ≠ {} → t.s_{} other = s.s_{} other)",
                                k.lean,
                                id(n),
                                id(n)
                            ),
                        );
                    }
                    if let Origin::Increment(loc, delta, amount, constant) = &x.origin
                        && loc == &before
                    {
                        self.monotone = true;
                        let old = format!("old(read_or({label}, 0))");
                        self.fact(
                            format!("{label} >= {old}"),
                            format!("({before}).getD 0 ≤ ({after}).getD 0"),
                        );
                        if let Some(positive) = constant {
                            let (comparison, op) = if *positive { (">", "<") } else { ("==", "=") };
                            self.fact(
                                format!("{label} {comparison} {old}"),
                                format!("({before}).getD 0 {op} ({after}).getD 0"),
                            );
                        } else {
                            self.fact(
                                format!("{label} > {old} when {amount} > 0"),
                                format!("(0 < {delta} → ({before}).getD 0 < ({after}).getD 0)"),
                            );
                            self.fact(
                                format!("{label} == {old} when {amount} == 0"),
                                format!("({delta} = 0 → ({before}).getD 0 = ({after}).getD 0)"),
                            );
                        }
                    }
                    self.stored = Some((index, label, after, x.lean));
                    self.write = Some(n.clone());
                }
                "emit" if a.iter().all(skippable) => {
                    self.events += 1;
                    if let [topic, _] = a.as_slice()
                        && typ(topic) == "Symbol"
                        && topic.op.starts_with('\'')
                    {
                        self.event_topics.push(topic.op.clone());
                    }
                }
                "extend" if n == "instance" && a.iter().all(|x| x.kind() == Kind::Value) => {}
                "do" | "discard" if a[0].kind() == Kind::LocalCall => {
                    self.expr(c, &env, &a[0])?;
                }
                // An ordinary child may replace the shared world. We only
                // summarize the caller's standalone storage and local logs.
                "do" | "discard"
                    if a[0].kind() == Kind::Call && a[0].args.iter().all(skippable) =>
                {
                    self.external = true
                }
                _ => return None,
            }
        }
        Some(Value::new("()".into(), "unit".into()))
    }
}

fn summarize(c: &Contract, f: &Func) -> Option<Summary> {
    let mut env = Env::new();
    let mut scope = vec![];
    for (p, t) in &f.params {
        if !integer(t) && !matches!(t.as_str(), "Address" | "bool") {
            return None;
        }
        let lean = format!("v_{}", id(p));
        scope.push(observe(c, t, &lean));
        env.insert(
            p.clone(),
            Value {
                term: Term::Param(p.clone()),
                lean,
                text: p.clone(),
                origin: if t.starts_with('u') {
                    Origin::Nonnegative
                } else {
                    Origin::Other
                },
            },
        );
    }
    env.insert(
        "$scope".into(),
        Value::new(format!("[{}]", scope.join(", ")), String::new()),
    );
    env.insert("$entry".into(), Value::new(quoted(&f.name), f.name.clone()));
    let mut summary = Summary {
        budget: 128,
        ..Default::default()
    };
    let result = summary.body(c, f, env)?;
    if f.output != "void" {
        summary.runtime.insert(
            summary.facts.len(),
            Observation::Predicate(Term::Binary(
                "==".into(),
                Box::new(Term::Result),
                Box::new(result.term),
            )),
        );
        summary.fact(
            format!("result == {}", result.text),
            format!("result = {}", result.lean),
        );
        if let Some((index, label, after, value)) = summary.stored.take()
            && value == result.lean
        {
            summary.facts[index] = (
                format!("{label} == result"),
                format!("{after} = some result"),
            );
            if let Some(Observation::Store(_, _, term)) = summary.runtime.get_mut(&index) {
                *term = Term::Result;
            }
        }
    }
    for n in c.storage.keys() {
        if summary.write.as_ref() != Some(n) {
            summary
                .runtime
                .insert(summary.facts.len(), Observation::Unchanged(n.clone(), None));
            summary.fact(
                format!("unchanged({})", c.storage[n].path),
                format!("t.s_{} = s.s_{}", id(n), id(n)),
            );
        }
    }
    let count = summary.auth.len();
    summary.fact(
        format!("auth_count() == {count}"),
        format!("t.auth = s.auth ++ [{}]", summary.auth.join(", ")),
    );
    summary
        .runtime
        .insert(summary.facts.len(), Observation::Events(summary.events));
    if summary.events == 0 {
        summary.fact("event_count() == 0".into(), "t.events = s.events".into());
    } else {
        summary.fact(
            format!("event_count() == {}", summary.events),
            format!("t.events.length = s.events.length + {}", summary.events),
        );
        if summary.events == 1
            && let Some(topic) = summary.event_topics.first()
        {
            let symbol = quoted(topic.trim_matches('\''));
            summary.fact(
                format!("single_event_topics({topic})"),
                format!("(∃ data, t.events = s.events ++ [([.text \"Symbol\" {symbol}],data)])"),
            );
        }
    }
    if !summary.external {
        summary.fact(
            "external_calls() == 0".into(),
            "(∀ name args, Observation.host name args ∉ t.trace.drop s.trace.length)".into(),
        );
    }
    Some(summary)
}

// A field is a candidate only when every public transition has a summary
// and all its writers use nonnegative increments. Check the base case and
// each induction step independently, including functions that never write.
fn invariants(c: &Contract, entries: &[(&Func, Option<Summary>)], out: &mut String) -> Vec<String> {
    let mut fields = vec![];
    for field in c.storage.keys() {
        let mut written = false;
        let supported = entries.iter().all(|(f, summary)| {
            let Some(summary) = summary else { return false };
            if f.name == "__constructor" {
                return false;
            }
            if summary.write.as_ref() != Some(field) {
                return true;
            }
            written = true;
            summary.monotone
        });
        if !supported || !written {
            continue;
        }
        let name = id(field);
        let key = if c.storage[field].indices.is_empty() {
            ""
        } else {
            " account"
        };
        let param = if key.is_empty() {
            ""
        } else {
            " (account : Address)"
        };
        let field = &c.storage[field].path;
        let invariant = if key.is_empty() {
            format!("read_or({field}, 0) >= 0")
        } else {
            format!("forall account: Address => read_or({field}[account], 0) >= 0")
        };
        writeln!(out,"-- lock     invariant {invariant}\ntheorem inferred_initial_{name}{param} :\n    0 ≤ (({{}} : State).s_{name}{key}).getD 0 := by\n  exact Int.le_refl 0\n#eval checkNative ``inferred_initial_{name}").unwrap();
        let binder = if key.is_empty() {
            ""
        } else {
            "∀ (account : Address), "
        };
        fields.push(format!(
            "({binder}0 ≤ (s.s_{name}{key}).getD 0 → 0 ≤ (t.s_{name}{key}).getD 0)"
        ));
    }
    fields
}

// Render the same checked terms as the proof generator. Getter names keep
// module-private storage out of the public accounting requirements.
pub(crate) fn requirement(term: &Term, nested: bool) -> String {
    match term {
        Term::Literal(x) | Term::Param(x) => x.clone(),
        Term::Result => "result".into(),
        Term::Authorized(who, _) => format!("authorized({})", requirement(who, false)),
        Term::Unary(op, x) => format!(
            "{}{}",
            if op == "!" { "!" } else { "-" },
            requirement(x, true)
        ),
        Term::Binary(op, x, y) => {
            let text = format!("{} {op} {}", requirement(x, true), requirement(y, true));
            if nested { format!("({text})") } else { text }
        }
        Term::Read {
            old,
            name,
            getter,
            keys,
            default,
        } => {
            let args = keys
                .iter()
                .map(|k| requirement(k, false))
                .collect::<Vec<_>>()
                .join(", ");
            let read = if let Some(getter) = getter {
                format!("{getter}({args})")
            } else {
                let field = if keys.is_empty() {
                    name.clone()
                } else {
                    format!("{name}[{args}]")
                };
                match default {
                    Some(d) => format!("read_or({field}, {})", requirement(d, false)),
                    None => field,
                }
            };
            if *old { format!("old({read})") } else { read }
        }
    }
}

fn requirements(out: &mut String, prefix: &str, terms: &[Term], explicit: usize) {
    // Standard clauses precede the source clauses in spec::check.
    for (i, term) in terms.iter().enumerate() {
        let origin = if i < terms.len() - explicit {
            "Fungible"
        } else {
            "explicit"
        };
        writeln!(
            out,
            "-- lock     {prefix} {} // {origin}",
            requirement(term, false)
        )
        .unwrap();
    }
}

// Check the function itself, not just its public wrapper. This covers every
// helper path to the operation and starts after any earlier caller effects.
fn policies(ir: &Typed, out: &mut String) -> Result<()> {
    let c = &ir.contract;
    for (key, chain) in &c.boundaries {
        let mut state = "s".to_string();
        let mut pre = String::new();
        let mut rules = String::new();
        for (i, (path, rule)) in chain.iter().enumerate() {
            let Some(f) = c.functions.iter().find(|f| &f.name == key) else {
                continue;
            };
            let Some(check) = rule else {
                continue;
            };
            let e = &check.args[0];
            let neg = e.op == "!";
            let predicate = if neg { &e.args[0] } else { e };
            let pred = predicate.op.trim_start_matches('@');
            let name = id(key);
            let (params, args) = params(c, f)?;
            let err = failure(&check.name);
            let label = if err == ".trap" { "trap" } else { &check.name };
            let sign = if neg { "!" } else { "" };
            let test = id(pred);
            let display = pred.trim_start_matches('$').replace('$', ".");
            writeln!(out,"-- lock     policy {path} when {sign}{display}() else {label}
theorem inferred_policy_{i}_{name} (s : State){params}{pre} :
    match f_{test}.run {state} with
    | .error reason => (f_{name}{args}).run s = .error reason
    | .ok (b, _) => b = {neg} → (f_{name}{args}).run s = .error {err} := by
  cases h : f_{test}.run {state} with
  | error e => simp only [f_{name}, SoroM.run_bind{rules}, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | ok pair =>
    rcases pair with ⟨b,t⟩
    intro bad
    subst b
    simp only [f_{name}, SoroM.run_bind{rules}, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    <;> rfl
#eval checkNative ``inferred_policy_{i}_{name}").unwrap();
            write!(
                pre,
                " (s{i} : State) (h{i} : f_{test}.run {state} = .ok ({}, s{i}))",
                !neg
            )
            .unwrap();
            write!(rules, ", h{i}").unwrap();
            state = format!("s{i}");
        }
    }
    Ok(())
}

// Emit the review surface alongside its proof, so both always describe the
// same checked IR. Lock-only clauses are data, never executable input.
pub(super) fn emit(ir: &Typed, defs: &str, out: &mut String) -> Result<()> {
    let c = &ir.contract;
    writeln!(
        out,
        "-- lock // {} guarantees for standalone execution.\n-- lock spec {} {{",
        if c.spec.is_some()
            || ir.spec.fungible
            || c.functions
                .iter()
                .any(|f| profiles::select(ir, f).is_some())
        {
            "Checked"
        } else {
            "Inferred"
        },
        c.name
    )
    .unwrap();
    out.push_str("-- lock     standard Core_v1\n-- lock     on_failure rollback\n");
    policies(ir, out)?;
    out.push_str("-- end policy proofs\n");
    if ir.spec.fungible {
        out.push_str("-- lock     standard Fungible\n");
    }
    requirements(
        out,
        "invariant",
        &ir.spec.invariants,
        c.spec.as_ref().map_or(0, |s| s.invariants.len()),
    );
    let entries = c
        .functions
        .iter()
        .filter(|f| f.public)
        .map(|f| (f, summarize(c, f)))
        .collect::<Vec<_>>();
    let fields = invariants(c, &entries, out);
    for (f, summary) in entries {
        let name = id(&f.name);
        let (p, a) = params(c, f)?;
        let call = format!("(entry_{name}{a})");
        let params = f
            .params
            .iter()
            .map(|(n, t)| format!("{n}: {t}"))
            .collect::<Vec<_>>()
            .join(", ");
        let result = if f.output == "void" {
            String::new()
        } else {
            format!(" -> {}", f.output)
        };
        let method = if f.name == "__constructor" {
            "init"
        } else {
            &f.name
        };
        writeln!(out, "-- lock\n-- lock     {method}({params}){result} {{").unwrap();
        writeln!(out,"theorem rollback_{name} (s : State){p} (reason : Failure)\n    (failed : {call}.run s = .error reason) : (step {call} s).2 = s := by\n  simp [step, failed]\n#eval checkNative ``rollback_{name}").unwrap();
        let post = ir.spec.methods.get(&f.name);
        let profile = profiles::select(ir, f);
        if let Some(profile) = &profile {
            for (text, _) in &profile.facts {
                writeln!(out, "-- lock         ensures {text} // {}", profile.name).unwrap();
            }
        }
        if let Some(terms) = post {
            let explicit = c
                .spec
                .as_ref()
                .and_then(|s| s.methods.get(&f.name))
                .map_or(0, |(_, _, xs)| xs.len());
            requirements(out, "    ensures", terms, explicit);
        }
        let Some(summary) = summary else {
            if post.is_none() && profile.is_none() {
                out.push_str("-- lock         partial // No inferred success guarantees.\n");
            }
            out.push_str("-- lock     }\n");
            continue;
        };
        if let Some(first) = f.body.first()
            && first.op == "auth"
            && first.name != "scoped"
            && first.args[0].kind() == Kind::Value
            && f.params.iter().any(|(n, _)| n == &first.args[0].op)
        {
            let who = &first.args[0].op;
            let mut valid = String::new();
            let mut rules = String::new();
            for (i, (n, t)) in f.params.iter().enumerate().filter(|(_, (_, t))| integer(t)) {
                write!(
                    valid,
                    " (valid{i} : inRange {} {} v_{} = true)",
                    &t[1..],
                    t.starts_with('i'),
                    id(n)
                )
                .unwrap();
                write!(rules, ", valid{i}").unwrap();
            }
            writeln!(out,"-- lock         rejects Unauthorized when valid_args() && root_allowlist_denies({who}) && no_credentials()
theorem inferred_denial_{name} (s : State){p}{valid}
    (policy : s.permit = none) (denied : s.allowed.contains v_{who} = false)
    (root : s.ancestors = []) (noGrants : s.credentials = []) :
    {call}.run s = .error .unauthorized := by
  simp only [entry_{name}, f_{name}, authorize, Auth.check, policy, denied{rules},
    Auth.useChild, root, noGrants, SoroM.run_bind, SoroM.run_modify, SoroM.run_get,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl
#eval checkNative ``inferred_denial_{name}").unwrap();
        }
        for (text, _) in &summary.facts {
            if profile
                .as_ref()
                .is_some_and(|p| p.facts.iter().any(|(label, _)| label == text))
            {
                continue;
            }
            writeln!(out, "-- lock         ensures {text}").unwrap();
        }
        out.push_str("-- lock     }\n");
        let facts = summary
            .facts
            .into_iter()
            .map(|(_, p)| p)
            .chain(fields.iter().cloned())
            .collect::<Vec<_>>()
            .join(" ∧\n    ");
        writeln!(out,"theorem inferred_{name} (s : State){p} (hs : s.linked = false) :\n  Ensures s {call} fun result t =>\n    {facts} := by\n  simp only [entry_{name}, {defs}]\n  native_steps\n#eval checkNative ``inferred_{name}").unwrap();
    }
    out.push_str("-- lock }\n");
    Ok(())
}
