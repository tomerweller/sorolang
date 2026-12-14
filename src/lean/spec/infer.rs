//! Symbolically summarize a bounded straight-line fragment. Inference only
//! proposes statements: the execution rules must still prove them.
use super::*;
use crate::ir::integer;

#[derive(Clone)]
struct Value {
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
    Increment(String, String, Option<bool>),
}

impl Value {
    fn new(lean: String, text: String) -> Self {
        Self {
            lean,
            text,
            origin: Origin::Other,
        }
    }
}

type Env = BTreeMap<String, Value>;

#[derive(Default)]
struct Summary {
    facts: Vec<(String, String)>,
    auth: Vec<String>,
    write: Option<String>,
    budget: usize,
    events: bool,
    external: bool,
    stored: Option<(String, String, String)>,
    monotone: bool,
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
                Value::new(format!("(!{})", x.lean), format!("!{}", x.text))
            }
            Kind::Require if self.write.is_none() && typ(e) == "Address" => {
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == 0 {
                    return None;
                }
                let (access, label, _) = self.location(c, env, field, &key.args)?;
                self.fact(
                    format!("old({label}) is present"),
                    format!("({access}).isSome = true"),
                );
                Value::new(format!("(({access}).getD \"\")"), format!("old({label})"))
            }
            Kind::Default if self.write.is_none() => {
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == 0 {
                    return None;
                }
                let (access, label, _) = self.location(c, env, field, &key.args)?;
                let d = self.expr(c, env, &args[1])?;
                Value {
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
                if matches!(op, "<" | ">" | "<=" | ">=") {
                    lean = format!("(decide {lean})");
                }
                if e.kind() == Kind::Checked {
                    let t = typ(e);
                    self.fact(
                        format!("{text} fits {t}"),
                        format!("inRange {} {} {lean} = true", &t[1..], t.starts_with('i')),
                    );
                }
                let origin = match (op, x.origin, y.origin) {
                    ("+", Origin::ZeroDefault(loc), Origin::Nonnegative) => {
                        Origin::Increment(loc, y.lean, None)
                    }
                    ("+", Origin::ZeroDefault(loc), Origin::Constant(positive)) => {
                        Origin::Increment(loc, y.lean, Some(positive))
                    }
                    _ => Origin::Other,
                };
                Value { lean, text, origin }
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
        match keys {
            [] => Some((access, field.into(), None)),
            [k] if typ(k) == "Address" => {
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
            && renew.op == "extend"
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
                    self.fact(x.text, format!("{} = true", x.lean));
                }
                "auth" => {
                    let who = self.expr(c, &env, &a[0])?;
                    let mut scope = vec![];
                    let mut labels = vec![];
                    if n == "scoped" {
                        for e in &a[1..] {
                            let x = self.expr(c, &env, e)?;
                            scope.push(observe(c, typ(e), &x.lean));
                            labels.push(x.text);
                        }
                    }
                    let scope = if n == "scoped" {
                        format!("[{}]", scope.join(", "))
                    } else {
                        env.get("$scope")?.lean.clone()
                    };
                    let label = if n == "scoped" {
                        labels.join(", ")
                    } else {
                        "full invocation".into()
                    };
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
                    let after = format!("t.{}", &before[2..]);
                    self.fact(
                        format!("{label} := {}", x.text),
                        format!("{after} = some {}", x.lean),
                    );
                    if let Some(k) = key {
                        self.fact(
                            format!("other {n} entries unchanged"),
                            format!(
                                "(∀ other, other ≠ {} → t.s_{} other = s.s_{} other)",
                                k.lean,
                                id(n),
                                id(n)
                            ),
                        );
                    }
                    if let Origin::Increment(loc, delta, constant) = &x.origin
                        && loc == &before
                    {
                        self.monotone = true;
                        self.fact(
                            format!("{label} never decreases"),
                            format!("({before}).getD 0 ≤ ({after}).getD 0"),
                        );
                        if let Some(positive) = constant {
                            let (description, op) = if *positive {
                                ("strictly increases", "<")
                            } else {
                                ("is unchanged in value", "=")
                            };
                            self.fact(
                                format!("{label} {description}"),
                                format!("({before}).getD 0 {op} ({after}).getD 0"),
                            );
                        } else {
                            self.fact(
                                format!("{label} increases for a positive increment"),
                                format!("(0 < {delta} → ({before}).getD 0 < ({after}).getD 0)"),
                            );
                            self.fact(
                                format!("{label} is unchanged in value for a zero increment"),
                                format!("({delta} = 0 → ({before}).getD 0 = ({after}).getD 0)"),
                            );
                        }
                    }
                    self.stored = Some((label, after, x.lean));
                    self.write = Some(n.clone());
                }
                "emit" => self.events = true,
                "extend" if n == "instance" && a.iter().all(|x| x.kind() == Kind::Value) => {}
                "do" | "discard" if a[0].kind() == Kind::LocalCall => {
                    self.expr(c, &env, &a[0])?;
                }
                // An ordinary child may replace the shared world. We only
                // summarize the caller's standalone storage and local logs.
                "do" | "discard" if a[0].kind() == Kind::Call => self.external = true,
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
        summary.fact(
            format!("result = {}", result.text),
            format!("result = {}", result.lean),
        );
        if let Some((label, after, value)) = summary.stored.take()
            && value == result.lean
        {
            summary.fact(
                format!("{label} stores result"),
                format!("{after} = some result"),
            );
        }
    }
    for n in c.storage.keys() {
        if summary.write.as_ref() != Some(n) {
            summary.fact(
                format!("{n} unchanged"),
                format!("t.s_{} = s.s_{}", id(n), id(n)),
            );
        }
    }
    let count = summary.auth.len();
    summary.fact(
        format!(
            "{count} local authorization record{}",
            if count == 1 { "" } else { "s" }
        ),
        format!("t.auth = s.auth ++ [{}]", summary.auth.join(", ")),
    );
    if !summary.events {
        summary.fact("no local events".into(), "t.events = s.events".into());
    }
    if !summary.external {
        summary.fact(
            "no external dispatch".into(),
            "(∀ name args, Observation.host name args ∉ t.trace.drop s.trace.length)".into(),
        );
    }
    Some(summary)
}

// A field is a candidate only when every public transition has a summary
// and all its writers use nonnegative increments. Check the base case and
// each induction step independently, including functions that never write.
fn invariants(
    c: &Contract,
    entries: &[(&Func, Option<Summary>)],
    out: &mut String,
) -> Vec<(String, String)> {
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
        writeln!(out,"-- claim initial: {field} starts nonnegative\ntheorem inferred_initial_{name}{param} :\n    0 ≤ (({{}} : State).s_{name}{key}).getD 0 := by\n  exact Int.le_refl 0\n#eval checkNative ``inferred_initial_{name}").unwrap();
        let binder = if key.is_empty() {
            ""
        } else {
            "∀ (account : Address), "
        };
        fields.push((
            field.clone(),
            format!("({binder}0 ≤ (s.s_{name}{key}).getD 0 → 0 ≤ (t.s_{name}{key}).getD 0)"),
        ));
    }
    fields
}

pub(super) fn emit(c: &Contract, defs: &str, out: &mut String) -> Result<()> {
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
        writeln!(out,"\n-- claim {name}: failed step restores the initial state\ntheorem rollback_{name} (s : State){p} (reason : Failure)\n    (failed : {call}.run s = .error reason) : (step {call} s).2 = s := by\n  simp [step, failed]\n#eval checkNative ``rollback_{name}").unwrap();
        let Some(mut summary) = summary else {
            writeln!(out, "-- partial {name}: no automatic success summary").unwrap();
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
            writeln!(out,"-- claim {name}: valid arguments, root allow-list denial of {who} without credentials implies unauthorized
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
        for (field, fact) in &fields {
            summary.fact(format!("preserves nonnegative {field}"), fact.clone());
        }
        for (text, _) in &summary.facts {
            writeln!(out, "-- claim {name}: {text}").unwrap();
        }
        let facts = summary
            .facts
            .into_iter()
            .map(|(_, p)| p)
            .collect::<Vec<_>>()
            .join(" ∧\n    ");
        writeln!(out,"theorem inferred_{name} (s : State){p} (hs : s.linked = false) :\n  Ensures s {call} fun result t =>\n    {facts} := by\n  simp only [entry_{name}, {defs}]\n  native_steps\n#eval checkNative ``inferred_{name}").unwrap();
    }
    Ok(())
}
