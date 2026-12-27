//! Bounded straight-line symbolic inference and body summarization.
use super::{Claim, ClaimFacet, ClaimKind, ClaimOrigin, requirement};
use crate::{
    ir::{Arithmetic, Comparison, Contract, Expr, Func, Kind, Literal, Logic, Op as B, Type},
    spec::Term,
    syntax::{BinaryOp, StmtKind, StorageClass, UnaryOp},
};

#[derive(Clone, PartialEq, Eq)]
struct Location {
    field: String,
    keys: Vec<Term>,
}

#[derive(Clone)]
struct Value {
    term: Term,
    text: String,
    origin: Origin,
}

#[derive(Clone, Default)]
enum Origin {
    #[default]
    Other,
    Nonnegative,
    Constant(bool),
    ZeroDefault(Location),
    Increment {
        loc: Location,
        delta: Term,
        amount_text: String,
        constant: Option<bool>,
    },
}

impl Value {
    fn new(term: Term, text: String) -> Self {
        Self {
            term,
            text,
            origin: Origin::Other,
        }
    }
}

type Env = Vec<Value>;

#[derive(Default)]
pub(super) struct Summary {
    pub(super) claims: Vec<Claim>,
    auth_count: usize,
    pub(super) write: Option<String>,
    budget: usize,
    events: usize,
    event_topics: Vec<String>,
    external: bool,
    stored: Option<(usize, String, Location, Term)>,
    pub(super) monotone: bool,
}

pub(crate) fn skippable(e: &Expr) -> bool {
    matches!(
        e.kind,
        Kind::Literal(_)
            | Kind::Local(_)
            | Kind::Builtin(B::SelfAddress | B::EmptyMap | B::EmptyVec)
            | Kind::Read { .. }
            | Kind::Construct
            | Kind::Field(_)
            | Kind::Variant(_)
            | Kind::Checked(_)
            | Kind::Compare(_)
            | Kind::Logic(_)
            | Kind::Default
            | Kind::Require(_)
    ) && e.args.iter().all(skippable)
}

impl Summary {
    fn add(&mut self, text: String, kind: ClaimKind) {
        self.claims.push(Claim {
            text,
            origin: ClaimOrigin::Inferred,
            kind,
            facet: ClaimFacet::Whole,
        });
    }

    fn expr(&mut self, c: &Contract, env: &Env, e: &Expr) -> Option<Value> {
        self.budget = self.budget.checked_sub(1)?;
        let args = &e.args;
        let value = match e.kind {
            Kind::Local(id) => env.get(id.0)?.clone(),
            Kind::Literal(ref lit) => {
                let origin = match lit {
                    Literal::Bool(_) => Origin::Other,
                    _ => match lit.sign()? {
                        std::cmp::Ordering::Less => Origin::Other,
                        sign => Origin::Constant(sign.is_gt()),
                    },
                };
                let text = lit.to_string();
                Value {
                    term: Term::Literal(text.clone()),
                    text,
                    origin,
                }
            }
            Kind::Logic(Logic::Not) => {
                let x = self.expr(c, env, &args[0])?;
                Value::new(
                    Term::Unary(UnaryOp::Not, Box::new(x.term)),
                    format!("!{}", x.text),
                )
            }
            Kind::Require(_) if self.write.is_none() && e.ty == Type::Address => {
                let key = &args[0];
                let (field, slot) = key.storage();
                if slot.class == StorageClass::Temporary {
                    return None;
                }
                let (loc, label) = self.location(c, env, field, &key.args)?;
                let term = Term::Read {
                    old: true,
                    name: field.into(),
                    getter: None,
                    keys: loc.keys.clone(),
                    default: None,
                };
                self.add(
                    format!("old(present({label}))"),
                    ClaimKind::Present {
                        field: field.into(),
                        keys: loc.keys,
                    },
                );
                Value::new(term, format!("old({label})"))
            }
            Kind::Default if self.write.is_none() => {
                if !args[1].is_atom() {
                    return None;
                }
                let key = &args[0];
                let (field, slot) = key.storage();
                if slot.class == StorageClass::Temporary {
                    return None;
                }
                let (loc, label) = self.location(c, env, field, &key.args)?;
                let d = self.expr(c, env, &args[1])?;
                Value {
                    term: Term::Read {
                        old: true,
                        name: field.into(),
                        getter: None,
                        keys: loc.keys.clone(),
                        default: Some(Box::new(d.term)),
                    },
                    text: format!("old(read_or({label}, {}))", d.text),
                    origin: if matches!(d.origin, Origin::Constant(false)) {
                        Origin::ZeroDefault(loc)
                    } else {
                        Origin::Other
                    },
                }
            }
            Kind::Checked(Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul)
            | Kind::Compare(_) => {
                let x = self.expr(c, env, &args[0])?;
                let y = self.expr(c, env, &args[1])?;
                let op = match e.kind {
                    Kind::Checked(Arithmetic::Add) => BinaryOp::Add,
                    Kind::Checked(Arithmetic::Sub) => BinaryOp::Sub,
                    Kind::Checked(Arithmetic::Mul) => BinaryOp::Mul,
                    Kind::Compare(Comparison::Eq) => BinaryOp::Eq,
                    Kind::Compare(Comparison::Ne) => BinaryOp::Ne,
                    Kind::Compare(Comparison::Lt) => BinaryOp::Lt,
                    Kind::Compare(Comparison::Le) => BinaryOp::Le,
                    Kind::Compare(Comparison::Gt) => BinaryOp::Gt,
                    Kind::Compare(Comparison::Ge) => BinaryOp::Ge,
                    _ => unreachable!(),
                };
                let text = format!("({} {} {})", x.text, op.token(), y.text);
                let term = Term::Binary(op, Box::new(x.term), Box::new(y.term.clone()));
                if matches!(e.kind, Kind::Checked(_)) {
                    let t = &e.ty;
                    self.add(
                        format!("fits({t}, {text})"),
                        ClaimKind::Fits {
                            ty: t.clone(),
                            expr: term.clone(),
                        },
                    );
                }
                let origin = match (&e.kind, x.origin, y.origin) {
                    (
                        Kind::Checked(Arithmetic::Add),
                        Origin::ZeroDefault(loc),
                        Origin::Nonnegative,
                    ) => Origin::Increment {
                        loc,
                        delta: y.term,
                        amount_text: y.text,
                        constant: None,
                    },
                    (
                        Kind::Checked(Arithmetic::Add),
                        Origin::ZeroDefault(loc),
                        Origin::Constant(positive),
                    ) => Origin::Increment {
                        loc,
                        delta: y.term,
                        amount_text: y.text,
                        constant: Some(positive),
                    },
                    _ => Origin::Other,
                };
                Value { text, origin, term }
            }
            Kind::LocalCall(id) => {
                let f = &c.functions[id.0];
                let mut locals = Env::new();
                for a in args {
                    locals.push(self.expr(c, env, a)?);
                }
                self.body(c, f, locals)?
            }
            _ => return None,
        };
        (value.text.len() < 4096).then_some(value)
    }

    fn location(
        &mut self,
        c: &Contract,
        env: &Env,
        field: &str,
        keys: &[Expr],
    ) -> Option<(Location, String)> {
        let path = c.storage.get(field)?.path.as_str();
        match keys {
            [] => Some((
                Location {
                    field: field.into(),
                    keys: vec![],
                },
                path.into(),
            )),
            [k] if k.ty == Type::Address && skippable(k) => {
                let key = self.expr(c, env, k)?;
                Some((
                    Location {
                        field: field.into(),
                        keys: vec![key.term],
                    },
                    format!("{path}[{}]", key.text),
                ))
            }
            _ => None,
        }
    }

    fn body(&mut self, c: &Contract, f: &Func, mut env: Env) -> Option<Value> {
        let body = crate::spec::without_renewal(f);
        use StmtKind::*;
        for stmt in body.iter() {
            self.budget = self.budget.checked_sub(1)?;
            match &stmt.kind {
                Let { value, .. } => {
                    let x = self.expr(c, &env, value)?;
                    env.push(x);
                }
                Return(value) => return self.expr(c, &env, value),
                Check { condition, .. } => {
                    let x = self.expr(c, &env, condition)?;
                    self.add(x.text, ClaimKind::Predicate(x.term.clone()));
                }
                Auth { principal, scope } => {
                    let who = self.expr(c, &env, principal)?;
                    let mut labels = vec![];
                    let mut terms = vec![];
                    if let Some(args) = scope {
                        for e in args {
                            let x = self.expr(c, &env, e)?;
                            labels.push(x.text);
                            terms.push((e.ty.clone(), x.term));
                        }
                    }
                    let label = if scope.is_some() {
                        format!("({})", labels.join(", "))
                    } else {
                        "invocation".into()
                    };
                    let scoped = scope.is_some().then_some(terms);
                    let optional = matches!(&who.term, Term::Read { default: None, .. });
                    self.add(
                        format!("authorized({}) for {label}", who.text),
                        ClaimKind::Authorized {
                            principal: who.term,
                            optional,
                            scoped,
                        },
                    );
                    self.auth_count += 1;
                }
                Write {
                    target,
                    keys,
                    value: rhs,
                } if self.write.is_none() && target.slot.class != StorageClass::Temporary => {
                    let n = &target.name;
                    let (loc, label) = self.location(c, &env, n, keys)?;
                    let x = self.expr(c, &env, rhs)?;
                    if self.write.is_some() {
                        return None;
                    }
                    let index = self.claims.len();
                    self.add(
                        format!("{label} == {}", x.text),
                        ClaimKind::Store {
                            field: n.clone(),
                            keys: loc.keys.clone(),
                            value: x.term.clone(),
                        },
                    );
                    if let [k] = loc.keys.as_slice() {
                        let key_text = requirement(k, false);
                        self.add(
                            format!("unchanged_except({}, {key_text})", c.storage[n].path),
                            ClaimKind::Unchanged {
                                field: n.clone(),
                                except: Some(k.clone()),
                            },
                        );
                    }
                    if let Origin::Increment {
                        loc: inc_loc,
                        delta,
                        amount_text,
                        constant,
                    } = &x.origin
                        && inc_loc == &loc
                    {
                        self.monotone = true;
                        let old = format!("old(read_or({label}, 0))");
                        self.add(
                            format!("{label} >= {old}"),
                            ClaimKind::Monotone {
                                field: n.clone(),
                                keys: loc.keys.clone(),
                                op: BinaryOp::Ge,
                                when: None,
                            },
                        );
                        if let Some(positive) = constant {
                            let op = if *positive {
                                BinaryOp::Gt
                            } else {
                                BinaryOp::Eq
                            };
                            self.add(
                                format!("{label} {} {old}", op.token()),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op,
                                    when: None,
                                },
                            );
                        } else {
                            self.add(
                                format!("{label} > {old} when {amount_text} > 0"),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op: BinaryOp::Gt,
                                    when: Some(Term::Binary(
                                        BinaryOp::Gt,
                                        Box::new(delta.clone()),
                                        Box::new(Term::Literal("0".into())),
                                    )),
                                },
                            );
                            self.add(
                                format!("{label} == {old} when {amount_text} == 0"),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op: BinaryOp::Eq,
                                    when: Some(Term::Binary(
                                        BinaryOp::Eq,
                                        Box::new(delta.clone()),
                                        Box::new(Term::Literal("0".into())),
                                    )),
                                },
                            );
                        }
                    }
                    self.stored = Some((index, label, loc, x.term));
                    self.write = Some(n.clone());
                }
                Emit { args: a, .. } if a.iter().all(skippable) => {
                    self.events += 1;
                    if let [topic, _] = a.as_slice()
                        && let Kind::Literal(lit @ Literal::Symbol(_)) = &topic.kind
                    {
                        self.event_topics.push(lit.to_string());
                    }
                }
                Extend { target: None, .. } if stmt.expressions().all(Expr::is_atom) => {}
                Do(value) | Discard(value) if matches!(value.kind, Kind::LocalCall(_)) => {
                    self.expr(c, &env, value)?;
                }
                Do(value) | Discard(value)
                    if matches!(value.kind, Kind::Call(_)) && value.args.iter().all(skippable) =>
                {
                    self.external = true
                }
                _ => return None,
            }
        }
        Some(Value::new(Term::Literal("unit".into()), "unit".into()))
    }
}

pub(super) fn summarize(c: &Contract, f: &Func) -> Option<Summary> {
    let mut env = Env::new();
    for (p, t) in &f.params {
        if !t.is_integer() && !matches!(t, Type::Address | Type::Bool) {
            return None;
        }
        env.push(Value {
            term: Term::Param(p.clone()),
            text: requirement(&Term::Param(p.clone()), false),
            origin: if t.is_integer() && !t.is_signed() {
                Origin::Nonnegative
            } else {
                Origin::Other
            },
        });
    }
    let mut summary = Summary {
        budget: 128,
        ..Default::default()
    };
    let result = summary.body(c, f, env)?;
    if f.output != Type::Void {
        let eq = Term::Binary(
            BinaryOp::Eq,
            Box::new(Term::Result),
            Box::new(result.term.clone()),
        );
        summary.add(
            format!("result == {}", result.text),
            ClaimKind::Predicate(eq),
        );
        if let Some((index, label, loc, value)) = summary.stored.take()
            && value == result.term
        {
            summary.claims[index] = Claim {
                text: format!("{label} == result"),
                origin: ClaimOrigin::Inferred,
                kind: ClaimKind::Store {
                    field: loc.field.clone(),
                    keys: loc.keys.clone(),
                    value: Term::Result,
                },
                facet: ClaimFacet::Whole,
            };
        }
    }
    for n in c.storage.keys() {
        if summary.write.as_ref() != Some(n) {
            summary.add(
                format!("unchanged({})", c.storage[n].path),
                ClaimKind::Unchanged {
                    field: n.clone(),
                    except: None,
                },
            );
        }
    }
    summary.add(
        format!("auth_count() == {}", summary.auth_count),
        ClaimKind::AuthCount(summary.auth_count),
    );
    summary.add(
        format!("event_count() == {}", summary.events),
        ClaimKind::EventCount(summary.events),
    );
    if summary.events == 1
        && let Some(topic) = summary.event_topics.first()
    {
        summary.add(
            format!("single_event_topics({topic})"),
            ClaimKind::SingleEventTopics(vec![topic.clone()]),
        );
    }
    if !summary.external {
        summary.add("external_calls() == 0".into(), ClaimKind::ExternalCallsZero);
    }
    Some(summary)
}
