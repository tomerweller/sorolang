//! Bounded straight-line symbolic inference and body summarization.
use super::{Claim, ClaimFacet, ClaimKind, ClaimOrigin, requirement};
use crate::{
    ir::{Arithmetic, Comparison, Contract, Expr, Func, Kind, Literal, Logic, Op as B, Type},
    spec::Term,
    syntax::{BinaryOp, StmtKind, StorageClass, UnaryOp},
};

#[derive(Default)]
pub(super) struct Summary {
    pub(super) claims: Vec<Claim>,
    // Comparisons executed by the contract, after local substitution. A
    // mathematical comparison introduced by inference has no such operand type.
    pub(super) comparisons: Vec<(Term, Type)>,
    auth_count: usize,
    // Index of the single Store claim, if any.
    write: Option<usize>,
    budget: usize,
    events: usize,
    event_topics: Vec<String>,
    external: bool,
    upgrade: Option<String>,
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

fn binary(op: BinaryOp, left: Term, right: Term) -> Term {
    Term::Binary(op, Box::new(left), Box::new(right))
}

// Recognize a zero-defaulted increment after substituting helper parameters
// and local bindings. Compare the entire location, including the index.
fn increments(f: &Func, field: &str, keys: &[Term], value: &Term) -> Vec<Term> {
    use BinaryOp::*;
    let Term::Binary(Add, before, delta) = value else {
        return vec![];
    };
    let zero = || Term::Literal("0".into());
    let read = |old| Term::Read {
        old,
        name: field.into(),
        getter: None,
        keys: keys.to_vec(),
        default: Some(Box::new(zero())),
    };
    if **before != read(true) {
        return vec![];
    }
    let compare = |op| binary(op, read(false), read(true));
    let mut claims = vec![compare(Ge)];
    match delta.as_ref() {
        Term::Literal(n) if !n.starts_with('-') => {
            claims.push(compare(if n == "0" { Eq } else { Gt }));
        }
        Term::Param(name)
            if f.params
                .iter()
                .any(|(p, t)| p == name && t.is_integer() && !t.is_signed()) =>
        {
            for op in [Gt, Eq] {
                let condition = Term::Binary(op, delta.clone(), Box::new(zero()));
                let unless = Term::Unary(UnaryOp::Not, Box::new(condition));
                claims.push(binary(Or, unless, compare(op)));
            }
        }
        _ => return vec![],
    }
    claims
}

impl Summary {
    pub(super) fn written_field(&self) -> Option<&str> {
        match &self.claims[self.write?].kind {
            ClaimKind::Store { field, .. } => Some(field),
            _ => unreachable!(),
        }
    }

    fn add(&mut self, text: String, kind: ClaimKind) {
        self.claims.push(Claim {
            text,
            origin: ClaimOrigin::Inferred,
            kind,
            facet: ClaimFacet::Whole,
            unsupported: None,
        });
    }

    fn predicate(&mut self, term: Term) {
        self.claims.push(Claim::predicate(
            term,
            ClaimOrigin::Inferred,
            ClaimFacet::Whole,
        ));
    }

    fn keys(&mut self, c: &Contract, env: &[Term], keys: &[Expr]) -> Option<Vec<Term>> {
        match keys {
            [] => Some(vec![]),
            [k] if k.ty == Type::Address && skippable(k) => Some(vec![self.expr(c, env, k)?]),
            _ => None,
        }
    }

    fn expr(&mut self, c: &Contract, env: &[Term], e: &Expr) -> Option<Term> {
        self.budget = self.budget.checked_sub(1)?;
        let args = &e.args;
        let term = match e.kind {
            // A WASM hash can identify an upgrade target, but byte objects
            // are outside the scalar specification language.
            Kind::Local(id) if e.ty != Type::Fixed(32) => env.get(id.0)?.clone(),
            Kind::Literal(ref lit) if e.ty == Type::Bool || e.ty.is_integer() => {
                Term::Literal(lit.to_string())
            }
            Kind::Logic(Logic::Not) => {
                Term::Unary(UnaryOp::Not, Box::new(self.expr(c, env, &args[0])?))
            }
            Kind::Require(_) | Kind::Default if self.write.is_none() => {
                let key = &args[0];
                let (field, slot) = key.storage();
                if slot.class == StorageClass::Temporary {
                    return None;
                }
                let keys = self.keys(c, env, &key.args)?;
                let default = match e.kind {
                    Kind::Require(_) if e.ty == Type::Address => {
                        self.predicate(Term::Present {
                            old: true,
                            name: field.into(),
                            keys: keys.clone(),
                        });
                        None
                    }
                    Kind::Default if args[1].is_atom() => {
                        Some(Box::new(self.expr(c, env, &args[1])?))
                    }
                    _ => return None,
                };
                Term::Read {
                    old: true,
                    name: field.into(),
                    getter: None,
                    keys,
                    default,
                }
            }
            Kind::Checked(Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul)
            | Kind::Compare(_) => {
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
                let term = binary(
                    op,
                    self.expr(c, env, &args[0])?,
                    self.expr(c, env, &args[1])?,
                );
                if matches!(e.kind, Kind::Checked(_)) {
                    self.add(
                        format!("fits({}, {})", e.ty, requirement(&term, true)),
                        ClaimKind::Fits {
                            ty: e.ty.clone(),
                            expr: term.clone(),
                        },
                    );
                } else {
                    self.comparisons.push((term.clone(), args[0].ty.clone()));
                }
                term
            }
            Kind::LocalCall(id) => {
                let locals = args
                    .iter()
                    .map(|a| self.expr(c, env, a))
                    .collect::<Option<_>>()?;
                self.body(c, &c.functions[id.0], locals)?
            }
            _ => return None,
        };
        // Substitution can double an expression at each let, even within
        // the statement budget.
        (requirement(&term, true).len() < 4096).then_some(term)
    }

    fn body(&mut self, c: &Contract, f: &Func, mut env: Vec<Term>) -> Option<Term> {
        use StmtKind::*;
        for stmt in crate::spec::without_renewal(f).iter() {
            self.budget = self.budget.checked_sub(1)?;
            match &stmt.kind {
                Let { value, .. } => env.push(self.expr(c, &env, value)?),
                Return(value) => return self.expr(c, &env, value),
                Check { condition, .. } => {
                    let term = self.expr(c, &env, condition)?;
                    self.predicate(term);
                }
                Auth { principal, scope } => {
                    let principal = self.expr(c, &env, principal)?;
                    let (label, scoped) = if let Some(args) = scope {
                        let mut terms = vec![];
                        for e in args {
                            terms.push((e.ty.clone(), self.expr(c, &env, e)?));
                        }
                        let labels = terms
                            .iter()
                            .map(|(_, t)| requirement(t, false))
                            .collect::<Vec<_>>();
                        (format!("({})", labels.join(", ")), Some(terms))
                    } else {
                        ("invocation".into(), None)
                    };
                    self.add(
                        format!("authorized({}) for {label}", requirement(&principal, false)),
                        ClaimKind::Authorized {
                            principal: principal.clone(),
                            scoped,
                        },
                    );
                    // A full request also implies permission for the principal.
                    // The proof model doesn't support custom argument scopes.
                    if scope.is_none() {
                        let optional = matches!(principal, Term::Read { default: None, .. });
                        self.predicate(Term::Authorized(Box::new(principal), optional));
                    }
                    self.auth_count += 1;
                }
                Write {
                    target,
                    keys,
                    value,
                } if self.write.is_none() && target.slot.class != StorageClass::Temporary => {
                    let keys = self.keys(c, &env, keys)?;
                    let value = self.expr(c, &env, value)?;
                    if self.write.is_some() {
                        return None;
                    }
                    let field = &target.name;
                    self.write = Some(self.claims.len());
                    self.claims
                        .push(Claim::store(field.clone(), keys.clone(), value));
                    if let [k] = keys.as_slice() {
                        self.add(
                            format!(
                                "unchanged_except({}, {})",
                                target.slot.path,
                                requirement(k, false)
                            ),
                            ClaimKind::Unchanged {
                                field: field.clone(),
                                except: Some(k.clone()),
                            },
                        );
                    }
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
                Do(value) if value.kind == Kind::Builtin(B::Upgrade) => {
                    let Kind::Local(id) = value.args[0].kind else {
                        return None;
                    };
                    let Term::Param(hash) = env.get(id.0)? else {
                        return None;
                    };
                    if self.upgrade.replace(hash.clone()).is_some() {
                        return None;
                    }
                }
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
        Some(Term::Literal("unit".into()))
    }
}

pub(super) fn summarize(c: &Contract, f: &Func) -> Option<Summary> {
    let mut env = Vec::new();
    for (p, t) in &f.params {
        if !t.is_integer() && !matches!(t, Type::Address | Type::Bool | Type::Fixed(32)) {
            return None;
        }
        env.push(Term::Param(p.clone()));
    }
    let mut summary = Summary {
        budget: 128,
        ..Default::default()
    };
    let result = summary.body(c, f, env)?;
    if let Some(hash) = summary.upgrade.take() {
        let index = f.params.iter().position(|(p, _)| p == &hash)?;
        summary.add(format!("upgraded_to({hash})"), ClaimKind::Upgrade(index));
        // The recorded request and the prover's permission check cannot
        // establish ordering. Keep that as a separate review requirement.
        if summary.auth_count == 1
            && let Some(auth) = summary
                .claims
                .iter()
                .find(|c| matches!(c.kind, ClaimKind::Authorized { scoped: None, .. }))
        {
            summary.claims.push(Claim {
                text: format!("{} before upgrade", auth.text),
                facet: ClaimFacet::BeforeUpgrade,
                ..auth.clone()
            });
        }
    }
    if let Some(i) = summary.write {
        let ClaimKind::Store { field, keys, value } = &summary.claims[i].kind else {
            unreachable!()
        };
        let growth = increments(f, field, keys, value);
        if f.output != Type::Void && value == &result {
            summary.claims[i] = Claim::store(field.clone(), keys.clone(), Term::Result);
        }
        summary.monotone = !growth.is_empty();
        summary.claims.extend(
            growth
                .into_iter()
                .map(|term| Claim::predicate(term, ClaimOrigin::Inferred, ClaimFacet::Growth)),
        );
    }
    if f.output != Type::Void {
        summary.predicate(binary(BinaryOp::Eq, Term::Result, result));
    }
    for (name, storage) in &c.storage {
        if summary.written_field() != Some(name.as_str()) {
            summary.add(
                format!("unchanged({})", storage.path),
                ClaimKind::Unchanged {
                    field: name.clone(),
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
