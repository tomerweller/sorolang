//! Pure specification expressions. No executable Expr, implicit narrowing,
//! host calls or effects survive this boundary.
use crate::{Result, ir::integer, syntax::*};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Checked {
    pub fungible: bool,
    pub rules: BTreeMap<String, ProofRule<Term>>,
    pub invariants: Vec<Term>,
    pub methods: BTreeMap<String, Vec<Term>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Int,
    Bool,
    Address,
    OptionalAddress,
}

fn sort(t: &str, at: usize) -> Result<Sort> {
    match t {
        "bool" => Ok(Sort::Bool),
        "Address" => Ok(Sort::Address),
        _ if integer(t) => Ok(Sort::Int),
        _ => Err((at, format!("unsupported specification type {t}"))),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Literal(String),
    Param(String),
    Result,
    Read {
        old: bool,
        name: String,
        getter: Option<String>,
        keys: Vec<Term>,
        default: Option<Box<Term>>,
    },
    Authorized(Box<Term>, bool),
    Unary(String, Box<Term>),
    Binary(String, Box<Term>, Box<Term>),
}

struct Context<'a> {
    contract: &'a Contract,
    method: Option<&'a Func>,
    // Only these parameters exist before the first call of a named rule.
    pre_state: Option<&'a Func>,
}

impl Context<'_> {
    fn expect(&self, e: &Expr, old: bool, expected: Sort) -> Result<Term> {
        let (ty, term) = self.expr(e, old)?;
        if ty != expected {
            return Err((e.at, "specification type mismatch".into()));
        }
        Ok(term)
    }

    fn read(
        &self,
        at: usize,
        old: bool,
        name: &str,
        keys: &[Expr],
        default: Option<&Expr>,
    ) -> Result<(Sort, Term)> {
        let Some(field) = self.contract.storage.get(name) else {
            return Err((at, format!("unknown storage {name}")));
        };
        if field.class == 0 {
            return Err((
                at,
                "temporary storage observations require expiry reasoning and are not supported in specifications"
                    .into(),
            ));
        }
        if field.indices.len() != keys.len() {
            return Err((at, "wrong number of storage keys".into()));
        }
        let keys = keys
            .iter()
            .zip(&field.indices)
            .map(|(k, t)| {
                let key = self.expect(k, old, sort(t, at)?)?;
                // Integer comparisons are mathematical, but ledger keys include
                // the concrete Soroban tag. Never reuse a differently tagged Val.
                if let Term::Param(name) = &key
                    && let Some((_, actual)) = self
                        .method
                        .and_then(|f| f.params.iter().find(|(n, _)| n == name))
                    && actual != t
                {
                    return Err((
                        k.at,
                        format!("storage key {name} requires {t}, found {actual}"),
                    ));
                }
                Ok(key)
            })
            .collect::<Result<_>>()?;
        let ty = sort(&field.ty, at)?;
        let (ty, default) = if let Some(value) = default {
            (ty, Some(Box::new(self.expect(value, old, ty)?)))
        } else if ty == Sort::Address {
            (Sort::OptionalAddress, None)
        } else {
            return Err((at, "use read_or for possibly absent storage".into()));
        };
        Ok((
            ty,
            Term::Read {
                old,
                name: name.into(),
                getter: None,
                keys,
                default,
            },
        ))
    }

    // Recognize a getter structurally, not by its name. A guarded TTL renewal
    // does not affect the returned balance; never run it during observation.
    fn getter(&self, e: &Expr, old: bool, name: &str) -> Result<(Sort, Term)> {
        let bad = || {
            (
                e.at,
                format!("expected a public read_or getter, found {name}"),
            )
        };
        let f = self
            .contract
            .functions
            .iter()
            .find(|f| f.public && f.name == name)
            .ok_or_else(bad)?;
        let Some((ret, prefix)) = f.body.split_last() else {
            return Err(bad());
        };
        if ret.op != "return" || ret.args[0].op != "@read_or" || f.params.len() != e.args.len() {
            return Err(bad());
        }
        let target = &ret.args[0].args[0];
        let fallback = &ret.args[0].args[1];
        if !prefix.is_empty()
            && !matches!(prefix, [guard, renew, end]
            if guard.op == "$if" && guard.args[0].op == "@present"
                && renew.op == "extend" && end.op == "$end")
        {
            return Err(bad());
        }
        if target.args.len() != f.params.len()
            || !target
                .args
                .iter()
                .zip(&f.params)
                .all(|(k, (p, _))| k.op == *p && k.args.is_empty())
            || !matches!(fallback.op.as_str(), "true" | "false")
                && !fallback.op.starts_with(|c: char| c.is_ascii_digit())
        {
            return Err(bad());
        }
        let (ty, mut read) = self.read(
            e.at,
            old,
            target.op.trim_start_matches('#'),
            &e.args,
            Some(fallback),
        )?;
        if let Term::Read { getter, .. } = &mut read {
            *getter = Some(name.into());
        }
        Ok((ty, read))
    }

    fn expr(&self, e: &Expr, old: bool) -> Result<(Sort, Term)> {
        let at = e.at;
        let op = e.op.as_str();
        let invalid = || (at, format!("invalid specification expression: {op}"));
        match (op, e.args.as_slice()) {
            ("@old", [x]) if !old && self.method.is_some() => Context {
                contract: self.contract,
                method: self.pre_state.or(self.method),
                pre_state: None,
            }
            .expr(x, true),
            ("result", []) if !old && self.method.is_some() => {
                Ok((sort(&self.method.unwrap().output, at)?, Term::Result))
            }
            ("@authorized", [who]) if !old && self.method.is_some() => {
                let (ty, who) = self.expr(who, false)?;
                if !matches!(ty, Sort::Address | Sort::OptionalAddress) {
                    return Err((at, "authorized expects an address".into()));
                }
                Ok((
                    Sort::Bool,
                    Term::Authorized(Box::new(who), ty == Sort::OptionalAddress),
                ))
            }
            ("@read_or", [key, default]) if key.op.starts_with('#') || key.args.is_empty() => self
                .read(
                    at,
                    old,
                    key.op.trim_start_matches('#'),
                    &key.args,
                    Some(default),
                ),
            ("@old" | "@authorized" | "@read_or" | "result", _) => Err(invalid()),
            ("!" | "neg:", [x]) => {
                let ty = if op == "!" { Sort::Bool } else { Sort::Int };
                Ok((
                    ty,
                    Term::Unary(op.into(), Box::new(self.expect(x, old, ty)?)),
                ))
            }
            ("+" | "-" | "*" | "<" | "<=" | ">" | ">=" | "==" | "!=" | "&&" | "||", [x, y]) => {
                let (lhs, x) = self.expr(x, old)?;
                let out = match op {
                    "==" | "!=" if lhs != Sort::OptionalAddress => Sort::Bool,
                    "&&" | "||" if lhs == Sort::Bool => Sort::Bool,
                    "+" | "-" | "*" if lhs == Sort::Int => Sort::Int,
                    "<" | "<=" | ">" | ">=" if lhs == Sort::Int => Sort::Bool,
                    _ => return Err(invalid()),
                };
                Ok((
                    out,
                    Term::Binary(op.into(), Box::new(x), Box::new(self.expect(y, old, lhs)?)),
                ))
            }
            ("true" | "false", []) => Ok((Sort::Bool, Term::Literal(op.into()))),
            (_, [])
                if op
                    .trim_start_matches('-')
                    .starts_with(|c: char| c.is_ascii_digit()) =>
            {
                let digits = op.split(['u', 'i']).next().unwrap();
                Ok((Sort::Int, Term::Literal(digits.into())))
            }
            _ if op.starts_with('@') => self.getter(e, old, &op[1..]),
            (_, []) => {
                if let Some((_, ty)) = self
                    .method
                    .and_then(|f| f.params.iter().find(|(n, _)| n == op))
                {
                    return Ok((sort(ty, at)?, Term::Param(op.into())));
                }
                if self.contract.storage.contains_key(op) {
                    return self.read(at, old, op, &[], None);
                }
                Err(invalid())
            }
            _ => Err(invalid()),
        }
    }
}

// A group name selects proof obligations, never assumptions. Only match
// fresh deployments with a directly observable supply, not migrations.
fn fungible(c: &Contract, checked: &mut Checked) {
    if !c.exports_sep41 || !c.functions.iter().any(|f| f.name == "__constructor") {
        return;
    }
    let Some(transfer) = c
        .functions
        .iter()
        .find(|f| f.public && f.name == "transfer")
    else {
        return;
    };
    let [(from, ty), _, (_, amount)] = transfer.params.as_slice() else {
        return;
    };
    if ty != "Address"
        || amount != "i128"
        || !c
            .functions
            .iter()
            .any(|f| f.name == "total_supply" && f.output == "i128")
    {
        return;
    }
    let ctx = Context {
        contract: c,
        method: Some(transfer),
        pre_state: None,
    };
    let getter = Expr {
        op: "@total_supply".into(),
        args: vec![],
        at: transfer.at,
        info: None,
    };
    let supply = |old| ctx.expect(&getter, old, Sort::Int).ok().map(Box::new);
    let (Some(before), Some(after), Some(now)) = (supply(true), supply(false), supply(false))
    else {
        return;
    };
    checked.fungible = true;
    checked.invariants.push(Term::Binary(
        ">=".into(),
        now,
        Box::new(Term::Literal("0".into())),
    ));
    checked
        .methods
        .entry("transfer".into())
        .or_default()
        .extend([
            Term::Authorized(Box::new(Term::Param(from.clone())), false),
            Term::Binary("==".into(), after, before),
        ]);

    // Minting is an optional extension, not part of SEP-41. Select its
    // obligations by the public API, independently of what the body credits.
    let Some(mint) = c
        .functions
        .iter()
        .find(|f| f.public && f.name == "mint" && f.output == "void")
    else {
        return;
    };
    let [(to, recipient_ty), (amount, amount_ty)] = mint.params.as_slice() else {
        return;
    };
    if recipient_ty != "Address"
        || amount_ty != "i128"
        || !c.functions.iter().any(|f| {
            f.name == "balance"
                && f.output == "i128"
                && matches!(f.params.as_slice(), [(_, t)] if t == "Address")
        })
    {
        return;
    }
    let ctx = Context {
        contract: c,
        method: Some(mint),
        pre_state: None,
    };
    let balance = Expr {
        op: "@balance".into(),
        args: vec![Expr {
            op: to.clone(),
            args: vec![],
            at: mint.at,
            info: None,
        }],
        at: mint.at,
        info: None,
    };
    let credit = |view: &Expr| {
        let before = ctx.expect(view, true, Sort::Int).ok()?;
        let after = ctx.expect(view, false, Sort::Int).ok()?;
        let sum = Term::Binary(
            "+".into(),
            Box::new(before),
            Box::new(Term::Param(amount.clone())),
        );
        Some(Term::Binary("==".into(), Box::new(after), Box::new(sum)))
    };
    if let (Some(balance), Some(supply)) = (credit(&balance), credit(&getter)) {
        checked.methods.insert("mint".into(), vec![balance, supply]);
    }
}

pub fn check(c: &Contract) -> Result<Checked> {
    let mut checked = Checked::default();
    fungible(c, &mut checked);
    let Some(spec) = &c.spec else {
        return Ok(checked);
    };
    let context = Context {
        contract: c,
        method: None,
        pre_state: None,
    };
    let reserved = |name: &str| name == "result" || crate::ir::reserved(name);
    let conflicts = |name: &str| {
        reserved(name) || c.constants.contains_key(name) || c.storage.contains_key(name)
    };
    for (id, rule) in &spec.rules {
        let at = rule.at;
        if rule.params.iter().any(|(name, _)| conflicts(name)) {
            return Err((
                at,
                "rule parameters cannot shadow reserved names, constants or storage".into(),
            ));
        }
        for (_, ty) in &rule.params {
            if !matches!(
                ty.as_str(),
                "Bytes" | "Bytes32" | "String" | "Symbol" | "MuxedAddress"
            ) {
                sort(ty, at)?;
            }
        }
        let mut last = None;
        let mut bindings = rule.params.clone();
        for RuleCall {
            method: name,
            args,
            binding,
        } in &rule.calls
        {
            if name == "init" && c.functions.iter().any(|f| f.public && f.name == "init") {
                return Err((
                    at,
                    "call init is reserved for deployment; rename the public init method".into(),
                ));
            }
            let Some(f) = c.functions.iter().find(|f| {
                f.public
                    && if name == "init" {
                        f.name == "__constructor" && last.is_none()
                    } else {
                        f.name == *name && name != "__constructor"
                    }
            }) else {
                return Err((at, format!("expected a public method for rule call {name}")));
            };
            if f.params.len() != args.len()
                || args
                    .iter()
                    .zip(&f.params)
                    .any(|(arg, (_, ty))| !bindings.iter().any(|(p, t)| p == arg && t == ty))
            {
                return Err((
                    at,
                    format!("rule arguments must match {name} parameter types"),
                ));
            }
            if let Some(variable) = binding {
                if conflicts(variable) || bindings.iter().any(|(p, _)| p == variable) {
                    return Err((at, format!("duplicate or reserved rule binding {variable}")));
                }
                sort(&f.output, at)?;
                bindings.push((variable.clone(), f.output.clone()));
            }
            last = Some(f);
        }
        let mut scope = last.unwrap().clone();
        scope.params.clone_from(&rule.params);
        let ctx = Context {
            contract: c,
            method: Some(&scope),
            pre_state: None,
        };
        // Pre-state context excludes result, nested old and post-call auth.
        let assumptions = rule
            .assumptions
            .iter()
            .map(|e| ctx.expect(e, true, Sort::Bool))
            .collect::<Result<_>>()?;
        let before = scope.clone();
        scope.params = bindings;
        let ctx = Context {
            contract: c,
            method: Some(&scope),
            pre_state: Some(&before),
        };
        let goal = match &rule.goal {
            RuleGoal::Assert(e) => RuleGoal::Assert(ctx.expect(e, false, Sort::Bool)?),
            RuleGoal::Satisfy(e) => RuleGoal::Satisfy(ctx.expect(e, false, Sort::Bool)?),
            RuleGoal::Reject => RuleGoal::Reject,
        };
        checked.rules.insert(
            id.clone(),
            ProofRule {
                at,
                params: rule.params.clone(),
                assumptions,
                calls: rule.calls.clone(),
                goal,
            },
        );
    }
    for clause in &spec.invariants {
        checked
            .invariants
            .push(context.expect(clause, false, Sort::Bool)?);
    }
    for (name, (at, params, clauses)) in &spec.methods {
        let Some(f) = c
            .functions
            .iter()
            .find(|f| f.public && &f.name == name && name != "__constructor")
        else {
            return Err((*at, format!("expected a public method for spec {name}")));
        };
        if !params.iter().eq(f.params.iter().map(|(n, _)| n)) || params.iter().any(|n| reserved(n))
        {
            return Err((
                *at,
                format!(
                    "spec parameters must match {name} in order; result is reserved, as are true and false"
                ),
            ));
        }
        let context = Context {
            contract: c,
            method: Some(f),
            pre_state: None,
        };
        checked.methods.entry(name.clone()).or_default().extend(
            clauses
                .iter()
                .map(|clause| context.expect(clause, false, Sort::Bool))
                .collect::<Result<Vec<_>>>()?,
        );
    }
    Ok(checked)
}
