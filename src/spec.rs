//! Pure specification expressions. No executable Expr, implicit narrowing,
//! host calls or effects survive this boundary.
use crate::{Result, ir::integer, syntax::*};
use std::collections::BTreeMap;

/// Provenance of a contract guarantee claim.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClaimOrigin {
    /// Authored directly inside a contract `spec { ... }` block.
    Explicit,
    /// Inferred automatically from the contract implementation.
    Inferred,
    /// Standard SEP-41 / Fungible interface requirement.
    Fungible,
    /// OpenZeppelin Ownable profile requirement.
    Ownable,
    /// OpenZeppelin Pausable profile requirement.
    Pausable,
    /// Upgradeable contract profile requirement.
    Upgradeable,
}

impl ClaimOrigin {
    /// Display label used in `.spec.lock` comments and verification reports.
    pub fn label(self) -> &'static str {
        match self {
            Self::Explicit => "explicit",
            Self::Inferred => "inferred",
            Self::Fungible => "Fungible",
            Self::Ownable => "Ownable",
            Self::Pausable => "Pausable",
            Self::Upgradeable => "Upgradeable",
        }
    }
}

#[derive(Default)]
pub struct Checked {
    pub fungible: bool,
    pub rules: BTreeMap<String, Scenario>,
    pub invariants: Vec<(ClaimOrigin, Term)>,
    pub methods: BTreeMap<String, Vec<(ClaimOrigin, Term)>>,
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

pub type Scenario = ProofRule<Term, RuleValue>;

/// Values evaluated at a particular point in a rule, never in host specs.
#[derive(Clone, Debug, serde::Serialize)]
pub enum RuleValue {
    Expr(Term),
    If(Term, Box<RuleValue>, Box<RuleValue>),
    Storage {
        name: String,
        keys: Vec<RuleValue>,
        fallback: Option<Box<RuleValue>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub enum Term {
    Literal(String),
    Param(String),
    Result,
    If(Box<Term>, Box<Term>, Box<Term>),
    Present {
        old: bool,
        name: String,
        keys: Vec<Term>,
    },
    AddressField {
        storage: String,
        field: String,
    },
    OldAddressField {
        storage: String,
        field: String,
    },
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
    aliases: Option<&'a [String]>,
    contract: &'a Contract,
    method: Option<&'a Func>,
    // Only these parameters exist before the first call of a named rule.
    pre_state: Option<&'a Func>,
}

impl Context<'_> {
    fn inferred_type(&self, e: &Expr) -> Result<String> {
        let scope = self.method.unwrap();
        let ambiguous = || {
            (
                e.at,
                "ambiguous rule value; annotate the binding with `: Type`".into(),
            )
        };
        let op = self.contract.constants.get(&e.op).unwrap_or(&e.op).as_str();
        if let Some((_, t)) = scope.params.iter().find(|(n, _)| n == op) {
            return Ok(t.clone());
        }
        match (op, e.args.as_slice()) {
            ("result", []) => Ok(scope.output.clone()),
            ("read-default:", [key, _]) => self
                .contract
                .storage
                .get(key.op.trim_start_matches('#'))
                .map(|s| s.ty.clone())
                .ok_or_else(ambiguous),
            ("if:", [_, a, b]) | ("+" | "-" | "*", [a, b]) => {
                let x = self.inferred_type(a)?;
                let y = self.inferred_type(b)?;
                if x == y || b.op.bytes().all(|c| c.is_ascii_digit()) && integer(&x) {
                    Ok(x)
                } else if a.op.bytes().all(|c| c.is_ascii_digit()) && integer(&y) {
                    Ok(y)
                } else {
                    Err(ambiguous())
                }
            }
            ("neg:", [x]) => self.inferred_type(x),
            (
                "@present" | "true" | "false" | "!" | "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&"
                | "||",
                _,
            ) => Ok("bool".into()),
            (_, [])
                if op
                    .trim_start_matches('-')
                    .starts_with(|c: char| c.is_ascii_digit()) =>
            {
                crate::ir::integer_literal(op, e.at)?
                    .map(|t| t.to_string())
                    .ok_or_else(ambiguous)
            }
            _ => self
                .contract
                .functions
                .iter()
                .find(|f| op.strip_prefix('@') == Some(&f.name))
                .map(|f| f.output.clone())
                .ok_or_else(ambiguous),
        }
    }
    fn rule_argument(&self, arg: &Expr, ty: &str) -> Result<RuleValue> {
        // A direct Address binding is already a valid MuxedAddress Val
        // (tag 77). Keep storage keys and local initializers exact-typed.
        if ty == "MuxedAddress"
            && arg.args.is_empty()
            && self
                .method
                .unwrap()
                .params
                .iter()
                .any(|(name, actual)| *name == arg.op && actual == "Address")
        {
            return self.rule_value(arg, "Address");
        }
        self.rule_value(arg, ty)
    }

    fn rule_value(&self, e: &Expr, ty: &str) -> Result<RuleValue> {
        let mismatch = || (e.at, format!("rule value must have type {ty}"));
        let scope = self.method.unwrap();
        if let ("if:", [cond, yes, no]) = (e.op.as_str(), e.args.as_slice()) {
            return Ok(RuleValue::If(
                self.expect(cond, false, Sort::Bool)?,
                Box::new(self.rule_value(yes, ty)?),
                Box::new(self.rule_value(no, ty)?),
            ));
        }
        if let ("@present", [key]) | ("read-default:", [key, _]) =
            (e.op.as_str(), e.args.as_slice())
        {
            let name = key.op.trim_start_matches('#');
            let field = self
                .contract
                .storage
                .get(name)
                .ok_or_else(|| (key.at, format!("unknown storage {name}")))?;
            if field.class == 0 || key.args.len() != field.indices.len() {
                return Err((
                    key.at,
                    "expected non-temporary storage with matching indices".into(),
                ));
            }
            let fallback = e.args.get(1);
            if ty != fallback.map_or("bool", |_| field.ty.as_str()) {
                return Err(mismatch());
            }
            let keys = key
                .args
                .iter()
                .zip(&field.indices)
                .map(|(k, t)| self.rule_value(k, t))
                .collect::<Result<_>>()?;
            return Ok(RuleValue::Storage {
                name: name.into(),
                keys,
                fallback: fallback
                    .map(|v| self.rule_value(v, ty).map(Box::new))
                    .transpose()?,
            });
        }
        // Preserve opaque ABI values when forwarding parameters verbatim.
        if e.args.is_empty()
            && let Some((name, actual)) = scope.params.iter().find(|(n, _)| *n == e.op)
        {
            if actual != ty {
                return Err(mismatch());
            }
            return Ok(RuleValue::Expr(Term::Param(name.clone())));
        }
        let term = self.expect(e, false, sort(ty, e.at)?)?;
        let exact = match &term {
            Term::Result => scope.output == ty,
            Term::Read { name, .. } => self.contract.storage[name].ty == ty,
            Term::Literal(n) if integer(ty) => {
                let suffix = self
                    .contract
                    .constants
                    .get(&e.op)
                    .unwrap_or(&e.op)
                    .strip_prefix(n)
                    .unwrap_or("");
                (suffix.is_empty() || suffix == ty)
                    && match ty {
                        "u32" => n.parse::<u32>().is_ok(),
                        "i32" => n.parse::<i32>().is_ok(),
                        "u64" => n.parse::<u64>().is_ok(),
                        "i64" => n.parse::<i64>().is_ok(),
                        "i128" => n.parse::<i128>().is_ok(),
                        _ => false,
                    }
            }
            Term::Param(n) => scope.params.iter().any(|(p, t)| p == n && t == ty),
            Term::Authorized(..) => false,
            _ => true,
        };
        if !exact {
            return Err(mismatch());
        }
        Ok(RuleValue::Expr(term))
    }

    fn expect(&self, e: &Expr, old: bool, expected: Sort) -> Result<Term> {
        let (ty, term) = self.expr(e, old)?;
        if ty != expected {
            return Err((e.at, "specification type mismatch".into()));
        }
        Ok(term)
    }

    fn storage_keys(&self, at: usize, old: bool, name: &str, keys: &[Expr]) -> Result<Vec<Term>> {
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
        keys.iter()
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
            .collect()
    }

    fn read(
        &self,
        at: usize,
        old: bool,
        name: &str,
        keys: &[Expr],
        default: Option<&Expr>,
    ) -> Result<(Sort, Term)> {
        let keys = self.storage_keys(at, old, name, keys)?;
        let ty = sort(&self.contract.storage[name].ty, at)?;
        let (ty, default) = if let Some(value) = default {
            (ty, Some(Box::new(self.expect(value, old, ty)?)))
        } else if ty == Sort::Address {
            (Sort::OptionalAddress, None)
        } else {
            return Err((
                at,
                "use optional(location) ?? fallback for possibly absent storage".into(),
            ));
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
                format!("expected a public getter with a storage fallback, found {name}"),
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
        if ret.op != "return" || ret.args[0].op != "read-default:" || f.params.len() != e.args.len()
        {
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
        let op = self.contract.constants.get(&e.op).unwrap_or(&e.op).as_str();
        let invalid = || (at, format!("invalid specification expression: {op}"));
        match (op, e.args.as_slice()) {
            ("@old", [x]) if !old && self.method.is_some() => Context {
                aliases: self.aliases,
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
            ("if:", [cond, yes, no]) => {
                let cond = self.expect(cond, old, Sort::Bool)?;
                let (ty, yes) = self.expr(yes, old)?;
                if ty == Sort::OptionalAddress {
                    return Err((
                        at,
                        "use optional(location) ?? fallback for optional conditional values".into(),
                    ));
                }
                let no = self.expect(no, old, ty)?;
                Ok((ty, Term::If(Box::new(cond), Box::new(yes), Box::new(no))))
            }
            ("@present", [key]) if key.op.starts_with('#') || key.args.is_empty() => {
                let name = key.op.trim_start_matches('#');
                let keys = self.storage_keys(at, old, name, &key.args)?;
                Ok((
                    Sort::Bool,
                    Term::Present {
                        old,
                        name: name.into(),
                        keys,
                    },
                ))
            }
            (_, [base]) if op.starts_with('.') && base.args.is_empty() => {
                let storage = &base.op;
                let field = &op[1..];
                let slot = self.contract.storage.get(storage).ok_or_else(invalid)?;
                if slot.class == 0
                    || !slot.indices.is_empty()
                    || self
                        .method
                        .is_some_and(|m| m.params.iter().any(|(p, _)| p == storage))
                    || !self.contract.records.get(&slot.ty).is_some_and(|fields| {
                        fields
                            .iter()
                            .any(|(name, ty)| name == field && ty == "Address")
                    })
                {
                    return Err((
                        at,
                        "expected an Address field of unindexed non-temporary storage".into(),
                    ));
                }
                Ok((
                    Sort::OptionalAddress,
                    if old {
                        Term::OldAddressField {
                            storage: storage.clone(),
                            field: field.into(),
                        }
                    } else {
                        Term::AddressField {
                            storage: storage.clone(),
                            field: field.into(),
                        }
                    },
                ))
            }
            ("read-default:", [key, default]) if key.op.starts_with('#') || key.args.is_empty() => {
                self.read(
                    at,
                    old,
                    key.op.trim_start_matches('#'),
                    &key.args,
                    Some(default),
                )
            }
            ("@old" | "@authorized" | "read-default:" | "result", _) => Err(invalid()),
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
                if digits != op {
                    crate::ir::integer_literal(op, at)?;
                }
                Ok((Sort::Int, Term::Literal(digits.into())))
            }
            _ if op.starts_with('@') => self.getter(e, old, &op[1..]),
            (_, []) => {
                if let Some((name, ty)) = self.method.and_then(|f| {
                    let i = match self.aliases {
                        Some(names) => names.iter().position(|n| n == op),
                        None => f.params.iter().position(|(n, _)| n == op),
                    }?;
                    f.params.get(i)
                }) {
                    return Ok((sort(ty, at)?, Term::Param(name.clone())));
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
        aliases: None,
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
    checked.invariants.push((
        ClaimOrigin::Fungible,
        Term::Binary(">=".into(), now, Box::new(Term::Literal("0".into()))),
    ));
    checked
        .methods
        .entry("transfer".into())
        .or_default()
        .extend([
            (
                ClaimOrigin::Fungible,
                Term::Authorized(Box::new(Term::Param(from.clone())), false),
            ),
            (
                ClaimOrigin::Fungible,
                Term::Binary("==".into(), after, before),
            ),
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
        aliases: None,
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
        checked.methods.insert(
            "mint".into(),
            vec![
                (ClaimOrigin::Fungible, balance),
                (ClaimOrigin::Fungible, supply),
            ],
        );
    }
}

pub fn check(c: &Contract) -> Result<Checked> {
    let mut checked = Checked::default();
    fungible(c, &mut checked);
    let Some(spec) = &c.spec else {
        return Ok(checked);
    };
    let context = Context {
        aliases: None,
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
        let before = Func {
            name: id.clone(),
            public: false,
            view: false,
            imported: false,
            params: rule.params.clone(),
            output: "void".into(),
            throws: None,
            tuple_success: false,
            body: vec![],
            at,
        };
        let ctx = Context {
            aliases: None,
            contract: c,
            method: Some(&before),
            pre_state: None,
        };
        let assumptions = rule
            .assumptions
            .iter()
            .map(|e| ctx.expect(e, true, Sort::Bool))
            .collect::<Result<_>>()?;
        let mut scope = before.clone();
        let mut called = false;
        let mut steps = vec![];
        for step in &rule.steps {
            let ctx = Context {
                aliases: None,
                contract: c,
                method: Some(&scope),
                pre_state: Some(&before),
            };
            let variable = match step {
                RuleStep::Let { name, .. } => Some(name),
                RuleStep::Call { binding, .. } => binding.as_ref(),
            };
            if let Some(variable) = variable
                && (conflicts(variable) || scope.params.iter().any(|(p, _)| p == variable))
            {
                return Err((at, format!("duplicate or reserved rule binding {variable}")));
            }
            let (name, args, binding, annotation) = match step {
                RuleStep::Let { name, ty, value } => {
                    let inferred;
                    let ty = if ty.is_empty() {
                        inferred = ctx.inferred_type(value)?;
                        &inferred
                    } else {
                        ty
                    };
                    let value = ctx.rule_value(value, ty)?;
                    steps.push(RuleStep::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value,
                    });
                    scope.params.push((name.clone(), ty.clone()));
                    continue;
                }
                RuleStep::Call {
                    method,
                    args,
                    binding,
                    annotation,
                } => (method, args, binding, annotation),
            };
            if name == "init" && c.functions.iter().any(|f| f.public && f.name == "init") {
                return Err((
                    at,
                    "call init is reserved for deployment; rename the public init method".into(),
                ));
            }
            let Some(f) = c.functions.iter().find(|f| {
                f.public
                    && if name == "init" {
                        f.name == "__constructor" && !called
                    } else {
                        f.name == *name && name != "__constructor"
                    }
            }) else {
                return Err((at, format!("expected a public method for rule call {name}")));
            };
            if f.params.len() != args.len() {
                return Err((
                    at,
                    format!("rule arguments must match {name} parameter types"),
                ));
            }
            let args = args
                .iter()
                .zip(&f.params)
                .map(|(arg, (_, ty))| ctx.rule_argument(arg, ty))
                .collect::<Result<_>>()?;
            steps.push(RuleStep::Call {
                binding: binding.clone(),
                annotation: None,
                method: name.clone(),
                args,
            });
            if let Some(variable) = binding {
                if let Some(ty) = annotation
                    && ty != &f.output
                {
                    return Err((at, format!("expected {ty}, found {}", f.output)));
                }
                sort(&f.output, at)?;
                scope.params.push((variable.clone(), f.output.clone()));
            }
            scope.output.clone_from(&f.output);
            called = true;
        }
        let ctx = Context {
            aliases: None,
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
                steps,
                goal,
            },
        );
    }
    for clause in &spec.invariants {
        checked.invariants.push((
            ClaimOrigin::Explicit,
            context.expect(clause, false, Sort::Bool)?,
        ));
    }
    for (name, (at, params, clauses)) in &spec.methods {
        let Some(f) = c
            .functions
            .iter()
            .find(|f| f.public && &f.name == name && name != "__constructor")
        else {
            return Err((*at, format!("expected a public method for spec {name}")));
        };
        if params.len() != f.params.len()
            || params
                .iter()
                .enumerate()
                .any(|(i, n)| conflicts(n) || params[..i].contains(n))
        {
            return Err((
                *at,
                format!(
                    "spec parameters must match {name} in count and be distinct; result, constants and storage are reserved"
                ),
            ));
        }
        let context = Context {
            aliases: Some(params),
            contract: c,
            method: Some(f),
            pre_state: None,
        };
        checked.methods.entry(name.clone()).or_default().extend(
            clauses
                .iter()
                .map(|clause| {
                    Ok((
                        ClaimOrigin::Explicit,
                        context.expect(clause, false, Sort::Bool)?,
                    ))
                })
                .collect::<Result<Vec<_>>>()?,
        );
    }
    Ok(checked)
}
