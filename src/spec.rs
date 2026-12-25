//! Pure specification expressions. No executable Expr, implicit narrowing,
//! host calls or effects survive this boundary.
use crate::{
    Result,
    ir::{Contract, Expr as CheckedExpr, Func, Kind, LocalId, Op, Stmt, StorageRef, Type},
    syntax::*,
};
use std::{borrow::Cow, collections::BTreeMap};

/// A getter may renew the entry it returns, which never changes the value:
/// `if exists k { extend k ... }` before reading it, or
/// `let v = read k; if is_some(v) { extend k ... }; return v ?? default`.
/// Show either body as if it only read the entry.
pub(crate) fn without_renewal(f: &Func) -> Cow<'_, [Stmt]> {
    use StmtKind::*;
    // The guard, extension and returned read must all address the same entry.
    // A well-typed key or TTL can call a helper that changes storage or
    // requires authorization. Check all discarded operands, including nested ones.
    fn same_entry(read: &CheckedExpr, target: &StorageRef, keys: &[CheckedExpr]) -> bool {
        matches!(&read.kind, Kind::Read {slot, ..} if std::sync::Arc::ptr_eq(slot, &target.slot))
            && read.args.len() == keys.len()
            && read.args.iter().zip(keys).all(|(a, b)| {
                a.args.is_empty()
                    && b.args.is_empty()
                    && a.kind == b.kind
                    && match a.kind {
                        Kind::Local(_) => true,
                        Kind::Literal => a.op == b.op,
                        _ => false,
                    }
            })
    }
    fn renewal(stmt: &Stmt, read: &CheckedExpr, bound: Option<&CheckedExpr>) -> bool {
        let If {
            condition,
            then_body,
            else_body: None,
        } = &stmt.kind
        else {
            return false;
        };
        let [extend] = then_body.as_slice() else {
            return false;
        };
        let Extend {
            target: Some(target),
            keys,
            ttl,
        } = &extend.kind
        else {
            return false;
        };
        if !ttl.iter().all(crate::guarantees::skippable) || !same_entry(read, target, keys) {
            return false;
        }
        match (bound, &condition.kind, condition.args.as_slice()) {
            (None, Kind::Builtin(Op::Present), [key]) => same_entry(key, target, keys),
            (Some(source), Kind::Builtin(Op::IsSome), [arg]) => {
                arg.kind == source.kind && arg.args.is_empty()
            }
            _ => false,
        }
    }
    let body = f.body.as_slice();
    match body {
        [guard, ret]
            if let Return(result) = &ret.kind
                && result.kind == Kind::Default
                && let [read, _] = result.args.as_slice()
                && renewal(guard, read, None) =>
        {
            body[1..].into()
        }
        [bind, guard, ret]
            if let Let { value, .. } = &bind.kind
                && value.kind == Kind::Builtin(Op::Optional)
                && let [read] = value.args.as_slice()
                && let Return(result) = &ret.kind
                && result.kind == Kind::Builtin(Op::OrElse)
                && let [source, fallback] = result.args.as_slice()
                && source.kind == Kind::Local(LocalId(f.params.len()))
                && source.args.is_empty()
                && fallback.is_atom()
                && renewal(guard, read, Some(source)) =>
        {
            let mut result = result.clone();
            result.op = "read-default:".into();
            result.args[0] = read.clone();
            result.kind = Kind::Default;
            vec![Stmt {
                at: ret.at,
                kind: Return(result),
            }]
            .into()
        }
        _ => body.into(),
    }
}

/// Provenance of a contract guarantee claim.
#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize)]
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

fn sort(t: &Type, at: usize) -> Result<Sort> {
    match t {
        Type::Bool => Ok(Sort::Bool),
        Type::Address => Ok(Sort::Address),
        _ if t.is_integer() => Ok(Sort::Int),
        _ => Err((at, format!("unsupported specification type {t}"))),
    }
}

pub type Scenario = ProofRule<Term, RuleValue, Type>;

/// Values evaluated at a particular point in a rule, never in host specs.
#[derive(Clone, Debug, serde::Serialize)]
pub enum RuleValue {
    /// Inspect a tagged Soroban value without interpreting its object handle.
    Word {
        binding: String,
        high: bool,
    },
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
    fn inferred_type(&self, e: &Expr) -> Result<Type> {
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
            ("@wasm_low" | "@wasm_high", [_]) => Ok(Type::U32),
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
                if x == y || b.op.bytes().all(|c| c.is_ascii_digit()) && x.is_integer() {
                    Ok(x)
                } else if a.op.bytes().all(|c| c.is_ascii_digit()) && y.is_integer() {
                    Ok(y)
                } else {
                    Err(ambiguous())
                }
            }
            ("neg:", [x]) => self.inferred_type(x),
            (
                "exists:" | "true" | "false" | "!" | "==" | "!=" | "<" | ">" | "<=" | ">=" | "&&"
                | "||",
                _,
            ) => Ok(Type::Bool),
            (_, [])
                if op
                    .trim_start_matches('-')
                    .starts_with(|c: char| c.is_ascii_digit()) =>
            {
                crate::ir::integer_literal(op, e.at)?.ok_or_else(ambiguous)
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
    fn rule_argument(&self, arg: &Expr, ty: &Type) -> Result<RuleValue> {
        // A direct Address binding is already a valid MuxedAddress Val
        // (tag 77). Keep storage keys and local initializers exact-typed.
        if *ty == Type::MuxedAddress
            && arg.args.is_empty()
            && self
                .method
                .unwrap()
                .params
                .iter()
                .any(|(name, actual)| *name == arg.op && *actual == Type::Address)
        {
            return self.rule_value(arg, &Type::Address);
        }
        self.rule_value(arg, ty)
    }

    fn rule_value(&self, e: &Expr, ty: &Type) -> Result<RuleValue> {
        let mismatch = || (e.at, format!("rule value must have type {ty}"));
        let scope = self.method.unwrap();
        if let ("@wasm_low" | "@wasm_high", [arg]) = (e.op.as_str(), e.args.as_slice()) {
            if *ty != Type::U32
                || !arg.args.is_empty()
                || !scope.params.iter().any(|(name, _)| *name == arg.op)
            {
                return Err((
                    e.at,
                    "WASM word helpers expect a rule binding and return u32".into(),
                ));
            }
            return Ok(RuleValue::Word {
                binding: arg.op.clone(),
                high: e.op == "@wasm_high",
            });
        }
        if let ("if:", [cond, yes, no]) = (e.op.as_str(), e.args.as_slice()) {
            return Ok(RuleValue::If(
                self.expect(cond, false, Sort::Bool)?,
                Box::new(self.rule_value(yes, ty)?),
                Box::new(self.rule_value(no, ty)?),
            ));
        }
        if let ("exists:", [key]) | ("read-default:", [key, _]) = (e.op.as_str(), e.args.as_slice())
        {
            let name = key.op.trim_start_matches('#');
            let field = self
                .contract
                .storage
                .get(name)
                .ok_or_else(|| (key.at, format!("unknown storage {name}")))?;
            if field.class == StorageClass::Temporary || key.args.len() != field.indices.len() {
                return Err((
                    key.at,
                    "expected non-temporary storage with matching indices".into(),
                ));
            }
            crate::certora::support::key_capacity(field).map_err(|why| (key.at, why.into()))?;
            let fallback = e.args.get(1);
            if fallback.map_or(*ty != Type::Bool, |_| ty != &field.ty) {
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
            Term::Result => &scope.output == ty,
            Term::Read { name, .. } => &self.contract.storage[name].ty == ty,
            Term::Literal(n) if ty.is_integer() => {
                let suffix = self
                    .contract
                    .constants
                    .get(&e.op)
                    .unwrap_or(&e.op)
                    .strip_prefix(n)
                    .unwrap_or("");
                (suffix.is_empty() || Type::builtin(suffix).as_ref() == Some(ty))
                    && match ty {
                        Type::U32 => n.parse::<u32>().is_ok(),
                        Type::I32 => n.parse::<i32>().is_ok(),
                        Type::U64 => n.parse::<u64>().is_ok(),
                        Type::I64 => n.parse::<i64>().is_ok(),
                        Type::I128 => n.parse::<i128>().is_ok(),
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
        if field.class == StorageClass::Temporary {
            return Err((
                at,
                "temporary storage observations require expiry reasoning and are not supported in specifications"
                    .into(),
            ));
        }
        if field.indices.len() != keys.len() {
            return Err((at, "wrong number of storage keys".into()));
        }
        crate::certora::support::key_capacity(field).map_err(|why| (at, why.into()))?;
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
                "use read location ?? fallback for possibly absent storage".into(),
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

    // Recognize a getter structurally, not by its name, and never run its TTL
    // renewal during observation.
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
        let body = without_renewal(f);
        let result = single_return(&body).ok_or_else(bad)?;
        let [target, fallback] = result.args.as_slice() else {
            return Err(bad());
        };
        if result.kind != Kind::Default
            || !matches!(target.kind, Kind::Read { .. })
            || f.params.len() != e.args.len()
            || target.args.len() != f.params.len()
            || !target
                .args
                .iter()
                .enumerate()
                .all(|(i, k)| k.kind == Kind::Local(LocalId(i)) && k.args.is_empty())
            || fallback.kind != Kind::Literal
            || !fallback.args.is_empty()
            || !matches!(fallback.op.as_str(), "true" | "false")
                && !fallback.op.starts_with(|c: char| c.is_ascii_digit())
        {
            return Err(bad());
        }
        let (field, slot) = target.storage();
        let keys = self.storage_keys(e.at, old, field, &e.args)?;
        // The getter's literal has already been checked against the slot.
        // Specification integers use mathematical digits without a suffix.
        let literal = if fallback.ty.is_integer() {
            fallback.op.split(['u', 'i']).next().unwrap()
        } else {
            &fallback.op
        };
        Ok((
            sort(&slot.ty, e.at)?,
            Term::Read {
                old,
                name: field.into(),
                getter: Some(name.into()),
                keys,
                default: Some(Box::new(Term::Literal(literal.into()))),
            },
        ))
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
                        "use read location ?? fallback for optional conditional values".into(),
                    ));
                }
                let no = self.expect(no, old, ty)?;
                Ok((ty, Term::If(Box::new(cond), Box::new(yes), Box::new(no))))
            }
            ("exists:", [key]) if key.op.starts_with('#') || key.args.is_empty() => {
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
                if slot.class == StorageClass::Temporary
                    || !slot.indices.is_empty()
                    || self
                        .method
                        .is_some_and(|m| m.params.iter().any(|(p, _)| p == storage))
                    || !self.contract.record(&slot.ty).is_some_and(|fields| {
                        fields
                            .iter()
                            .any(|(name, ty)| name == field && *ty == Type::Address)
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
    if *ty != Type::Address
        || *amount != Type::I128
        || !c
            .functions
            .iter()
            .any(|f| f.name == "total_supply" && f.output == Type::I128)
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
        annotation: None,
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
        .find(|f| f.public && f.name == "mint" && f.output == Type::Void)
    else {
        return;
    };
    let [(to, recipient_ty), (amount, amount_ty)] = mint.params.as_slice() else {
        return;
    };
    if *recipient_ty != Type::Address
        || *amount_ty != Type::I128
        || !c.functions.iter().any(|f| {
            f.name == "balance"
                && f.output == Type::I128
                && matches!(f.params.as_slice(), [(_, t)] if *t == Type::Address)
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
            annotation: None,
        }],
        at: mint.at,
        annotation: None,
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
    use crate::certora::support::{WIDE_ABI, term_support, unsupported_integer, uses_result};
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
            if unsupported_integer(ty) {
                return Err((at, format!("rule {id}: {WIDE_ABI}")));
            }
            if !matches!(
                ty,
                Type::Bytes | Type::Fixed(32) | Type::String | Type::Symbol | Type::MuxedAddress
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
            output: Type::Void,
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
        let assumptions: Vec<Term> = rule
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
                RuleStep::Assume(_) => None,
                RuleStep::Symbolic { name, .. } => Some(name),
                RuleStep::Let { name, .. } => Some(name),
                RuleStep::Call { binding, .. } => binding.as_ref(),
            };
            if let Some(variable) = variable
                && (conflicts(variable) || scope.params.iter().any(|(p, _)| p == variable))
            {
                return Err((at, format!("duplicate or reserved rule binding {variable}")));
            }
            let (name, args, binding, annotation) = match step {
                RuleStep::Assume(e) => {
                    let term = ctx.expect(e, false, Sort::Bool)?;
                    term_support(c, &term).map_err(|why| (e.at, format!("rule {id}: {why}")))?;
                    steps.push(RuleStep::Assume(RuleValue::Expr(term)));
                    continue;
                }
                RuleStep::Symbolic { name, ty } => {
                    if !crate::certora::supports_input(ty) {
                        return Err((
                            at,
                            format!("unsupported symbolic input type {ty}; use a host test"),
                        ));
                    }
                    scope.params.push((name.clone(), ty.clone()));
                    steps.push(RuleStep::Symbolic {
                        name: name.clone(),
                        ty: ty.clone(),
                    });
                    continue;
                }
                RuleStep::Let { name, ty, value } => {
                    let ty = match ty {
                        Some(ty) => ty.clone(),
                        None => ctx.inferred_type(value)?,
                    };
                    let value = ctx.rule_value(value, &ty)?;
                    steps.push(RuleStep::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        value,
                    });
                    scope.params.push((name.clone(), ty));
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
        let goal_term = match &goal {
            RuleGoal::Assert(t) | RuleGoal::Satisfy(t) => Some(t),
            RuleGoal::Reject => None,
        };
        for term in assumptions.iter().chain(goal_term) {
            term_support(c, term).map_err(|why| (at, format!("rule {id}: {why}")))?;
        }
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
        let term = context.expect(clause, false, Sort::Bool)?;
        term_support(c, &term).map_err(|why| (clause.at, format!("invariant: {why}")))?;
        checked.invariants.push((ClaimOrigin::Explicit, term));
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
                    let term = context.expect(clause, false, Sort::Bool)?;
                    if f.params.iter().any(|(_, ty)| unsupported_integer(ty))
                        || (unsupported_integer(&f.output) && uses_result(&term))
                    {
                        return Err((clause.at, format!("spec {name}: {WIDE_ABI}")));
                    }
                    term_support(c, &term)
                        .map_err(|why| (clause.at, format!("spec {name}: {why}")))?;
                    Ok((ClaimOrigin::Explicit, term))
                })
                .collect::<Result<Vec<_>>>()?,
        );
    }
    Ok(checked)
}
