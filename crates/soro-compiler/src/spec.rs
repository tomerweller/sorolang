//! Pure specification expressions. No executable Expr, implicit narrowing,
//! host calls or effects survive this boundary.
use crate::{
    Result,
    ir::{Contract, Expr as CheckedExpr, Func, Kind, Literal, LocalId, Op, Stmt, StorageRef, Type},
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
            && read
                .args
                .iter()
                .zip(keys)
                .all(|(a, b)| a.is_atom() && a.kind == b.kind)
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
    Unary(#[serde(serialize_with = "unary_token")] UnaryOp, Box<Term>),
    Binary(
        #[serde(serialize_with = "binary_token")] BinaryOp,
        Box<Term>,
        Box<Term>,
    ),
}

// Obligation digests in `.spec.lock` files bind these spellings.
fn unary_token<S: serde::Serializer>(op: &UnaryOp, s: S) -> std::result::Result<S::Ok, S::Error> {
    s.serialize_str(match op {
        UnaryOp::Not => "!",
        UnaryOp::Neg => "neg:",
    })
}

pub(crate) fn binary_token<S: serde::Serializer>(
    op: &BinaryOp,
    s: S,
) -> std::result::Result<S::Ok, S::Error> {
    s.serialize_str(op.token())
}

pub(crate) fn uses_result(t: &Term) -> bool {
    match t {
        Term::Result => true,
        Term::If(c, a, b) => uses_result(c) || uses_result(a) || uses_result(b),
        Term::Present { keys, .. } => keys.iter().any(uses_result),
        Term::Unary(_, t) | Term::Authorized(t, _) => uses_result(t),
        Term::Binary(_, a, b) => uses_result(a) || uses_result(b),
        Term::Read { keys, default, .. } => {
            keys.iter().any(uses_result) || default.as_deref().is_some_and(uses_result)
        }
        _ => false,
    }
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
        let is_unsuffixed_uint = |expr: &Expr| {
            matches!(
                &expr.kind,
                ExprKind::Int(IntLit {
                    digits,
                    suffix: None
                }) if !digits.starts_with('-')
            )
        };
        match &e.kind {
            ExprKind::Ident(name) => {
                if let Some(lit) = self.contract.constants.get(name.as_str()) {
                    return crate::ir::integer_literal(&lit.digits, lit.suffix.as_ref(), e.at)
                        .map(|(_, ty)| ty);
                }
                if let Some((_, t)) = scope.params.iter().find(|(n, _)| n == name) {
                    return Ok(t.clone());
                }
                if name == "result" {
                    return Ok(scope.output.clone());
                }
                Err(ambiguous())
            }
            ExprKind::Int(lit) => {
                crate::ir::integer_literal(&lit.digits, lit.suffix.as_ref(), e.at).map(|(_, ty)| ty)
            }
            ExprKind::Bool(_)
            | ExprKind::StorageExists(_)
            | ExprKind::Unary {
                op: UnaryOp::Not, ..
            } => Ok(Type::Bool),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => self.inferred_type(operand),
            ExprKind::StorageRead {
                target,
                mode: ReadMode::Default(_),
            } => self
                .contract
                .storage
                .get(&target.name)
                .map(|s| s.ty.clone())
                .ok_or_else(ambiguous),
            ExprKind::If {
                then_expr: a,
                else_expr: b,
                ..
            }
            | ExprKind::Binary {
                op: BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul,
                left: a,
                right: b,
            } => {
                let x = self.inferred_type(a)?;
                let y = self.inferred_type(b)?;
                if x == y || is_unsuffixed_uint(b) && x.is_integer() {
                    Ok(x)
                } else if is_unsuffixed_uint(a) && y.is_integer() {
                    Ok(y)
                } else {
                    Err(ambiguous())
                }
            }
            ExprKind::Binary {
                op:
                    BinaryOp::Eq
                    | BinaryOp::Ne
                    | BinaryOp::Lt
                    | BinaryOp::Le
                    | BinaryOp::Gt
                    | BinaryOp::Ge
                    | BinaryOp::And
                    | BinaryOp::Or,
                ..
            } => Ok(Type::Bool),
            ExprKind::Call { name, args, .. } => {
                if matches!(name.as_str(), "wasm_low" | "wasm_high") && args.len() == 1 {
                    return Ok(Type::U32);
                }
                self.contract
                    .functions
                    .iter()
                    .find(|f| f.name == *name)
                    .map(|f| f.output.clone())
                    .ok_or_else(ambiguous)
            }
            _ => Err(ambiguous()),
        }
    }
    fn rule_argument(&self, arg: &Expr, ty: &Type) -> Result<RuleValue> {
        // A direct Address binding is already a valid MuxedAddress Val
        // (tag 77). Keep storage keys and local initializers exact-typed.
        if *ty == Type::MuxedAddress
            && let ExprKind::Ident(arg_name) = &arg.kind
            && self
                .method
                .unwrap()
                .params
                .iter()
                .any(|(name, actual)| name == arg_name && *actual == Type::Address)
        {
            return self.rule_value(arg, &Type::Address);
        }
        self.rule_value(arg, ty)
    }

    fn rule_value(&self, e: &Expr, ty: &Type) -> Result<RuleValue> {
        let mismatch = || (e.at, format!("rule value must have type {ty}"));
        let scope = self.method.unwrap();
        match &e.kind {
            ExprKind::Call { name, args, .. }
                if matches!(name.as_str(), "wasm_low" | "wasm_high")
                    && let [arg] = args.as_slice() =>
            {
                let ExprKind::Ident(binding) = &arg.kind else {
                    return Err((
                        e.at,
                        "WASM word helpers expect a rule binding and return u32".into(),
                    ));
                };
                if *ty != Type::U32 || !scope.params.iter().any(|(n, _)| n == binding) {
                    return Err((
                        e.at,
                        "WASM word helpers expect a rule binding and return u32".into(),
                    ));
                }
                return Ok(RuleValue::Word {
                    binding: binding.clone(),
                    high: name == "wasm_high",
                });
            }
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                return Ok(RuleValue::If(
                    self.expect(cond, false, Sort::Bool)?,
                    Box::new(self.rule_value(then_expr, ty)?),
                    Box::new(self.rule_value(else_expr, ty)?),
                ));
            }
            ExprKind::StorageExists(target) => {
                return self.rule_storage(target, None, ty, mismatch);
            }
            ExprKind::StorageRead {
                target,
                mode: ReadMode::Default(fallback),
            } => {
                return self.rule_storage(target, Some(fallback), ty, mismatch);
            }
            // Preserve opaque ABI values when forwarding parameters verbatim.
            ExprKind::Ident(ident)
                if let Some((name, actual)) = scope.params.iter().find(|(n, _)| n == ident) =>
            {
                if actual != ty {
                    return Err(mismatch());
                }
                return Ok(RuleValue::Expr(Term::Param(name.clone())));
            }
            _ => (),
        }
        let term = self.expect(e, false, sort(ty, e.at)?)?;
        let exact = match &term {
            Term::Result => &scope.output == ty,
            Term::Read { name, .. } => &self.contract.storage[name].ty == ty,
            Term::Literal(n) if ty.is_integer() => {
                let suffix = match &e.kind {
                    ExprKind::Int(lit) => lit.suffix.as_ref(),
                    ExprKind::Ident(name) => self
                        .contract
                        .constants
                        .get(name.as_str())
                        .and_then(|c| c.suffix.as_ref()),
                    _ => None,
                };
                (suffix.is_none() || suffix == Some(ty))
                    && crate::ir::integer_literal(n, Some(ty), e.at).is_ok()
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

    fn rule_storage(
        &self,
        target: &StorageTarget,
        fallback: Option<&Expr>,
        ty: &Type,
        mismatch: impl Fn() -> (usize, String),
    ) -> Result<RuleValue> {
        let field = self
            .contract
            .storage
            .get(&target.name)
            .ok_or_else(|| (target.at, format!("unknown storage {}", target.name)))?;
        if field.class == StorageClass::Temporary || target.keys.len() != field.indices.len() {
            return Err((
                target.at,
                "expected non-temporary storage with matching indices".into(),
            ));
        }
        if fallback.map_or(*ty != Type::Bool, |_| ty != &field.ty) {
            return Err(mismatch());
        }
        let keys = target
            .keys
            .iter()
            .zip(&field.indices)
            .map(|(k, t)| self.rule_value(k, t))
            .collect::<Result<_>>()?;
        Ok(RuleValue::Storage {
            name: target.name.clone(),
            keys,
            fallback: fallback
                .map(|v| self.rule_value(v, ty).map(Box::new))
                .transpose()?,
        })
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
    fn getter(&self, at: usize, args: &[Expr], old: bool, name: &str) -> Result<(Sort, Term)> {
        let bad = || {
            (
                at,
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
            || f.params.len() != args.len()
            || target.args.len() != f.params.len()
            || !target
                .args
                .iter()
                .enumerate()
                .all(|(i, k)| k.kind == Kind::Local(LocalId(i)) && k.args.is_empty())
        {
            return Err(bad());
        }
        let Kind::Literal(literal) = &fallback.kind else {
            return Err(bad());
        };
        if !matches!(literal, Literal::Bool(_)) && literal.sign().is_none_or(|s| s.is_lt()) {
            return Err(bad());
        }
        let (field, slot) = target.storage();
        let keys = self.storage_keys(at, old, field, args)?;
        Ok((
            sort(&slot.ty, at)?,
            Term::Read {
                old,
                name: field.into(),
                getter: Some(name.into()),
                keys,
                default: Some(Box::new(Term::Literal(literal.to_string()))),
            },
        ))
    }

    fn expr(&self, e: &Expr, old: bool) -> Result<(Sort, Term)> {
        let at = e.at;
        let invalid = || {
            (
                at,
                format!("invalid specification expression: {:?}", e.kind),
            )
        };
        match &e.kind {
            ExprKind::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
                ("old", [x]) if !old && self.method.is_some() => Context {
                    aliases: self.aliases,
                    contract: self.contract,
                    method: self.pre_state.or(self.method),
                    pre_state: None,
                }
                .expr(x, true),
                ("authorized", [who]) if !old && self.method.is_some() => {
                    let (ty, who) = self.expr(who, false)?;
                    if !matches!(ty, Sort::Address | Sort::OptionalAddress) {
                        return Err((at, "authorized expects an address".into()));
                    }
                    Ok((
                        Sort::Bool,
                        Term::Authorized(Box::new(who), ty == Sort::OptionalAddress),
                    ))
                }
                ("old" | "authorized", _) => Err(invalid()),
                _ => self.getter(at, args, old, name),
            },
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let cond = self.expect(cond, old, Sort::Bool)?;
                let (ty, yes) = self.expr(then_expr, old)?;
                if ty == Sort::OptionalAddress {
                    return Err((
                        at,
                        "use read location ?? fallback for optional conditional values".into(),
                    ));
                }
                let no = self.expect(else_expr, old, ty)?;
                Ok((ty, Term::If(Box::new(cond), Box::new(yes), Box::new(no))))
            }
            ExprKind::StorageExists(target) => {
                let keys = self.storage_keys(at, old, &target.name, &target.keys)?;
                Ok((
                    Sort::Bool,
                    Term::Present {
                        old,
                        name: target.name.clone(),
                        keys,
                    },
                ))
            }
            ExprKind::StorageRead {
                target,
                mode: ReadMode::Default(default),
            } => self.read(at, old, &target.name, &target.keys, Some(default)),
            ExprKind::Member {
                base,
                name: field,
                args: None,
            } if let ExprKind::Ident(storage) = &base.kind => {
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
                            field: field.clone(),
                        }
                    } else {
                        Term::AddressField {
                            storage: storage.clone(),
                            field: field.clone(),
                        }
                    },
                ))
            }
            ExprKind::Unary { op, operand } => {
                let ty = match op {
                    UnaryOp::Not => Sort::Bool,
                    UnaryOp::Neg => Sort::Int,
                };
                Ok((
                    ty,
                    Term::Unary(*op, Box::new(self.expect(operand, old, ty)?)),
                ))
            }
            ExprKind::Binary { op, left, right } => {
                let (lhs, x) = self.expr(left, old)?;
                let out = match op {
                    BinaryOp::Eq | BinaryOp::Ne if lhs != Sort::OptionalAddress => Sort::Bool,
                    BinaryOp::And | BinaryOp::Or if lhs == Sort::Bool => Sort::Bool,
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul if lhs == Sort::Int => Sort::Int,
                    BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
                        if lhs == Sort::Int =>
                    {
                        Sort::Bool
                    }
                    _ => return Err(invalid()),
                };
                Ok((
                    out,
                    Term::Binary(*op, Box::new(x), Box::new(self.expect(right, old, lhs)?)),
                ))
            }
            ExprKind::Bool(b) => Ok((
                Sort::Bool,
                Term::Literal(if *b { "true" } else { "false" }.into()),
            )),
            ExprKind::Int(lit) => {
                if lit.suffix.is_some() {
                    crate::ir::integer_literal(&lit.digits, lit.suffix.as_ref(), at)?;
                }
                Ok((Sort::Int, Term::Literal(lit.digits.clone())))
            }
            ExprKind::Ident(name) => {
                if let Some(lit) = self.contract.constants.get(name.as_str()) {
                    if lit.suffix.is_some() {
                        crate::ir::integer_literal(&lit.digits, lit.suffix.as_ref(), at)?;
                    }
                    return Ok((Sort::Int, Term::Literal(lit.digits.clone())));
                }
                if name == "result" {
                    if !old && let Some(method) = self.method {
                        return Ok((sort(&method.output, at)?, Term::Result));
                    }
                    return Err(invalid());
                }
                if let Some((param, ty)) = self.method.and_then(|f| {
                    let i = match self.aliases {
                        Some(names) => names.iter().position(|n| n == name),
                        None => f.params.iter().position(|(n, _)| n == name),
                    }?;
                    f.params.get(i)
                }) {
                    return Ok((sort(ty, at)?, Term::Param(param.clone())));
                }
                if self.contract.storage.contains_key(name.as_str()) {
                    return self.read(at, old, name, &[], None);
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
    let getter = Expr::new(
        transfer.at,
        ExprKind::Call {
            name: "total_supply".into(),
            scope: CallScope::Local,
            args: vec![],
        },
    );
    let supply = |old| ctx.expect(&getter, old, Sort::Int).ok().map(Box::new);
    let (Some(before), Some(after), Some(now)) = (supply(true), supply(false), supply(false))
    else {
        return;
    };
    checked.fungible = true;
    checked.invariants.push((
        ClaimOrigin::Fungible,
        Term::Binary(BinaryOp::Ge, now, Box::new(Term::Literal("0".into()))),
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
                Term::Binary(BinaryOp::Eq, after, before),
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
    let balance = Expr::new(
        mint.at,
        ExprKind::Call {
            name: "balance".into(),
            scope: CallScope::Local,
            args: vec![Expr::new(mint.at, ExprKind::Ident(to.clone()))],
        },
    );
    let credit = |view: &Expr| {
        let before = ctx.expect(view, true, Sort::Int).ok()?;
        let after = ctx.expect(view, false, Sort::Int).ok()?;
        let sum = Term::Binary(
            BinaryOp::Add,
            Box::new(before),
            Box::new(Term::Param(amount.clone())),
        );
        Some(Term::Binary(BinaryOp::Eq, Box::new(after), Box::new(sum)))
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
                    steps.push(RuleStep::Assume(RuleValue::Expr(term)));
                    continue;
                }
                RuleStep::Symbolic { name, ty } => {
                    if !ty.valid(c) {
                        return Err((at, format!("unknown type `{ty}`")));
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

#[test]
fn operators_keep_the_spellings_bound_by_lock_digests() {
    let x = || Box::new(Term::Param("x".into()));
    for (op, token) in [(UnaryOp::Not, "!"), (UnaryOp::Neg, "neg:")] {
        assert_eq!(
            serde_json::to_value(Term::Unary(op, x())).unwrap(),
            serde_json::json!({"Unary": [token, {"Param": "x"}]})
        );
    }
    for (op, token) in [
        (BinaryOp::Add, "+"),
        (BinaryOp::Sub, "-"),
        (BinaryOp::Mul, "*"),
        (BinaryOp::Eq, "=="),
        (BinaryOp::Ne, "!="),
        (BinaryOp::Lt, "<"),
        (BinaryOp::Le, "<="),
        (BinaryOp::Gt, ">"),
        (BinaryOp::Ge, ">="),
        (BinaryOp::And, "&&"),
        (BinaryOp::Or, "||"),
    ] {
        assert_eq!(
            serde_json::to_value(Term::Binary(op, x(), x())).unwrap(),
            serde_json::json!({"Binary": [token, {"Param": "x"}, {"Param": "x"}]})
        );
    }
}
