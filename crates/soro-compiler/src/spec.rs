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
}

impl ClaimOrigin {
    /// Display label used in `.spec.lock` comments and verification reports.
    pub fn label(self) -> &'static str {
        match self {
            Self::Explicit => "explicit",
            Self::Inferred => "inferred",
            Self::Fungible => "Fungible",
        }
    }
}

#[derive(Default)]
pub struct Checked {
    pub(crate) fungible: Option<Fungible>,
    pub rules: BTreeMap<String, Scenario>,
    pub invariants: Vec<(ClaimOrigin, Term)>,
    pub methods: BTreeMap<String, Vec<(ClaimOrigin, Term)>>,
}

pub(crate) struct Fungible {
    pub supply: Box<Term>,
    pub old_supply: Box<Term>,
}

impl Fungible {
    /// Profile selection and individual obligations must agree on the ABI.
    pub(crate) fn supports(f: &Func) -> bool {
        use Type::{Address, I128, MuxedAddress, U32};
        f.public
            && f.output == Type::Void
            && matches!(
                (f.name.as_str(), f.params.as_slice()),
                (
                    "transfer",
                    [(_, Address), (_, Address | MuxedAddress), (_, I128)]
                ) | (
                    "transfer_from",
                    [(_, Address), (_, Address), (_, Address), (_, I128)]
                ) | ("burn_from", [(_, Address), (_, Address), (_, I128)])
                    | ("burn" | "mint", [(_, Address), (_, I128)])
                    | ("approve", [(_, Address), (_, Address), (_, I128), (_, U32)])
            )
    }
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

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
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
        old: bool,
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

impl Term {
    pub(crate) fn contains_auth(&self) -> bool {
        self.any(&|t| matches!(t, Self::Authorized(..)))
    }

    pub(crate) fn any(&self, test: &impl Fn(&Term) -> bool) -> bool {
        test(self)
            || match self {
                Self::If(c, a, b) => c.any(test) || a.any(test) || b.any(test),
                Self::Present { keys, .. } => keys.iter().any(|k| k.any(test)),
                Self::Unary(_, t) | Self::Authorized(t, _) => t.any(test),
                Self::Binary(_, a, b) => a.any(test) || b.any(test),
                Self::Read { keys, default, .. } => {
                    keys.iter().chain(default.as_deref()).any(|k| k.any(test))
                }
                Self::Literal(_) | Self::Param(_) | Self::Result | Self::AddressField { .. } => {
                    false
                }
            }
    }
}

struct Context<'a> {
    aliases: Option<&'a [String]>,
    contract: &'a Contract,
    method: Option<&'a Func>,
    // Only these parameters exist before the first call of a named rule.
    pre_state: Option<&'a Func>,
}

// Observe a getter from the storage snapshot, without running its TTL renewal.
// Authored expressions and generated claims share the same checked layout.
struct Getter<'a> {
    method: &'a str,
    field: &'a str,
    storage: &'a Storage,
    fallback: String,
}

impl<'a> Getter<'a> {
    fn find(c: &'a Contract, name: &str) -> Option<Self> {
        let f = c.functions.iter().find(|f| f.public && f.name == name)?;
        let body = without_renewal(f);
        let result = single_return(&body)?;
        let [target, fallback] = result.args.as_slice() else {
            return None;
        };
        let (Kind::Read { name, .. }, Kind::Literal(literal)) = (&target.kind, &fallback.kind)
        else {
            return None;
        };
        if result.kind != Kind::Default
            || target.args.len() != f.params.len()
            || !target
                .args
                .iter()
                .enumerate()
                .all(|(i, k)| k.kind == Kind::Local(LocalId(i)) && k.args.is_empty())
            || !(fallback.ty == Type::Bool || fallback.ty.is_integer())
        {
            return None;
        }
        let (field, storage) = c.storage.get_key_value(name)?;
        Some(Self {
            method: &f.name,
            field,
            storage,
            fallback: literal.to_string(),
        })
    }

    fn read(&self, old: bool, keys: Vec<Term>) -> Term {
        Term::Read {
            old,
            name: self.field.into(),
            getter: Some(self.method.into()),
            keys,
            default: Some(Box::new(Term::Literal(self.fallback.clone()))),
        }
    }
}

impl Context<'_> {
    fn before(&self) -> Self {
        Self {
            method: self.pre_state.or(self.method),
            pre_state: None,
            ..*self
        }
    }

    // Keep the sign and explicit type together through constant substitution.
    // Only unsuffixed literals acquire a wire type from their use site.
    fn integer(&self, e: &Expr, old: bool) -> Result<Option<IntLit>> {
        let mut lit = match &e.kind {
            ExprKind::Int(lit) => lit.clone(),
            ExprKind::Ident(name) if let Some(lit) = self.contract.constants.get(name) => {
                lit.clone()
            }
            ExprKind::Call { name, args, .. }
                if name == "old"
                    && !old
                    && self.method.is_some()
                    && let [x] = args.as_slice() =>
            {
                return self.integer(x, true);
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                let Some(mut lit) = self.integer(operand, old)? else {
                    return Ok(None);
                };
                if lit.digits.starts_with('-') {
                    lit.digits.remove(0);
                } else if lit.digits != "0" {
                    lit.digits.insert(0, '-');
                }
                // The operand's spelling has already been checked. Negation
                // is mathematical; only inference and wire uses need the
                // result to fit the original suffix.
                return Ok(Some(lit));
            }
            _ => return Ok(None),
        };
        if let Some(ty) = &lit.suffix {
            lit.digits = crate::ir::integer_literal(&lit.digits, Some(ty), e.at)?
                .0
                .to_string();
        }
        Ok(Some(lit))
    }

    fn inferred_type(&self, e: &Expr) -> Result<Type> {
        if let Some(lit) = self.integer(e, false)? {
            return crate::ir::integer_literal(&lit.digits, lit.suffix.as_ref(), e.at)
                .map(|(_, ty)| ty);
        }
        let scope = self.method.unwrap();
        let ambiguous = || {
            (
                e.at,
                "ambiguous rule value; annotate the binding with `: Type`".into(),
            )
        };
        match &e.kind {
            ExprKind::Ident(name) => {
                if let Some((_, t)) = scope.params.iter().find(|(n, _)| n == name) {
                    return Ok(t.clone());
                }
                if name == "result" {
                    return Ok(scope.output.clone());
                }
                Err(ambiguous())
            }
            ExprKind::Bool(_)
            | ExprKind::StorageExists(_)
            | ExprKind::Unary {
                op: UnaryOp::Not, ..
            } => Ok(Type::Bool),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                let ty = self.inferred_type(operand)?;
                ty.is_signed().then_some(ty).ok_or_else(ambiguous)
            }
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
                for (literal, peer) in [(a, b), (b, a)] {
                    if let Some(IntLit {
                        digits,
                        suffix: None,
                    }) = self.integer(literal, false)?
                    {
                        let ty = self.inferred_type(peer)?;
                        if !ty.is_integer() {
                            return Err(ambiguous());
                        }
                        return crate::ir::integer_literal(&digits, Some(&ty), literal.at)
                            .map(|(_, ty)| ty);
                    }
                }
                let ty = self.inferred_type(a)?;
                (ty == self.inferred_type(b)?)
                    .then_some(ty)
                    .ok_or_else(ambiguous)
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
            ExprKind::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
                ("old", [x]) => self.before().inferred_type(x),
                ("wasm_low" | "wasm_high", [_]) => Ok(Type::U32),
                ("authorized", [_]) => Ok(Type::Bool),
                _ => Getter::find(self.contract, name)
                    .map(|g| g.storage.ty.clone())
                    .ok_or_else(ambiguous),
            },
            _ => Err(ambiguous()),
        }
    }

    fn step_term(&self, e: &Expr, sort: Sort) -> Result<Term> {
        let term = self.expect(e, false, sort)?;
        if term.contains_auth() {
            return Err((
                e.at,
                "authorized requires the final assertion of a rule with one call".into(),
            ));
        }
        Ok(term)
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
                    self.step_term(cond, Sort::Bool)?,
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
        let term = self.step_term(e, sort(ty, e.at)?)?;
        if self.wire_mismatch(e, &term, ty).is_some() {
            return Err(mismatch());
        }
        Ok(RuleValue::Expr(term))
    }

    // Predicates compare mathematical integers. A direct value passed to a
    // method or used as a ledger key also needs the declared Soroban tag.
    fn wire_mismatch(&self, e: &Expr, term: &Term, ty: &Type) -> Option<String> {
        // `old` changes the read state, leaving the type of its operand intact.
        let e = match &e.kind {
            ExprKind::Call { name, args, .. } if name == "old" => &args[0],
            _ => e,
        };
        let actual = match term {
            Term::Result => &self.method?.output,
            Term::Param(n) => &self.method?.params.iter().find(|(p, _)| p == n)?.1,
            Term::Read { name, default, .. } => {
                let actual = &self.contract.storage[name].ty;
                if actual == ty
                    && let ExprKind::StorageRead {
                        mode: ReadMode::Default(d),
                        ..
                    } = &e.kind
                {
                    return self.wire_mismatch(d, default.as_deref()?, ty);
                }
                actual
            }
            Term::If(_, yes, no) => {
                let ExprKind::If {
                    then_expr,
                    else_expr,
                    ..
                } = &e.kind
                else {
                    unreachable!()
                };
                return self
                    .wire_mismatch(then_expr, yes, ty)
                    .or_else(|| self.wire_mismatch(else_expr, no, ty));
            }
            Term::Literal(n) if ty.is_integer() => {
                if crate::ir::integer_literal(n, Some(ty), e.at).is_err() {
                    return Some(format!("out-of-range literal {n}"));
                }
                let lit = self
                    .integer(e, false)
                    .expect("checked specification literal")?;
                return lit
                    .suffix
                    .filter(|actual| actual != ty)
                    .map(|t| t.to_string());
            }
            _ => return None,
        };
        (actual != ty).then(|| actual.to_string())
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
                if let Some(found) = self.wire_mismatch(k, &key, t) {
                    return Err((k.at, format!("storage key requires {t}, found {found}")));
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

    fn getter(&self, at: usize, args: &[Expr], old: bool, name: &str) -> Result<(Sort, Term)> {
        let getter = Getter::find(self.contract, name).ok_or_else(|| {
            (
                at,
                format!("expected a public getter with a storage fallback, found {name}"),
            )
        })?;
        let keys = self.storage_keys(at, old, getter.field, args)?;
        Ok((sort(&getter.storage.ty, at)?, getter.read(old, keys)))
    }

    fn expr(&self, e: &Expr, old: bool) -> Result<(Sort, Term)> {
        let at = e.at;
        if let Some(lit) = self.integer(e, old)? {
            return Ok((Sort::Int, Term::Literal(lit.digits)));
        }
        let invalid = || {
            (
                at,
                format!("invalid specification expression: {:?}", e.kind),
            )
        };
        match &e.kind {
            ExprKind::Call { name, args, .. } => match (name.as_str(), args.as_slice()) {
                ("old", [x]) if !old && self.method.is_some() => self.before().expr(x, true),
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
                ("wasm_low" | "wasm_high", _) => Err((
                    at,
                    format!("{name} is a rule helper; use `call {name}(...)` to invoke a method"),
                )),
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
                if storage == "result" {
                    return Err((at, "specifications cannot select fields of `result`".into()));
                }
                let slot = self.contract.storage.get(storage).ok_or_else(invalid)?;
                if slot.class == StorageClass::Temporary
                    || !slot.indices.is_empty()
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
                    Term::AddressField {
                        old,
                        storage: storage.clone(),
                        field: field.clone(),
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
            ExprKind::Ident(name) => {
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
    let method = |name: &str| {
        c.functions
            .iter()
            .find(|f| f.name == name && Fungible::supports(f))
    };
    let Some(transfer) = method("transfer") else {
        return;
    };
    let from = &transfer.params[0].0;
    let getter = |name, indices: &[Type]| {
        Getter::find(c, name).filter(|g| {
            g.storage.class != StorageClass::Temporary
                && g.storage.ty == Type::I128
                && g.storage.indices == indices
        })
    };
    let Some(supply) = getter("total_supply", &[]) else {
        return;
    };
    let before = Box::new(supply.read(true, vec![]));
    let after = Box::new(supply.read(false, vec![]));
    checked.fungible = Some(Fungible {
        supply: after.clone(),
        old_supply: before.clone(),
    });
    checked.invariants.push((
        ClaimOrigin::Fungible,
        Term::Binary(
            BinaryOp::Ge,
            after.clone(),
            Box::new(Term::Literal("0".into())),
        ),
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
    let (Some(mint), Some(balance)) = (method("mint"), getter("balance", &[Type::Address])) else {
        return;
    };
    let (to, amount) = (&mint.params[0].0, &mint.params[1].0);
    // Use the resolved ABI parameter even if its name is reserved in specs.
    let credit = |view: &Getter, keys: Vec<Term>| {
        let sum = Term::Binary(
            BinaryOp::Add,
            Box::new(view.read(true, keys.clone())),
            Box::new(Term::Param(amount.clone())),
        );
        let equal = Term::Binary(
            BinaryOp::Eq,
            Box::new(view.read(false, keys)),
            Box::new(sum),
        );
        (ClaimOrigin::Fungible, equal)
    };
    checked.methods.insert(
        "mint".into(),
        vec![
            credit(&balance, vec![Term::Param(to.clone())]),
            credit(&supply, vec![]),
        ],
    );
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
    let conflicts = |name: &str| {
        Spec::reserved(name) || c.constants.contains_key(name) || c.storage.contains_key(name)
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
        let mut scope = before.clone();
        let mut calls = 0;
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
                    let term = ctx.step_term(e, Sort::Bool)?;
                    steps.push(RuleStep::Assume(term));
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
            let Some(f) = c.functions.iter().find(|f| {
                f.public
                    && if name == "init" {
                        f.name == "__constructor" && calls == 0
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
            calls += 1;
        }
        let ctx = Context {
            aliases: None,
            contract: c,
            method: Some(&scope),
            pre_state: Some(&before),
        };
        let goal = match &rule.goal {
            RuleGoal::Assert(e) if calls == 1 => {
                RuleGoal::Assert(ctx.expect(e, false, Sort::Bool)?)
            }
            RuleGoal::Assert(e) => RuleGoal::Assert(ctx.step_term(e, Sort::Bool)?),
            RuleGoal::Satisfy(e) => RuleGoal::Satisfy(ctx.step_term(e, Sort::Bool)?),
            RuleGoal::Reject => RuleGoal::Reject,
        };
        checked.rules.insert(
            id.clone(),
            ProofRule {
                at,
                params: rule.params.clone(),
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
