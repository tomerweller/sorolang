//! Context-dependent literals and collection expressions. Resolve these before
//! lowering so the backend sees the same operations as for named built-ins.
use super::{expressions::is_word, *};

#[derive(Clone, Copy)]
pub(crate) enum LiteralContext {
    Contract,
    Test { some_is_declared: bool },
}

pub(crate) fn context(e: &mut syntax::Expr, want: &Type, mode: LiteralContext) {
    let apply = |expr: &mut syntax::Expr, ty: &Type| context(expr, ty, mode);
    match &mut e.kind {
        // Tests pass unit directly to the host. Contract expressions need
        // the Any-typed operation even inside a collection or branch.
        ExprKind::Ident(name)
            if name == "unit" && *want == Type::Val && matches!(mode, LiteralContext::Contract) =>
        {
            e.kind = ExprKind::NamespacedCall {
                ns: Namespace::Interop,
                name: "void_val".into(),
                args: vec![],
            };
        }
        ExprKind::Int(lit) if lit.suffix.is_none() && want.is_integer() && *want != Type::U32 => {
            lit.suffix = Some(want.clone());
        }
        ExprKind::Unary {
            op: UnaryOp::Neg,
            operand,
        } if want.is_signed() => {
            if let ExprKind::Int(IntLit {
                digits,
                suffix: None,
            }) = &operand.kind
            {
                e.kind = ExprKind::Int(IntLit {
                    digits: format!("-{digits}"),
                    suffix: Some(want.clone()),
                });
            } else {
                apply(operand, want);
            }
        }
        ExprKind::None(annotation) if matches!(want, Type::Optional(_)) => {
            *annotation = Some(Box::new(want.clone()));
        }
        ExprKind::Vec { items, annotation } => {
            if items.is_empty() {
                if want.item().is_some() {
                    *annotation = Some(Box::new(want.clone()));
                }
            } else if let Some(t) = want.item() {
                for item in items {
                    apply(item, t);
                }
            }
        }
        ExprKind::Map {
            entries,
            annotation,
        } if let Some((key, value)) = want.entries() => {
            *annotation = Some(Box::new(want.clone()));
            for (k, v) in entries {
                apply(k, key);
                apply(v, value);
            }
        }
        ExprKind::Tuple(items) if let Type::Tuple(fields) = want => {
            for (item, ty) in items.iter_mut().zip(fields) {
                apply(item, ty);
            }
        }
        ExprKind::Call {
            name,
            scope: CallScope::Local | CallScope::Builtin,
            args,
        } if !matches!(
            mode,
            LiteralContext::Test {
                some_is_declared: true
            }
        ) && name == "some"
            && args.len() == 1
            && let Type::Optional(t) = want =>
        {
            apply(&mut args[0], t);
        }
        ExprKind::If {
            then_expr,
            else_expr,
            ..
        } => {
            apply(then_expr, want);
            apply(else_expr, want);
        }
        ExprKind::Match { arms, .. } => {
            for arm in arms {
                apply(&mut arm.body, want);
            }
        }
        ExprKind::Bind { body, .. } => apply(body, want),
        ExprKind::Demand { value, .. } => {
            apply(value, &want.clone().optional());
        }
        ExprKind::Default { value, fallback } => {
            apply(value, &want.clone().optional());
            apply(fallback, want);
        }
        _ => (),
    }
}

impl Checker<'_> {
    pub(super) fn check_bind(
        &mut self,
        at: usize,
        name: &str,
        value: &mut syntax::Expr,
        body: &mut syntax::Expr,
    ) -> Result<Expr> {
        let value = self.value(value)?;
        let id = self.bind(name, value.ty.clone(), at)?;
        let body = self.value(body)?;
        self.locals.remove(name);
        Ok(Expr::new(
            at,
            Kind::Builtin(Op::Bind(id)),
            body.ty.clone(),
            vec![value, body],
        ))
    }

    pub(super) fn check_authorize(
        &mut self,
        at: usize,
        method: &str,
        target: &syntax::Expr,
        args: &[syntax::Expr],
    ) -> Result<Expr> {
        let iface = self
            .c
            .interfaces
            .get(method)
            .ok_or_else(|| (at, format!("unknown interface method {method}")))?;
        let field = |name: &str, value: syntax::Expr| {
            syntax::Expr::new(
                at,
                ExprKind::FieldArg {
                    name: name.into(),
                    value: Box::new(value),
                },
            )
        };
        let values = |args| {
            syntax::Expr::new(
                at,
                ExprKind::NamespacedCall {
                    ns: Namespace::Interop,
                    name: "values".into(),
                    args,
                },
            )
        };
        let call = |name: &str, args| {
            syntax::Expr::new(
                at,
                ExprKind::Call {
                    name: name.into(),
                    scope: CallScope::Local,
                    args,
                },
            )
        };
        let context = call(
            "ContractContext",
            vec![
                field("contract", target.clone()),
                field(
                    "fn_name",
                    syntax::Expr::new(at, ExprKind::Symbol(iface.name.clone())),
                ),
                field(
                    "args",
                    syntax::Expr::new(
                        at,
                        ExprKind::AuthArgs {
                            method: method.into(),
                            args: args.to_vec(),
                        },
                    ),
                ),
            ],
        );
        let invocation = call(
            "SubContractInvocation",
            vec![
                field("context", context),
                field("sub_invocations", values(vec![])),
            ],
        );
        let entry = values(vec![
            syntax::Expr::new(at, ExprKind::Symbol("Contract".into())),
            invocation,
        ]);
        let mut lowered = syntax::Expr::new(
            at,
            ExprKind::NamespacedCall {
                ns: Namespace::Interop,
                name: "authorize_calls".into(),
                args: vec![values(vec![entry])],
            },
        );
        self.expr(&mut lowered)
    }

    pub(super) fn check_member_method(
        &mut self,
        at: usize,
        base: &mut syntax::Expr,
        name: &str,
        call_args: &mut [syntax::Expr],
    ) -> Result<Option<Expr>> {
        if !matches!(name, "append" | "with") {
            return Ok(None);
        }
        // A parent schema cannot turn a local collection into a variant.
        if let ExprKind::Ident(ident) = &base.kind
            && !self.locals.contains_key(ident)
            && self.c.schemas.contains_key(ident)
        {
            return Ok(None);
        }
        if name == "append" && call_args.len() == 1 {
            let vector = self.expr(base)?;
            let elem = vector
                .ty
                .item()
                .ok_or((at, "expected vector".into()))?
                .clone();
            let item = self.typed(&mut call_args[0], &elem)?;
            return Ok(Some(Expr::new(
                at,
                Kind::Builtin(Op::Push),
                vector.ty.clone(),
                vec![vector, item],
            )));
        }
        if name == "with" && call_args.len() == 2 {
            let base = self.value(base)?;
            let t = &base.ty;
            let index = Type::U32;
            let (op, k, v) = match t {
                Type::Map(k, v) => (Op::Put, k.as_ref(), v.as_ref()),
                Type::Vector(v) => (Op::VecSet, &index, v.as_ref()),
                Type::Bytes => (Op::SetByte, &index, &index),
                _ => return Err((at, "with requires a map, vector or bytes".into())),
            };
            let key = self.typed(&mut call_args[0], k)?;
            let value = self.typed(&mut call_args[1], v)?;
            if op != Op::Put {
                self.effects.insert(Effect::Trap(Trap::Bounds));
            }
            return Ok(Some(Expr::new(
                at,
                Kind::Builtin(op),
                t.clone(),
                vec![base, key, value],
            )));
        }
        Ok(None)
    }

    pub(super) fn check_map(
        &mut self,
        at: usize,
        entries: &mut [(syntax::Expr, syntax::Expr)],
        annotation: &mut Option<Box<Type>>,
    ) -> Result<Expr> {
        if entries.is_empty() {
            let Some(ty) = annotation.take() else {
                return Err((at, "empty map requires a type annotation".into()));
            };
            check_type_limits(&ty, at)?;
            if !ty.valid(self.c) {
                return Err((at, "invalid map entry type".into()));
            }
            return Ok(Expr::new(at, Kind::Builtin(Op::EmptyMap), *ty, vec![]));
        }
        if entries.len() > 48 {
            return Err((at, "at most 48 map entries per literal".into()));
        }
        let mut iter = entries.iter_mut();
        let mut first = None;
        let map = if let Some(target) = annotation.take() {
            *target
        } else {
            let (key, value) = iter.next().unwrap();
            let k = self.value(key)?;
            let v = self.value(value)?;
            let ty = Type::map(k.ty.clone(), v.ty.clone());
            first = Some([k, v]);
            ty
        };
        check_type_limits(&map, at)?;
        if !map.valid(self.c) {
            return Err((at, "invalid map entry type".into()));
        }
        let (key, value) = map.entries().unwrap();
        let mut m = Expr::new(at, Kind::Builtin(Op::EmptyMap), map.clone(), vec![]);
        let rest = iter.map(|(k, v)| Ok([self.typed(k, key)?, self.typed(v, value)?]));
        for pair in first.into_iter().map(Ok).chain(rest) {
            let [k, v] = pair?;
            m = Expr::new(at, Kind::Builtin(Op::Put), map.clone(), vec![m, k, v]);
        }
        Ok(m)
    }

    pub(super) fn check_cast(
        &mut self,
        at: usize,
        expr: &mut syntax::Expr,
        ty: &Type,
    ) -> Result<Expr> {
        if matches!(&expr.kind, ExprKind::None(_) | ExprKind::Map { .. })
            || matches!(&expr.kind, ExprKind::Vec { items, .. } if items.is_empty())
        {
            return self.typed(expr, ty);
        }
        let mut operand = self.value(expr)?;
        // Every 32-bit word fits the immediate form of a larger signed
        // integer. Unsigned words fit the unsigned form too.
        if matches!(
            (&operand.ty, ty),
            (Type::U32 | Type::I32, Type::I256) | (Type::U32, Type::U256)
        ) {
            return Ok(self.convert(at, Op::Wide, ty.clone(), operand));
        }
        // Reuse the checked i128 conversions. Widening first is exact
        // even for u64::MAX, and keeps the operand single-evaluation.
        if is_word(&operand.ty) && ty.is_integer() && operand.ty != *ty && *ty != Type::I128 {
            operand = self.convert(at, Op::Wide, Type::I128, operand);
            if *ty == Type::U256 {
                operand = self.convert(at, Op::AsU128, Type::U128, operand);
            }
        }
        let from = &operand.ty;
        let op = match (from, ty) {
            (_, Type::I128) if is_word(from) => Op::Wide,
            (Type::U256, Type::U128) => Op::NarrowU128,
            (Type::I256, Type::I128) => Op::NarrowI128,
            (Type::Bytes, Type::Fixed(_)) => Op::Fixed,
            (Type::Val, _) if ty.valid(self.c) => Op::Decode,
            (Type::I128, Type::U32) => Op::AsU32,
            (Type::I128, Type::I32) => Op::AsI32,
            (Type::I128, Type::U64) => Op::AsU64,
            (Type::I128, Type::I64) => Op::AsI64,
            (Type::I128, Type::U128) => Op::AsU128,
            (Type::U128, Type::I128) => Op::AsI128,
            (Type::I128, Type::I256) => Op::AsI256,
            (Type::U128, Type::U256) => Op::AsU256,
            _ => {
                return Err((at, format!("unsupported conversion from {from} to {ty}")));
            }
        };
        Ok(self.convert(at, op, ty.clone(), operand))
    }

    /// Apply one conversion and record why it can trap.
    fn convert(&mut self, at: usize, op: Op, ty: Type, operand: Expr) -> Expr {
        if let Kind::Literal(value) = &operand.kind
            && let Some(literal) = value.cast(&ty)
        {
            return Expr::new(at, Kind::Literal(literal), ty, vec![]);
        }
        if matches!(op, Op::Fixed) || (matches!(op, Op::Decode) && ty != Type::Val) {
            self.effects.insert(Effect::Trap(Trap::Decode));
        } else if let Some((_, _, Some(effect))) = signatures::signature(op) {
            self.effects.insert(effect);
        }
        Expr::new(at, Kind::Builtin(op), ty, vec![operand])
    }

    pub(super) fn check_default(
        &mut self,
        at: usize,
        source: &mut syntax::Expr,
        fallback: &mut syntax::Expr,
    ) -> Result<Expr> {
        let (op, t, mut args) = self.optional_or_lookup(source, at)?;
        args.push(self.typed(fallback, &t)?);
        Ok(Expr::new(at, Kind::Builtin(op), t, args))
    }

    pub(super) fn check_demand(
        &mut self,
        at: usize,
        source: &mut syntax::Expr,
        error: &str,
    ) -> Result<Expr> {
        let (op, t, mut args) = self.optional_or_lookup(source, at)?;
        if op == Op::OrElse && error == "trap" {
            self.effects.insert(Effect::Trap(Trap::Unwrap));
            return Ok(Expr::new(at, Kind::Builtin(Op::Unwrap), t, args));
        }
        let failure = Kind::Fail(self.error(error, at)?);
        args.push(Expr::new(at, failure, t.clone(), vec![]));
        Ok(Expr::new(at, Kind::Builtin(op), t, args))
    }

    fn optional_or_lookup(
        &mut self,
        source: &mut syntax::Expr,
        at: usize,
    ) -> Result<(Op, Type, Vec<Expr>)> {
        let lookup = match &mut source.kind {
            ExprKind::Index { base, indices } => {
                if indices.len() != 1 {
                    return Err((at, "expected one map index".to_owned()));
                }
                Some((base.as_mut(), &mut indices[0]))
            }
            _ => None,
        };
        if let Some((map, key)) = lookup {
            let map = self.value(map)?;
            if let Some((k, v)) = map.ty.entries() {
                let key = self.typed(key, k)?;
                // The lowered lookup validates the selected value unless Any
                // accepts every host tag.
                if *v != Type::Val {
                    self.effects.insert(Effect::Trap(Trap::Decode));
                }
                Ok((Op::LookupOr, v.clone(), vec![map, key]))
            } else {
                let key = self.typed(key, &Type::U32)?;
                let mut operands = vec![map, key];
                let (projection, item) = self.projection(&mut operands, at)?;
                let Type::Optional(v) = &item else {
                    return Err((at, "expected an optional element".into()));
                };
                let get = Expr::new(at, projection, item.clone(), operands);
                Ok((Op::OrElse, (**v).clone(), vec![get]))
            }
        } else {
            let source = self.value(source)?;
            let Type::Optional(v) = &source.ty else {
                return Err((at, "expected an option, map index or storage read".into()));
            };
            Ok((Op::OrElse, (**v).clone(), vec![source]))
        }
    }
}
