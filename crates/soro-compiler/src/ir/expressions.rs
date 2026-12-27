use super::*;
use Literal as Lit;

pub(crate) fn integer_literal(
    digits: &str,
    suffix: Option<&Type>,
    at: usize,
) -> Result<(Literal, Type)> {
    let ty = suffix.cloned().unwrap_or(Type::U32);
    let invalid = || (at, format!("invalid {ty} literal"));
    let value = match ty {
        Type::U32 => Lit::U32(digits.parse().map_err(|_| invalid())?),
        Type::I32 => Lit::I32(digits.parse().map_err(|_| invalid())?),
        Type::U64 => Lit::U64(digits.parse().map_err(|_| invalid())?),
        Type::I64 => Lit::I64(digits.parse().map_err(|_| invalid())?),
        Type::U128 => Lit::U128(digits.parse().map_err(|_| invalid())?),
        Type::I128 => Lit::I128(digits.parse().map_err(|_| invalid())?),
        Type::U256 if !digits.starts_with('-') => Lit::U256(digits.parse().map_err(|_| invalid())?),
        Type::I256 => Lit::I256(digits.parse().map_err(|_| invalid())?),
        _ => return Err(invalid()),
    };
    Ok((value, ty))
}

/// Integers that `wide(x)` and `x as i128` convert without loss.
pub(super) fn is_word(ty: &Type) -> bool {
    ty.integer_bits().is_some_and(|bits| bits <= 64)
}

macro_rules! operators {
    ($ty:ident, $($variant:ident => $token:literal),*) => {
        impl $ty {
            pub fn token(self) -> &'static str {
                match self { $(Self::$variant => $token,)* }
            }
        }
    };
}
operators!(Arithmetic, Add => "+", Sub => "-", Mul => "*", Div => "/", Rem => "%");
operators!(Comparison, Eq => "==", Ne => "!=", Lt => "<", Le => "<=", Gt => ">", Ge => ">=");
operators!(Logic, Not => "!", And => "&&", Or => "||");

impl Checker<'_> {
    pub(super) fn projection(&mut self, args: &mut Vec<Expr>, at: usize) -> Result<(Kind, Type)> {
        let base = &args[0].ty;
        if let Some(item) = base.item() {
            self.effects.insert(Effect::Trap(Trap::Bounds));
            return Ok((Kind::Builtin(Op::Get), item.clone()));
        }
        if *base == Type::Bytes {
            self.effects.insert(Effect::Trap(Trap::Bounds));
            return Ok((Kind::Builtin(Op::ByteAt), Type::U32));
        }
        let fields = base
            .tuple_fields(self.c)
            .ok_or((at, "expected vector or tuple".to_owned()))?;
        let i = args[1]
            .u32_literal()
            .ok_or((at, "tuple field requires a literal index".to_string()))?
            as usize;
        let t = fields
            .get(i)
            .cloned()
            .ok_or((at, "tuple index out of range".to_owned()))?;
        let kind = Kind::Project {
            index: i,
            fields: fields.to_vec(),
        };
        args.pop(); // The index is part of the checked projection.
        Ok((kind, t))
    }

    // Retain operands in evaluation order while inferring the result type.
    fn operand(&mut self, e: &mut syntax::Expr, args: &mut Vec<Expr>) -> Result<Type> {
        let arg = self.expr(e)?;
        let ty = arg.ty.clone();
        args.push(arg);
        Ok(ty)
    }

    pub(super) fn expr(&mut self, e: &mut syntax::Expr) -> Result<Expr> {
        let at = e.at;
        let checked = match &mut e.kind {
            ExprKind::Bind { name, value, body } => self.check_bind(at, name, value, body)?,
            ExprKind::Authorize {
                method,
                target,
                args,
            } => self.check_authorize(at, method, target, args)?,
            ExprKind::AuthArgs { method, args } => {
                let args = self.args(args, &self.c.interfaces[method.as_str()].params, at)?;
                Expr::new(at, Kind::Builtin(Op::Values), Type::Val.vector(), args)
            }
            ExprKind::Map {
                entries,
                annotation,
            } => self.check_map(at, entries, annotation)?,
            ExprKind::Cast { expr, ty } => self.check_cast(at, expr, ty)?,
            ExprKind::Default { value, fallback } => self.check_default(at, value, fallback)?,
            ExprKind::Demand { value, error } => self.check_demand(at, value, error)?,
            ExprKind::Binary { op, left, right } => self.check_binary(at, *op, left, right)?,
            ExprKind::Unary { op, operand } => self.check_unary(at, *op, operand)?,
            ExprKind::Bool(b) => Expr::new(at, Kind::Literal(Lit::Bool(*b)), Type::Bool, vec![]),
            ExprKind::Int(lit) => {
                let (n, ty) = integer_literal(&lit.digits, lit.suffix.as_ref(), at)?;
                Expr::new(at, Kind::Literal(n), ty, vec![])
            }
            ExprKind::Symbol(sym) => {
                if !valid_symbol(sym) {
                    return Err((at, "invalid symbol".into()));
                }
                Expr::new(
                    at,
                    Kind::Literal(Lit::Symbol(sym.clone())),
                    Type::Symbol,
                    vec![],
                )
            }
            ExprKind::Str(text) => Expr::new(
                at,
                Kind::Literal(Lit::Text(text.clone())),
                Type::String,
                vec![],
            ),
            ExprKind::Ident(name) => self.check_ident(at, name)?,
            ExprKind::Call {
                name,
                scope,
                args: raw_args,
            } => self.check_call(at, name, *scope, raw_args)?,
            _ => self.check_compound(at, &mut e.kind)?,
        };
        check_type_limits(&checked.ty, at)?;
        Ok(checked)
    }

    fn check_ident(&mut self, at: usize, name: &str) -> Result<Expr> {
        let (kind, ty) = if (!self.imported || name.starts_with('$'))
            && let Some(lit) = self.c.constants.get(name)
        {
            let (n, ty) = integer_literal(&lit.digits, lit.suffix.as_ref(), at)?;
            (Kind::Literal(n), ty)
        } else if let Some(op) = Op::parse(name) {
            let (_, result, effect) = signatures::signature(op).unwrap();
            if let Some(effect) = effect {
                self.effects.insert(effect);
            }
            (Kind::Builtin(op), result)
        } else {
            let (id, ty) = self
                .locals
                .get(name)
                .ok_or((at, format!("unknown value `{name}`")))?;
            (Kind::Local(*id), ty.clone())
        };
        Ok(Expr::new(at, kind, ty, vec![]))
    }

    fn check_unary(&mut self, at: usize, op: UnaryOp, operand: &mut syntax::Expr) -> Result<Expr> {
        match op {
            UnaryOp::Neg => {
                let operand = self.expr(operand)?;
                let value = match operand.ty {
                    Type::I32 => Lit::I32(0),
                    Type::I64 => Lit::I64(0),
                    Type::I128 => Lit::I128(0),
                    Type::I256 => Lit::I256(soroban_env_common::I256::ZERO),
                    _ => return Err((at, "negation requires a signed integer".into())),
                };
                let ty = operand.ty.clone();
                let zero = Expr::new(at, Kind::Literal(value), ty.clone(), vec![]);
                self.effects.insert(Effect::Trap(Trap::Arithmetic));
                Ok(Expr::new(
                    at,
                    Kind::Checked(Arithmetic::Sub),
                    ty,
                    vec![zero, operand],
                ))
            }
            UnaryOp::Not => {
                let arg = self.typed(operand, &Type::Bool)?;
                Ok(Expr::new(
                    at,
                    Kind::Logic(super::Logic::Not),
                    Type::Bool,
                    vec![arg],
                ))
            }
        }
    }

    fn check_call(
        &mut self,
        at: usize,
        name: &str,
        scope: CallScope,
        raw_args: &mut Vec<syntax::Expr>,
    ) -> Result<Expr> {
        use Kind::*;
        let mut args = Vec::with_capacity(raw_args.len());
        let (kind, t) = if scope != CallScope::Module
            && let Some(operation) = Op::parse(&format!("@{name}"))
            && let Some(result) = self.builtin(at, operation, raw_args, &mut args)?
        {
            result
        } else {
            self.named(at, name, raw_args, &mut args)?
        };
        // Imported bodies already passed this check in their defining
        // scope. Parent helpers cannot make those built-ins ambiguous.
        if scope == CallScope::Local && matches!(kind, Builtin(_) | Construct | Project { .. }) {
            self.check_builtin_name(at, name, raw_args.len())?;
        }
        Ok(Expr::new(at, kind, t, args))
    }

    fn check_compound(&mut self, at: usize, kind: &mut ExprKind) -> Result<Expr> {
        use Kind::*;
        let mut args = Vec::new();
        let (kind, t) = match kind {
            ExprKind::FieldArg { .. } | ExprKind::Spread(_) => {
                return Err((
                    at,
                    "named fields and updates require a record constructor".into(),
                ));
            }
            ExprKind::None(annotation) => {
                let Some(ty) = annotation.take() else {
                    return Err((at, "unknown value `none`".into()));
                };
                if !ty.valid(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (Builtin(Op::None), *ty)
            }
            ExprKind::NamespacedCall {
                ns,
                name,
                args: raw_args,
            } => {
                if let Some(operation) = Op::parse(&format!("@{}::{name}", ns.as_str()))
                    && let Some(result) = self.builtin(at, operation, raw_args, &mut args)?
                {
                    result
                } else {
                    return Err((at, format!("unknown function `{}::{name}`", ns.as_str())));
                }
            }
            ExprKind::ModuleCall { module, method, .. } => {
                return Err((at, format!("unknown function `{module}.{method}`")));
            }
            ExprKind::InterfaceCall {
                try_call,
                method,
                target,
                args: raw_args,
            } => {
                let f = self
                    .c
                    .interfaces
                    .get(method.as_str())
                    .ok_or((at, format!("unknown interface method {method}")))?;
                args.push(self.typed(target, &Type::Address)?);
                args.extend(self.args(raw_args, &f.params, at)?);
                let target_method = Method {
                    qualified: method.clone(),
                    wire: f.name.clone(),
                };
                if *try_call {
                    self.effects.insert(Effect::TryCall(method.clone()));
                    match &f.output {
                        Type::Void => (TryCall(target_method), Type::Named(OUTCOME.into())),
                        t if t.is_integer() || matches!(t, Type::Address | Type::Bool) => {
                            (TryCall(target_method), f.output.clone().optional())
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    self.effects.insert(Effect::Call(method.clone()));
                    (Call(target_method), f.output.clone())
                }
            }
            ExprKind::Index { base, indices } => {
                if indices.len() != 1 {
                    return Err((at, "expected one index".into()));
                }
                args.push(self.expr(base)?);
                args.push(self.expr(&mut indices[0])?);
                if args[1].ty != Type::U32 {
                    return Err((at, format!("invalid arguments for {}", Op::Get.name())));
                }
                self.projection(&mut args, at)?
            }
            ExprKind::Member {
                base,
                name,
                args: payload,
            } => {
                if let Some(call_args) = payload.as_deref_mut()
                    && let Some(expr) = self.check_member_method(at, base, name, call_args)?
                {
                    return Ok(expr);
                }
                let payload = payload.as_deref_mut().unwrap_or(&mut []);
                self.member(at, name, base, payload, &mut args)?
            }
            ExprKind::Tuple(items) => {
                if !(1..=MAX_TUPLE_FIELDS).contains(&items.len()) {
                    return Err((
                        at,
                        format!("tuple requires 1 to {MAX_TUPLE_FIELDS} elements"),
                    ));
                }
                args = items
                    .iter_mut()
                    .map(|arg| self.value(arg))
                    .collect::<Result<_>>()?;
                (
                    Construct,
                    Type::Tuple(args.iter().map(|arg| arg.ty.clone()).collect()),
                )
            }
            ExprKind::Vec { items, annotation } => {
                if items.is_empty() {
                    let Some(ty) = annotation.take() else {
                        return Err((at, "empty vector requires a type annotation".into()));
                    };
                    if !ty.valid(self.c) {
                        return Err((at, "unsupported vector element".into()));
                    }
                    (Builtin(Op::EmptyVec), *ty)
                } else {
                    for item in items {
                        args.push(self.expr(item)?);
                    }
                    match args.as_slice() {
                        [first, rest @ ..]
                            if first.ty != Type::Void && rest.iter().all(|s| s.ty == first.ty) =>
                        {
                            (Builtin(Op::Vec), first.ty.clone().vector())
                        }
                        _ => return Err((at, format!("invalid arguments for {}", Op::Vec.name()))),
                    }
                }
            }
            ExprKind::StorageExists(target) => {
                let target = self.read(target, at)?;
                args.push(target);
                (Builtin(Op::Present), Type::Bool)
            }
            ExprKind::StorageRead { target, mode } => {
                let target = self.read(target, at)?;
                let inner = target.storage().1.ty.clone();
                args.push(target);
                match mode {
                    ReadMode::Optional => {
                        if !inner.option_element(self.c) {
                            return Err((at, "unsupported option element".into()));
                        }
                        (Builtin(Op::Optional), inner.optional())
                    }
                    ReadMode::Default(fallback) => {
                        args.push(self.typed(fallback, &inner)?);
                        (Default, inner)
                    }
                    ReadMode::Require(error) => (Require(self.error(error, at)?), inner),
                }
            }
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                args.push(self.typed(cond, &Type::Bool)?);
                let t = if matches!(then_expr.kind, ExprKind::Fail(_)) {
                    let t = self.operand(else_expr, &mut args)?;
                    args.push(self.typed(then_expr, &t)?);
                    args.swap(1, 2);
                    t
                } else {
                    let t = self.operand(then_expr, &mut args)?;
                    args.push(self.typed(else_expr, &t)?);
                    t
                };
                (Branch, t)
            }
            ExprKind::Match { scrutinee, arms } => {
                (Match, self.match_expr(at, scrutinee, arms, &mut args)?)
            }
            ExprKind::Upgrade(hash) => {
                args.push(self.typed(hash, &Type::Fixed(32))?);
                self.effects.insert(Effect::Upgrade);
                (Builtin(Op::Upgrade), Type::Void)
            }
            ExprKind::Fail(_) => return Err((at, "fail requires an expected type".into())),
            // `expr` handles every other contract expression.
            _ => return Err((at, "test-only expression in contract".into())),
        };
        Ok(Expr::new(at, kind, t, args))
    }

    fn check_binary(
        &mut self,
        at: usize,
        op: BinaryOp,
        left: &mut syntax::Expr,
        right: &mut syntax::Expr,
    ) -> Result<Expr> {
        use super::Logic;
        let mut args = Vec::with_capacity(2);
        let (kind, ty) = match op {
            BinaryOp::Add => self.arithmetic(at, Arithmetic::Add, left, right, &mut args)?,
            BinaryOp::Sub => self.arithmetic(at, Arithmetic::Sub, left, right, &mut args)?,
            BinaryOp::Mul => self.arithmetic(at, Arithmetic::Mul, left, right, &mut args)?,
            BinaryOp::Div => self.arithmetic(at, Arithmetic::Div, left, right, &mut args)?,
            BinaryOp::Rem => self.arithmetic(at, Arithmetic::Rem, left, right, &mut args)?,
            BinaryOp::Eq => self.comparison(at, Comparison::Eq, left, right, &mut args)?,
            BinaryOp::Ne => self.comparison(at, Comparison::Ne, left, right, &mut args)?,
            BinaryOp::Lt => self.comparison(at, Comparison::Lt, left, right, &mut args)?,
            BinaryOp::Le => self.comparison(at, Comparison::Le, left, right, &mut args)?,
            BinaryOp::Gt => self.comparison(at, Comparison::Gt, left, right, &mut args)?,
            BinaryOp::Ge => self.comparison(at, Comparison::Ge, left, right, &mut args)?,
            BinaryOp::And => self.logic(Logic::And, left, right, &mut args)?,
            BinaryOp::Or => self.logic(Logic::Or, left, right, &mut args)?,
            BinaryOp::In => {
                // The collection supplies literal context even when evaluated second.
                let collection = self.expr(right)?;
                let ty = match &collection.ty {
                    Type::Vector(t) => t,
                    Type::Map(k, _) => k,
                    _ => return Err((at, "expected vector or map".into())),
                };
                let item = self.typed(left, ty)?;
                args.extend([item, collection]);
                (Kind::Builtin(Op::In), Type::Bool)
            }
            BinaryOp::Concat => (
                Kind::Builtin(Op::Concat),
                self.concat(at, left, right, &mut args)?,
            ),
        };
        Ok(Expr::new(at, kind, ty, args))
    }

    /// Check `left ++ right` or `concat(left, right)`.
    fn concat(
        &mut self,
        at: usize,
        left: &mut syntax::Expr,
        right: &mut syntax::Expr,
        args: &mut Vec<Expr>,
    ) -> Result<Type> {
        let sequence = self.operand(left, args)?;
        if sequence != Type::Bytes && sequence.item().is_none() {
            return Err((at, "concat expects bytes or vectors".into()));
        }
        args.push(self.typed(right, &sequence)?);
        Ok(sequence)
    }

    fn arithmetic(
        &mut self,
        at: usize,
        op: Arithmetic,
        left: &mut syntax::Expr,
        right: &mut syntax::Expr,
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        let ty = self.operand(left, args)?;
        if !ty.is_integer() {
            return Err((at, "expected integer operands".into()));
        }
        args.push(self.typed(right, &ty)?);
        self.effects.insert(Effect::Trap(Trap::Arithmetic));
        Ok((Kind::Checked(op), ty))
    }

    fn comparison(
        &mut self,
        at: usize,
        op: Comparison,
        left: &mut syntax::Expr,
        right: &mut syntax::Expr,
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        let left = self.value(left)?;
        if matches!(left.ty, Type::Optional(_) | Type::Val)
            && !matches!(op, Comparison::Eq | Comparison::Ne)
        {
            return Err((
                at,
                "options and Val support only equality comparisons".into(),
            ));
        }
        let right = self.typed(right, &left.ty)?;
        args.extend([left, right]);
        Ok((Kind::Compare(op), Type::Bool))
    }

    fn logic(
        &mut self,
        op: super::Logic,
        left: &mut syntax::Expr,
        right: &mut syntax::Expr,
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        args.push(self.typed(left, &Type::Bool)?);
        args.push(self.typed(right, &Type::Bool)?);
        Ok((Kind::Logic(op), Type::Bool))
    }

    pub(super) fn check_builtin_name(&self, at: usize, name: &str, arity: usize) -> Result<()> {
        if self
            .c
            .functions
            .iter()
            .any(|f| f.name == name && f.params.len() == arity)
        {
            return Err((at, format!("ambiguous builtin call `{name}`")));
        }
        Ok(())
    }

    // A builtin spelling can also denote a user function of a different arity.
    fn builtin(
        &mut self,
        at: usize,
        operation: Op,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Option<(Kind, Type)>> {
        let result = match operation {
            _ if !signatures::unary_overloads(operation).is_empty() => {
                let name = operation.name().trim_start_matches('@');
                let [input] = a else {
                    // Allow a user function of the same name at another arity.
                    if self.c.functions.iter().any(|f| f.name == name)
                        || self.c.records.contains_key(name)
                    {
                        return Ok(None);
                    }
                    return Err((at, format!("{name} expects one argument, got {}", a.len())));
                };
                let actual = self.operand(input, args)?;
                let overloads = signatures::unary_overloads(operation);
                let Some((_, result, effect)) = overloads.iter().find(|(ty, _, _)| *ty == actual)
                else {
                    let expected = overloads
                        .iter()
                        .map(|(ty, _, _)| ty.to_string())
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err((
                        at,
                        format!("{name} expects one of {expected}; got {actual}"),
                    ));
                };
                self.effects.extend(effect.iter().cloned());
                result.clone()
            }
            Op::Concat if let [left, right] = a => self.concat(at, left, right, args)?,
            _ if let Some((params, result, effect)) = signatures::signature(operation)
                && params.len() == a.len() =>
            {
                for (arg, ty) in a.iter_mut().zip(&params) {
                    args.push(self.typed(arg, ty)?);
                }
                if let Some(effect) = effect {
                    self.effects.insert(effect);
                }
                result
            }
            Op::Hex
                if let [
                    syntax::Expr {
                        at: arg_at,
                        kind: ExprKind::Str(digits),
                    },
                ] = a =>
            {
                if digits.is_empty()
                    || !digits.len().is_multiple_of(2)
                    || !digits.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err((at, "expected complete hexadecimal bytes".into()));
                }
                let bytes: Vec<_> = (0..digits.len())
                    .step_by(2)
                    .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap())
                    .collect();
                let ty = Type::Fixed(bytes.len() as u32);
                args.push(Expr::new(*arg_at, Kind::Bytes(bytes), ty.clone(), vec![]));
                ty
            }
            Op::Log if a.len() == 2 && matches!(a[0].kind, ExprKind::Str(_)) => {
                args.push(self.typed(&mut a[0], &Type::String)?);
                args.push(self.value(&mut a[1])?);
                self.effects.insert(Effect::Log);
                Type::Void
            }
            Op::Some if a.len() == 1 => {
                let t = self.operand(&mut a[0], args)?;
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                t.optional()
            }
            Op::ToXdr if a.len() == 1 => {
                args.push(self.value(&mut a[0])?);
                Type::Bytes
            }
            Op::IsSome if a.len() == 1 => {
                let opt = self.operand(&mut a[0], args)?;
                let Type::Optional(_) = opt else {
                    return Err((at, "expected option".into()));
                };
                Type::Bool
            }
            Op::Keys if a.len() == 1 => {
                let map = self.operand(&mut a[0], args)?;
                let (key, _) = map.entries().ok_or((at, "expected map".into()))?;
                key.clone().vector()
            }
            Op::Values => {
                for arg in a.iter_mut() {
                    args.push(self.value(arg)?);
                }
                Type::Val.vector()
            }
            Op::Wide if a.len() == 1 => {
                if !is_word(&self.operand(&mut a[0], args)?) {
                    return Err((at, "wide expects a 32-bit or 64-bit integer".into()));
                }
                Type::I128
            }
            Op::Unpack if a.len() == 1 => {
                args.push(self.value(&mut a[0])?);
                let row = &args[0].ty;
                if self.c.record(row).is_none() || self.c.is_local(row) {
                    return Err((at, "expected a contract record".into()));
                }
                self.effects.insert(Effect::Trap(Trap::Decode));
                Type::Void
            }
            Op::Fold | Op::Repeat | Op::RepeatWhile | Op::BufferedRange
                if a.len() == if operation == Op::RepeatWhile { 4 } else { 3 } =>
            {
                self.iteration(at, operation, a, args)?
            }
            _ if matches!(
                (operation, a.len()),
                (Op::Deploy, _)
                    | (Op::Len | Op::Bytes | Op::G1Neg, 1)
                    | (Op::Get | Op::Remove | Op::G1Add | Op::G1Mul, 2)
                    | (Op::VerifyEd25519 | Op::Slice, 3)
            ) =>
            {
                for arg in a {
                    args.push(self.expr(arg)?);
                }
                match (operation, args.as_slice()) {
                    (Op::Len, [a])
                        if a.ty == Type::Bytes
                            || a.ty.item().is_some()
                            || a.ty.entries().is_some() =>
                    {
                        Type::U32
                    }
                    (Op::Slice, [seq, start, end])
                        if (seq.ty == Type::Bytes || seq.ty.item().is_some())
                            && start.ty == Type::U32
                            && end.ty == Type::U32 =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        seq.ty.clone()
                    }
                    (Op::G1Add, [x, y]) if x.ty == y.ty && matches!(x.ty, Type::Fixed(64 | 96)) => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    (Op::G1Mul, [x, scalar])
                        if matches!(x.ty, Type::Fixed(64 | 96)) && scalar.ty == Type::U256 =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    (Op::G1Neg, [x]) if matches!(x.ty, Type::Fixed(64 | 96)) => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    (Op::Get, [_, index]) if index.ty == Type::U32 => {
                        return self.projection(args, at).map(Some);
                    }
                    (Op::Remove, [seq, index])
                        if seq.ty.item().is_some() && index.ty == Type::U32 =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        seq.ty.clone()
                    }
                    (Op::Bytes, [a]) if a.ty == Type::String || matches!(a.ty, Type::Fixed(_)) => {
                        Type::Bytes
                    }
                    (Op::Deploy, [hash, salt, args])
                        if hash.ty == Type::Fixed(32)
                            && salt.ty == Type::Fixed(32)
                            && (args.ty.item().is_some_and(|item| *item == Type::Val)
                                || matches!(args.ty, Type::Tuple(_))) =>
                    {
                        self.effects.insert(Effect::Deploy);
                        self.effects.insert(Effect::Env(Environment::SelfAddress));
                        Type::Address
                    }
                    (Op::VerifyEd25519, [key, msg, sig])
                        if key.ty == Type::Fixed(32)
                            && (msg.ty == Type::Fixed(32) || msg.ty == Type::Bytes)
                            && sig.ty == Type::Fixed(64) =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Signature));
                        Type::Void
                    }
                    _ => return Err((at, format!("invalid arguments for {}", operation.name()))),
                }
            }
            _ => return self.collection(at, operation, a, args),
        };
        Ok(Some((Kind::Builtin(operation), result)))
    }

    fn collection(
        &mut self,
        at: usize,
        operation: Op,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Option<(Kind, Type)>> {
        let result = match operation {
            Op::Push | Op::Prepend if a.len() == 2 => {
                let vector = self.operand(&mut a[0], args)?;
                args.push(self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?);
                vector
            }
            Op::VecSet if a.len() == 3 => {
                let vector = self.operand(&mut a[0], args)?;
                args.push(self.typed(&mut a[1], &Type::U32)?);
                args.push(self.typed(
                    &mut a[2],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?);
                self.effects.insert(Effect::Trap(Trap::Bounds));
                vector
            }
            Op::Contains | Op::IndexOf if a.len() == 2 => {
                let collection = self.expr(&mut a[0])?;
                let ty = match &collection.ty {
                    Type::Vector(t) => t,
                    Type::Map(k, _) if operation != Op::IndexOf => k,
                    _ if operation == Op::IndexOf => return Err((at, "expected vector".into())),
                    _ => return Err((at, "expected vector or map".into())),
                };
                let item = self.typed(&mut a[1], ty)?;
                args.extend([collection, item]);
                if operation == Op::IndexOf {
                    Type::U32.optional()
                } else {
                    Type::Bool
                }
            }
            _ if matches!((operation, a.len()), (Op::Put, 3) | (Op::Erase, 2)) => {
                let map = self.operand(&mut a[0], args)?;
                let (key, value) = map.entries().ok_or((at, "expected map".into()))?;
                args.push(self.typed(&mut a[1], key)?);
                if let Some(arg) = a.get_mut(2) {
                    args.push(self.typed(arg, value)?);
                } else {
                    self.effects.insert(Effect::Trap(Trap::Bounds));
                }
                map
            }
            _ => return Ok(None),
        };
        Ok(Some((Kind::Builtin(operation), result)))
    }

    fn iteration(
        &mut self,
        at: usize,
        operation: Op,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Type> {
        use Kind::Callback;
        // Give literals their callback context before checking the
        // arguments. The full callback signature is still checked below.
        if operation == Op::Fold
            && let ExprKind::Ident(cb) = &a[2].kind
            && let Some(step) = self.c.functions.iter().find(|f| f.name == *cb)
            && let [(.., acc), (.., item), _] = step.params.as_slice()
        {
            context(&mut a[0], &item.clone().vector(), false);
            context(&mut a[1], acc, false);
        }
        let vec = self.operand(&mut a[0], args)?;
        let index = Type::U32;
        let elem = if operation != Op::Fold {
            expect(&vec, &index, at)?;
            None
        } else if vec == Type::Bytes {
            Some(&index)
        } else {
            Some(vec.item().ok_or((at, "expected vector".into()))?)
        };
        let acc = self.operand(&mut a[1], args)?;
        for (i, callback) in a.iter_mut().enumerate().skip(2) {
            let predicate = i == 2 && operation == Op::RepeatWhile;
            let expected = if predicate { &Type::Bool } else { &acc };
            let ExprKind::Ident(cb_name) = &callback.kind else {
                return Err((at, "expected step function".into()));
            };
            let (id, step) = self
                .c
                .functions
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == *cb_name && f.name != "__constructor")
                .ok_or((at, "expected step function".into()))?;
            if step
                .params
                .iter()
                .map(|p| &p.1)
                .ne(std::iter::once(&acc).chain(elem).chain([&index]))
                || &step.output != expected
            {
                return Err((
                    at,
                    if predicate {
                        "predicate must take (accumulator, index) and return bool"
                    } else {
                        "step must take (accumulator, [item,] index) and return accumulator"
                    }
                    .into(),
                ));
            }
            self.calls.insert(step.name.clone());
            args.push(Expr::new(
                callback.at,
                Callback(FuncId(id)),
                step.output.clone(),
                vec![],
            ));
        }
        Ok(acc)
    }

    fn match_expr(
        &mut self,
        at: usize,
        scrutinee: &mut syntax::Expr,
        raw_arms: &mut [MatchArm],
        args: &mut Vec<Expr>,
    ) -> Result<Type> {
        let t = self.operand(scrutinee, args)?;
        let mut variants = self
            .c
            .variants(&t)
            .ok_or((at, "match needs an enum, union or option".into()))?;
        let mut result: Option<Type> = None;
        let mut arms = vec![];
        for arm in raw_arms {
            let i = variants
                .iter()
                .position(|label| label.name() == arm.variant)
                .ok_or((arm.at, "unknown or repeated variant".into()))?;
            let label = variants.remove(i);
            let fields: &[Type] = match (&label, &t) {
                (Label::Union(_, fields), _) => fields,
                (Label::Some, Type::Optional(inner)) => std::slice::from_ref(inner),
                _ => &[],
            };
            let mut bound = vec![];
            match &arm.bindings {
                MatchBindings::Discard => {
                    if fields.is_empty() {
                        return Err((arm.at, "case has no payload".into()));
                    }
                }
                MatchBindings::Fields(bindings) => {
                    if fields.len() != bindings.len() {
                        return Err((
                            arm.at,
                            "bind every payload field or explicitly discard with (..)".into(),
                        ));
                    }
                    for ((name, pos), field) in bindings.iter().zip(fields) {
                        bound.push(self.bind(name, field.clone(), *pos)?);
                    }
                }
            }
            // Failures are polymorphic. Defer them until all arms have
            // been validated and a value arm has fixed the result type.
            let checked = if matches!(arm.body.kind, ExprKind::Fail(_)) {
                None
            } else if let Some(prev) = &result {
                Some(self.typed(&mut arm.body, prev)?)
            } else {
                let value = self.expr(&mut arm.body)?;
                result = Some(value.ty.clone());
                Some(value)
            };
            if let MatchBindings::Fields(bindings) = &arm.bindings {
                for (name, _) in bindings {
                    self.locals.remove(name.as_str());
                }
            }
            arms.push((arm, checked, label, bound));
        }
        if !variants.is_empty() {
            return Err((
                at,
                format!(
                    "missing variants: {}",
                    variants
                        .iter()
                        .map(Label::name)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        let result = result.ok_or((at, "match needs a value arm".into()))?;
        for (arm, checked, label, bindings) in arms {
            let value = match checked {
                Some(value) => value,
                None => self.typed(&mut arm.body, &result)?,
            };
            args.push(Expr::new(
                arm.at,
                Kind::Arm { label, bindings },
                result.clone(),
                vec![value],
            ));
        }
        Ok(result)
    }

    fn member(
        &mut self,
        at: usize,
        field: &str,
        base: &mut syntax::Expr,
        payload: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        use Kind::{Builtin, Field, Variant};
        let type_ident = match &base.kind {
            ExprKind::Ident(name) if !self.locals.contains_key(name.as_str()) => Some(name.clone()),
            _ => None,
        };
        let label = if let Some(ty) = &type_ident
            && let Some(Schema::Union(cases)) = self.c.schemas.get(ty)
        {
            let (_, types) = cases
                .iter()
                .find(|(name, _)| name == field)
                .ok_or((at, "unknown union variant".into()))?;
            if payload.len() != types.len() {
                return Err((at, "wrong union payload length".into()));
            }
            for (arg, ty) in payload.iter_mut().zip(types) {
                args.push(self.typed(arg, ty)?);
            }
            Label::Union(field.into(), types.clone())
        } else if !payload.is_empty() {
            return Err((at, "only union variants take payloads".into()));
        } else if let Some(ty) = &type_ident
            && let Some(Schema::Numeric(v)) = self.c.schemas.get(ty)
        {
            let (_, value) = v
                .iter()
                .find(|(n, _)| n == field)
                .ok_or((at, "unknown numeric variant".into()))?;
            Label::Numeric(field.into(), *value)
        } else if let Some(ty) = &type_ident
            && let Some(v) = self.c.enums.get(ty)
        {
            let index = v
                .iter()
                .position(|n| n == field)
                .ok_or((at, "unknown variant".into()))?;
            Label::Enum(field.into(), index)
        } else {
            let t = self.operand(base, args)?;
            if field == "length"
                && (t.item().is_some() || t.entries().is_some() || t == Type::Bytes)
            {
                return Ok((Builtin(Op::Len), Type::U32));
            }
            let (index, (_, field_ty)) = self
                .c
                .record(&t)
                .and_then(|fs| fs.iter().enumerate().find(|(_, (n, _))| n == field))
                .ok_or((at, "unknown field".into()))?;
            return Ok((Field(index), field_ty.clone()));
        };
        Ok((Variant(label), Type::Named(type_ident.unwrap())))
    }

    fn named(
        &mut self,
        at: usize,
        n: &str,
        a: &mut Vec<syntax::Expr>,
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        use Kind::{Construct, LocalCall};
        let result = if let Some(fields) = self.c.records.get(n) {
            let mut values = std::mem::take(a);
            let base = match values.last() {
                Some(syntax::Expr {
                    kind: ExprKind::Spread(b),
                    ..
                }) => Some(b.clone()),
                _ => None,
            };
            if let Some(base) = &base {
                if self.locals.get(base).and_then(|(_, ty)| ty.name()) != Some(n) {
                    return Err((at, "record update requires a local of the same type".into()));
                }
                values.pop();
            }
            let mut values = values.into_iter().peekable();
            for (field, _) in fields {
                let given = values.next_if(
                    |v| matches!(&v.kind, ExprKind::FieldArg { name, .. } if name == field),
                );
                if let Some(syntax::Expr {
                    kind: ExprKind::FieldArg { value, .. },
                    ..
                }) = given
                {
                    a.push(*value);
                } else if let Some(base) = &base {
                    a.push(syntax::Expr::new(
                        at,
                        ExprKind::Member {
                            base: Box::new(syntax::Expr::new(at, ExprKind::Ident(base.clone()))),
                            name: field.clone(),
                            args: None,
                        },
                    ));
                } else {
                    return Err((at, format!("expected field `{field}` in declaration order")));
                }
            }
            if values.next().is_some() {
                return Err((
                    at,
                    "unexpected, repeated or out-of-order record field".into(),
                ));
            }
            *args = self.args(a, fields, at)?;
            (Construct, Type::Named(n.into()))
        } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(n) {
            if fields.len() != a.len() {
                return Err((at, "wrong tuple field count".into()));
            }
            for (arg, field) in a.iter_mut().zip(fields) {
                args.push(self.typed(arg, field)?);
            }
            (Construct, Type::Named(n.into()))
        } else {
            let (id, f) = self
                .c
                .functions
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == n && n != "__constructor")
                .ok_or((at, format!("unknown function `{n}`")))?;
            *args = self.args(a, &f.params, at)?;
            self.calls.insert(n.into());
            (LocalCall(FuncId(id)), f.output.clone())
        };
        Ok(result)
    }
}
