use super::*;
use Literal as Lit;

pub(crate) fn integer_literal(op: &str, at: usize) -> Result<Option<(Literal, Type)>> {
    if !op
        .strip_prefix('-')
        .unwrap_or(op)
        .starts_with(|c: char| c.is_ascii_digit())
    {
        return Ok(None);
    }
    let (digits, suffix) = op.split_at(op.find(['u', 'i']).unwrap_or(op.len()));
    let suffix = if suffix.is_empty() { "u32" } else { suffix };
    let invalid = || (at, format!("invalid {suffix} literal"));
    let ty = Type::builtin(suffix).ok_or_else(invalid)?;
    let value = match ty {
        Type::U32 if op.starts_with('-') => return Ok(None),
        Type::U32 => Lit::U32(digits.parse().map_err(|_| invalid())?),
        Type::I32 => Lit::I32(digits.parse().map_err(|_| invalid())?),
        Type::U64 => Lit::U64(digits.parse().map_err(|_| invalid())?),
        Type::I64 => Lit::I64(digits.parse().map_err(|_| invalid())?),
        Type::U128 => Lit::U128(digits.parse().map_err(|_| invalid())?),
        Type::I128 => Lit::I128(digits.parse().map_err(|_| invalid())?),
        Type::U256 if !op.starts_with('-') => Lit::U256(digits.parse().map_err(|_| invalid())?),
        Type::I256 => Lit::I256(digits.parse().map_err(|_| invalid())?),
        _ => return Err(invalid()),
    };
    Ok(Some((value, ty)))
}

macro_rules! operators {
    ($ty:ident, $($variant:ident => $token:literal),*) => {
        impl $ty {
            fn parse(op: &str) -> Option<Self> {
                match op { $($token => Some(Self::$variant),)* _ => None }
            }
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
        use Kind::*;
        // Only explicit calls can be ambiguous. Indexing and `.append`
        // acquire their built-in names during native expression checking.
        let named_call = e.op.starts_with('@');
        let module_call = e.op.starts_with("@@");
        if module_call || e.op.starts_with("$@") {
            e.op.remove(0);
        }
        if let Some(expr) = self.native(e)? {
            return Ok(expr);
        }
        if e.op.starts_with("..") || e.op.starts_with(':') {
            return Err((
                e.at,
                "named fields and updates require a record constructor".into(),
            ));
        }
        if (!self.imported || e.op.starts_with('$'))
            && let Some(value) = self.c.constants.get(&e.op)
        {
            e.op = value.clone();
        }
        if e.op == "neg:" {
            let at = e.at;
            let operand = self.expr(&mut e.args[0])?;
            let value = match operand.ty {
                Type::I32 => Lit::I32(0),
                Type::I64 => Lit::I64(0),
                Type::I128 => Lit::I128(0),
                Type::I256 => Lit::I256(soroban_env_common::I256::ZERO),
                _ => return Err((at, "negation requires a signed integer".into())),
            };
            let ty = operand.ty.clone();
            let zero = Expr::new(at, Literal(value), ty.clone(), vec![]);
            self.effects.insert(Effect::Trap(Trap::Arithmetic));
            return Ok(Expr::new(
                at,
                Checked(Arithmetic::Sub),
                ty,
                vec![zero, operand],
            ));
        }
        let mut args = Vec::with_capacity(e.args.len());
        let at = e.at;
        let op = e.op.as_str();
        let (kind, t) = if !module_call
            && let Some(operation) = Op::parse(op)
            && let Some(result) =
                self.builtin(at, operation, e.annotation.take(), &mut e.args, &mut args)?
        {
            result
        } else {
            self.application(at, op, &mut e.args, &mut args)?
        };
        // Imported bodies already passed this check in their defining
        // scope. Parent helpers cannot make those built-ins ambiguous.
        if named_call && matches!(kind, Builtin(_) | Construct | Project { .. }) {
            self.check_builtin_name(at, &op[1..], e.args.len())?;
        }
        check_type_limits(&t, at)?;
        Ok(Expr::new(at, kind, t, args))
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
        mut annotation: Option<Box<Type>>,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Option<(Kind, Type)>> {
        let result = match operation {
            Op::Concat if a.len() == 2 => {
                let sequence = self.operand(&mut a[0], args)?;
                if sequence != Type::Bytes && sequence.item().is_none() {
                    return Err((at, "concat expects bytes or vectors".into()));
                }
                args.push(self.typed(&mut a[1], &sequence)?);
                sequence
            }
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
            Op::Hex if a.len() == 1 && a[0].op.starts_with('"') => {
                let digits = &a[0].op[1..a[0].op.len() - 1];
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
                args.push(Expr::new(a[0].at, Kind::Bytes(bytes), ty.clone(), vec![]));
                ty
            }
            Op::Log if a.len() == 2 && a[0].op.starts_with('"') => {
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
            Op::None if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                *ty
            }
            Op::ToXdr if a.len() == 1 => {
                args.push(self.value(&mut a[0])?);
                Type::Bytes
            }
            Op::EmptyMap if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "invalid map entry type".into()));
                }
                *ty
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
                if !matches!(
                    self.operand(&mut a[0], args)?,
                    Type::U32 | Type::U64 | Type::I32 | Type::I64
                ) {
                    return Err((at, "wide expects a 32-bit or 64-bit integer".into()));
                }
                Type::I128
            }
            Op::EmptyVec if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "unsupported vector element".into()));
                }
                *ty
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
            Op::Present | Op::Optional if a.len() == 1 => {
                let target = self.read(&mut a[0], at)?;
                let inner = target.storage().1.ty.clone();
                args.push(target);
                if operation == Op::Present {
                    Type::Bool
                } else {
                    if !inner.option_element(self.c) {
                        return Err((at, "unsupported option element".into()));
                    }
                    inner.optional()
                }
            }
            Op::Fold | Op::Repeat | Op::RepeatWhile | Op::BufferedRange
                if a.len() == if operation == Op::RepeatWhile { 4 } else { 3 } =>
            {
                self.iteration(at, operation, a, args)?
            }
            _ if matches!(
                (operation, a.len()),
                (Op::Vec | Op::Deploy, _)
                    | (Op::Len | Op::Bytes | Op::G1Neg, 1)
                    | (Op::Get | Op::Remove | Op::G1Add | Op::G1Mul, 2)
                    | (Op::VerifyEd25519 | Op::Slice, 3)
            ) =>
            {
                for arg in a {
                    args.push(self.expr(arg)?);
                }
                match (operation, args.as_slice()) {
                    (Op::Vec, [first, rest @ ..])
                        if first.ty != Type::Void && rest.iter().all(|s| s.ty == first.ty) =>
                    {
                        first.ty.clone().vector()
                    }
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
            Op::In | Op::Contains | Op::IndexOf if a.len() == 2 => {
                // The collection supplies literal context even when evaluated second.
                let (seq, key) = if operation == Op::In { (1, 0) } else { (0, 1) };
                let collection = self.expr(&mut a[seq])?;
                let ty = match &collection.ty {
                    Type::Vector(t) => t,
                    Type::Map(k, _) if operation != Op::IndexOf => k,
                    _ if operation == Op::IndexOf => return Err((at, "expected vector".into())),
                    _ => return Err((at, "expected vector or map".into())),
                };
                let item = self.typed(&mut a[key], ty)?;
                args.extend(if operation == Op::In {
                    [item, collection]
                } else {
                    [collection, item]
                });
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
            && let Some(step) = self.c.functions.iter().find(|f| f.name == a[2].op)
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
            let (id, step) = self
                .c
                .functions
                .iter()
                .enumerate()
                .find(|(_, f)| {
                    f.name == callback.op && callback.args.is_empty() && f.name != "__constructor"
                })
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

    fn application(
        &mut self,
        at: usize,
        op: &str,
        a: &mut Vec<syntax::Expr>,
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        use Kind::*;
        let result = match op {
            "tuple:" => {
                if !(1..=MAX_TUPLE_FIELDS).contains(&a.len()) {
                    return Err((
                        at,
                        format!("tuple requires 1 to {MAX_TUPLE_FIELDS} elements"),
                    ));
                }
                *args = a
                    .iter_mut()
                    .map(|arg| self.value(arg))
                    .collect::<Result<_>>()?;
                (
                    Construct,
                    Type::Tuple(args.iter().map(|arg| arg.ty.clone()).collect()),
                )
            }
            _ if op.starts_with("call:") || op.starts_with("try:") => {
                let (mode, name) = op.split_once(':').unwrap();
                let f = self
                    .c
                    .interfaces
                    .get(name)
                    .ok_or((at, format!("unknown interface method {name}")))?;
                args.push(self.typed(&mut a[0], &Type::Address)?);
                args.extend(self.args(&mut a[1..], &f.params, at)?);
                let method = Method {
                    qualified: name.into(),
                    wire: f.name.clone(),
                };
                if mode == "try" {
                    self.effects.insert(Effect::TryCall(name.into()));
                    match &f.output {
                        Type::Void => (TryCall(method), Type::Named(OUTCOME.into())),
                        t if t.is_integer() || matches!(t, Type::Address | Type::Bool) => {
                            (TryCall(method), f.output.clone().optional())
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    self.effects.insert(Effect::Call(name.into()));
                    (Call(method), f.output.clone())
                }
            }
            _ if (op == "read-default:" && a.len() == 2) || op.starts_with("require:") => {
                let target = self.read(&mut a[0], at)?;
                let t = target.storage().1.ty.clone();
                args.push(target);
                if op == "read-default:" {
                    args.push(self.typed(&mut a[1], &t)?);
                    (Default, t)
                } else {
                    (Require(self.error(&op[8..], at)?), t)
                }
            }
            _ if let Some(op) = Arithmetic::parse(op) => {
                let t = self.operand(&mut a[0], args)?;
                if !t.is_integer() {
                    return Err((at, "expected integer operands".into()));
                }
                args.push(self.typed(&mut a[1], &t)?);
                self.effects.insert(Effect::Trap(Trap::Arithmetic));
                (Checked(op), t)
            }
            _ if let Some(op) = Comparison::parse(op) => {
                args.push(self.value(&mut a[0])?);
                let t = &args[0].ty;
                if matches!(t, Type::Optional(_) | Type::Val)
                    && !matches!(op, Comparison::Eq | Comparison::Ne)
                {
                    return Err((
                        at,
                        "options and Val support only equality comparisons".into(),
                    ));
                }
                let right = self.typed(&mut a[1], t)?;
                args.push(right);
                (Compare(op), Type::Bool)
            }
            _ if let Some(op) = super::Logic::parse(op) => {
                for arg in a.iter_mut() {
                    args.push(self.typed(arg, &Type::Bool)?);
                }
                (Logic(op), Type::Bool)
            }
            "if:" => {
                args.push(self.typed(&mut a[0], &Type::Bool)?);
                let (first, other) = if a[1].op.starts_with("fail:") {
                    (2, 1)
                } else {
                    (1, 2)
                };
                let t = self.operand(&mut a[first], args)?;
                args.push(self.typed(&mut a[other], &t)?);
                if first == 2 {
                    args.swap(1, 2);
                }
                (Branch, t)
            }
            "match:" => (Match, self.match_expr(at, a, args)?),
            _ if op.starts_with('.') => self.member(at, &op[1..], a, args)?,
            _ if op.starts_with('@') => self.named(at, &op[1..], a, args)?,
            "true" | "false" => (Literal(Lit::Bool(op == "true")), Type::Bool),
            _ if op.starts_with('\'') => {
                if !valid_symbol(&op[1..op.len() - 1]) {
                    return Err((at, "invalid symbol".into()));
                }
                (
                    Literal(Lit::Symbol(op[1..op.len() - 1].into())),
                    Type::Symbol,
                )
            }
            _ if op.starts_with('"') => {
                (Literal(Lit::Text(op[1..op.len() - 1].into())), Type::String)
            }
            _ if let Some((n, ty)) = integer_literal(op, at)? => (Literal(n), ty),
            _ => {
                let (id, ty) = self
                    .locals
                    .get(op)
                    .ok_or((at, format!("unknown value `{op}`")))?;
                (Local(*id), ty.clone())
            }
        };
        Ok(result)
    }

    fn match_expr(
        &mut self,
        at: usize,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Type> {
        let t = self.operand(&mut a[0], args)?;
        let mut variants = self
            .c
            .variants(&t)
            .ok_or((at, "match needs an enum, union or option".into()))?;
        let mut result: Option<Type> = None;
        let mut arms = vec![];
        for arm in &mut a[1..] {
            let i = variants
                .iter()
                .position(|label| label.name() == arm.op)
                .ok_or((arm.at, "unknown or repeated variant".into()))?;
            let label = variants.remove(i);
            let fields: &[Type] = match (&label, &t) {
                (Label::Union(_, fields), _) => fields,
                (Label::Some, Type::Optional(inner)) => std::slice::from_ref(inner),
                _ => &[],
            };
            let discard = arm.args.get(1).is_some_and(|a| a.op == "..");
            if discard {
                if fields.is_empty() {
                    return Err((arm.at, "case has no payload".into()));
                }
                arm.args.truncate(1);
            }
            let (body, bindings) = arm.args.split_first_mut().unwrap();
            let mut bound = vec![];
            if !discard {
                if fields.len() != bindings.len() {
                    return Err((
                        arm.at,
                        "bind every payload field or explicitly discard with (..)".into(),
                    ));
                }
                for (binding, field) in bindings.iter().zip(fields) {
                    bound.push(self.bind(&binding.op, field.clone(), binding.at)?);
                }
            }
            // Failures are polymorphic. Defer them until all arms have
            // been validated and a value arm has fixed the result type.
            let checked = if body.op.starts_with("fail:") {
                None
            } else if let Some(prev) = &result {
                Some(self.typed(body, prev)?)
            } else {
                let value = self.expr(body)?;
                result = Some(value.ty.clone());
                Some(value)
            };
            for binding in bindings {
                self.locals.remove(&binding.op);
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
                None => self.typed(&mut arm.args[0], &result)?,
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
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<(Kind, Type)> {
        use Kind::{Builtin, Field, Variant};
        let (base, payload) = a.split_first_mut().unwrap();
        let is_local = self.locals.contains_key(&base.op);
        let label = if !is_local && let Some(Schema::Union(cases)) = self.c.schemas.get(&base.op) {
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
        } else if !is_local && let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
            let (_, value) = v
                .iter()
                .find(|(n, _)| n == field)
                .ok_or((at, "unknown numeric variant".into()))?;
            Label::Numeric(field.into(), *value)
        } else if !is_local && let Some(v) = self.c.enums.get(&base.op) {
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
        Ok((Variant(label), Type::Named(base.op.clone())))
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
            {
                let mut values = std::mem::take(a);
                let base = values
                    .last()
                    .and_then(|v| v.op.strip_prefix(".."))
                    .map(str::to_owned);
                if let Some(base) = &base {
                    if self.locals.get(base).and_then(|(_, ty)| ty.name()) != Some(n) {
                        return Err((at, "record update requires a local of the same type".into()));
                    }
                    values.pop();
                }
                let mut values = values.into_iter().peekable();
                for (field, _) in fields {
                    if values
                        .peek()
                        .is_some_and(|v| v.op.strip_prefix(':') == Some(field))
                    {
                        a.push(values.next().unwrap().args.remove(0));
                    } else if let Some(base) = &base {
                        a.push(syntax::Expr::node(
                            at,
                            format!(".{field}"),
                            vec![syntax::Expr::node(at, base, vec![])],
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
