use super::*;
pub(super) fn signed_literal(op: &str) -> bool {
    op.strip_prefix('-')
        .unwrap_or(op)
        .starts_with(|c: char| c.is_ascii_digit())
}
pub(crate) fn integer_literal(op: &str, at: usize) -> Result<Option<Type>> {
    if !signed_literal(op) {
        return Ok(None);
    }
    let unsigned = op.as_bytes()[0].is_ascii_digit();
    let check = |ok: bool, ty: &str| {
        if ok {
            Ok(Some(Type::from(ty)))
        } else {
            Err((at, format!("invalid {ty} literal")))
        }
    };
    if let Some(d) = op.strip_suffix("u256") {
        check(
            unsigned && d.parse::<soroban_env_common::U256>().is_ok(),
            "u256",
        )
    } else if let Some(d) = op.strip_suffix("i256") {
        check(d.parse::<soroban_env_common::I256>().is_ok(), "i256")
    } else if let Some(d) = op.strip_suffix("u128") {
        check(unsigned && d.parse::<u128>().is_ok(), "u128")
    } else if let Some(d) = op.strip_suffix("i128") {
        check(d.parse::<i128>().is_ok(), "i128")
    } else if let Some(d) = op.strip_suffix("u64") {
        check(unsigned && d.parse::<u64>().is_ok(), "u64")
    } else if let Some(d) = op.strip_suffix("i64") {
        check(d.parse::<i64>().is_ok(), "i64")
    } else if let Some(d) = op.strip_suffix("i32") {
        check(d.parse::<i32>().is_ok(), "i32")
    } else if unsigned {
        check(
            op.strip_suffix("u32").unwrap_or(op).parse::<u32>().is_ok(),
            "u32",
        )
    } else {
        Ok(None)
    }
}
impl Arithmetic {
    fn parse(op: &str) -> Option<Self> {
        Some(match op {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "/" => Self::Div,
            "%" => Self::Rem,
            _ => return None,
        })
    }
}

impl Comparison {
    fn parse(op: &str) -> Option<Self> {
        Some(match op {
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            _ => return None,
        })
    }
}

impl Logic {
    fn parse(op: &str) -> Option<Self> {
        Some(match op {
            "!" => Self::Not,
            "&&" => Self::And,
            "||" => Self::Or,
            _ => return None,
        })
    }
}

impl Checker<'_> {
    pub(super) fn projection(
        &mut self,
        base: &Type,
        index: &Expr,
        at: usize,
    ) -> Result<(Op, Type)> {
        if let Some(item) = base.item() {
            self.effects.insert(Effect::Trap(Trap::Bounds));
            return Ok((Op::Get, item.clone()));
        }
        if base.as_str() == "Bytes" {
            self.effects.insert(Effect::Trap(Trap::Bounds));
            return Ok((Op::ByteAt, "u32".into()));
        }
        let fields = base
            .tuple_fields(self.c)
            .ok_or((at, "expected vector or tuple".to_owned()))?;
        let i = index
            .op
            .parse::<usize>()
            .map_err(|_| (at, "tuple field requires a literal index".to_string()))?;
        let t = fields
            .get(i)
            .cloned()
            .ok_or((at, "tuple index out of range".to_owned()))?;
        Ok((Op::Project(i), t))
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
        if e.op.starts_with("$@") {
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
        // Keep an explicit suffix until contextual inference has finished.
        // The backend and tuple projections expect canonical u32 digits.
        if e.op.ends_with("u32") && signed_literal(&e.op) {
            e.op.truncate(e.op.len() - 3);
        }
        if e.op == "neg:" {
            let at = e.at;
            let operand = self.expr(&mut e.args[0])?;
            if !matches!(operand.ty.as_str(), "i32" | "i64" | "i128" | "i256") {
                return Err((at, "negation requires a signed integer".into()));
            }
            let ty = operand.ty.clone();
            let zero = Expr::new(at, format!("0{ty}"), Literal, ty.clone(), vec![]);
            self.effects.insert(Effect::Trap(Trap::Arithmetic));
            return Ok(Expr::new(
                at,
                "-",
                Checked(Arithmetic::Sub),
                ty,
                vec![zero, operand],
            ));
        }
        let mut args = Vec::with_capacity(e.args.len());
        let at = e.at;
        let op = e.op.as_str();
        let (kind, t) = if let Some(operation) = Op::parse(op)
            && let Some((resolved, ty)) = self.builtin(
                at,
                op,
                operation,
                e.annotation.take(),
                &mut e.args,
                &mut args,
            )? {
            (Builtin(resolved), ty)
        } else {
            self.application(at, op, &mut e.args, &mut args)?
        };
        // Imported bodies already passed this check in their defining
        // scope. Parent helpers cannot make those built-ins ambiguous.
        if named_call && matches!(kind, Builtin(_) | Construct) {
            self.check_builtin_name(at, &op[1..], e.args.len())?;
        }
        match kind {
            Builtin(Op::Len) if op == ".length" => e.op = "@len".into(),
            Call(_) | TryCall(_) | Require => e.op = op.split_once(':').unwrap().1.into(),
            _ => {}
        }
        check_type_limits(&t, at)?;
        Ok(Expr::new(at, std::mem::take(&mut e.op), kind, t, args))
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
        op: &str,
        operation: Op,
        mut annotation: Option<Box<Type>>,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Option<(Op, Type)>> {
        let result = match op {
            "@concat" if a.len() == 2 => {
                let sequence = self.operand(&mut a[0], args)?;
                if sequence.as_str() != "Bytes" && sequence.item().is_none() {
                    return Err((at, "concat expects bytes or vectors".into()));
                }
                args.push(self.typed(&mut a[1], &sequence)?);
                (operation, sequence)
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
                (operation, result)
            }
            "@hex" if a.len() == 1 && a[0].op.starts_with('"') => {
                args.push(self.typed(&mut a[0], &"String".into())?);
                let digits = &args[0].op[1..args[0].op.len() - 1];
                if digits.is_empty()
                    || !digits.len().is_multiple_of(2)
                    || !digits.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err((at, "expected complete hexadecimal bytes".into()));
                }
                (operation, Type::fixed((digits.len() / 2) as u32))
            }
            "@log" if a.len() == 2 && a[0].op.starts_with('"') => {
                args.push(self.typed(&mut a[0], &"String".into())?);
                args.push(self.value(&mut a[1])?);
                self.effects.insert(Effect::Log);
                (operation, "void".into())
            }
            "@some" if a.len() == 1 => {
                let t = self.operand(&mut a[0], args)?;
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (operation, t.optional())
            }
            "none:" if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (operation, *ty)
            }
            "@interop::to_xdr" if a.len() == 1 => {
                args.push(self.value(&mut a[0])?);
                (operation, "Bytes".into())
            }
            "empty-map:" if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "invalid map entry type".into()));
                }
                (operation, *ty)
            }
            "@is_some" if a.len() == 1 => {
                let opt = self.operand(&mut a[0], args)?;
                let Shape::Optional(_) = opt.shape else {
                    return Err((at, "expected option".into()));
                };
                (operation, "bool".into())
            }
            "@keys" if a.len() == 1 => {
                let map = self.operand(&mut a[0], args)?;
                let (key, _) = map.entries().ok_or((at, "expected map".into()))?;
                (operation, key.clone().vector())
            }
            "@interop::values" => {
                for arg in a.iter_mut() {
                    args.push(self.value(arg)?);
                }
                (operation, Type::from("Val").vector())
            }
            "@wide" if a.len() == 1 => {
                if !matches!(
                    self.operand(&mut a[0], args)?.as_str(),
                    "u32" | "u64" | "i32" | "i64"
                ) {
                    return Err((at, "wide expects a 32-bit or 64-bit integer".into()));
                }
                (operation, "i128".into())
            }
            "empty-vec:" if let Some(ty) = annotation.take() => {
                if !ty.valid(self.c) {
                    return Err((at, "unsupported vector element".into()));
                }
                (operation, *ty)
            }
            "@unpack" if a.len() == 1 => {
                args.push(self.value(&mut a[0])?);
                let row = &args[0].ty;
                if !self.c.records.contains_key(row.as_str())
                    || self.c.local_records.contains(row.as_str())
                {
                    return Err((at, "expected a contract record".into()));
                }
                self.effects.insert(Effect::Trap(Trap::Decode));
                (operation, "void".into())
            }
            "exists:" | "read:" if a.len() == 1 => {
                let target = self.read(&mut a[0], at)?;
                let inner = target.storage().1.ty.clone();
                args.push(target);
                if op == "exists:" {
                    (operation, "bool".into())
                } else {
                    if !inner.option_element(self.c) {
                        return Err((at, "unsupported option element".into()));
                    }
                    (operation, inner.optional())
                }
            }
            "@fold" | "@repeat" | "@repeat_while" | "@buffered_range"
                if a.len() == if op == "@repeat_while" { 4 } else { 3 } =>
            {
                (operation, self.iteration(at, op, a, args)?)
            }
            _ if matches!(
                (op, a.len()),
                ("vec:" | "@host::deploy", _)
                    | ("@len" | "@bytes" | "@g1_neg", 1)
                    | ("@get" | "@remove" | "@g1_add" | "@g1_mul", 2)
                    | ("@verify_ed25519" | "@slice", 3)
            ) =>
            {
                for arg in a {
                    args.push(self.expr(arg)?);
                }
                let mut resolved = operation;
                let t = match (op, args.as_slice()) {
                    ("vec:", [first, rest @ ..])
                        if first.ty != "void" && rest.iter().all(|s| s.ty == first.ty) =>
                    {
                        first.ty.clone().vector()
                    }
                    ("@len", [a])
                        if a.ty == "Bytes" || a.ty.item().is_some() || a.ty.entries().is_some() =>
                    {
                        "u32".into()
                    }
                    ("@slice", [seq, start, end])
                        if (seq.ty == "Bytes" || seq.ty.item().is_some())
                            && start.ty == "u32"
                            && end.ty == "u32" =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        seq.ty.clone()
                    }
                    ("@g1_add", [x, y])
                        if x.ty == y.ty && matches!(x.ty.shape, Shape::Fixed(64 | 96)) =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    ("@g1_mul", [x, scalar])
                        if matches!(x.ty.shape, Shape::Fixed(64 | 96)) && scalar.ty == "u256" =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    ("@g1_neg", [x]) if matches!(x.ty.shape, Shape::Fixed(64 | 96)) => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        x.ty.clone()
                    }
                    ("@get", [base, index]) if index.ty == "u32" => {
                        let (op, ty) = self.projection(&base.ty, index, at)?;
                        resolved = op;
                        ty
                    }
                    ("@remove", [seq, index]) if seq.ty.item().is_some() && index.ty == "u32" => {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        seq.ty.clone()
                    }
                    ("@bytes", [a])
                        if a.ty == "String" || matches!(a.ty.shape, Shape::Fixed(_)) =>
                    {
                        "Bytes".into()
                    }
                    ("@host::deploy", [hash, salt, args])
                        if hash.ty == "Bytes32"
                            && salt.ty == "Bytes32"
                            && (args.ty.item().is_some_and(|item| item == "Val")
                                || matches!(args.ty.shape, Shape::Tuple(_))) =>
                    {
                        self.effects.insert(Effect::Deploy);
                        self.effects.insert(Effect::Env(Environment::SelfAddress));
                        "Address".into()
                    }
                    ("@verify_ed25519", [key, msg, sig])
                        if key.ty == "Bytes32"
                            && (msg.ty == "Bytes32" || msg.ty == "Bytes")
                            && sig.ty == "Bytes64" =>
                    {
                        self.effects.insert(Effect::Trap(Trap::Signature));
                        "void".into()
                    }
                    _ => return Err((at, format!("invalid arguments for {op}"))),
                };
                (resolved, t)
            }
            _ => return self.collection(at, op, operation, a, args),
        };
        Ok(Some(result))
    }

    fn collection(
        &mut self,
        at: usize,
        op: &str,
        operation: Op,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Option<(Op, Type)>> {
        let result = match op {
            "@push" | "@prepend" if a.len() == 2 => {
                let vector = self.operand(&mut a[0], args)?;
                args.push(self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?);
                (operation, vector)
            }
            "@vec_set" if a.len() == 3 => {
                let vector = self.operand(&mut a[0], args)?;
                args.push(self.typed(&mut a[1], &"u32".into())?);
                args.push(self.typed(
                    &mut a[2],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?);
                self.effects.insert(Effect::Trap(Trap::Bounds));
                (operation, vector)
            }
            "@contains" | "@index_of" if a.len() == 2 => {
                let vector = self.operand(&mut a[0], args)?;
                if op == "@contains"
                    && let Some((key, _)) = vector.entries()
                {
                    args.push(self.typed(&mut a[1], key)?);
                    return Ok(Some((Op::HasKey, "bool".into())));
                }
                args.push(self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?);
                (
                    operation,
                    if op == "@contains" {
                        "bool".into()
                    } else {
                        Type::from("u32").optional()
                    },
                )
            }
            _ if matches!((op, a.len()), ("@put", 3) | ("@erase", 2)) => {
                let map = self.operand(&mut a[0], args)?;
                let (key, value) = map.entries().ok_or((at, "expected map".into()))?;
                args.push(self.typed(&mut a[1], key)?);
                if let Some(arg) = a.get_mut(2) {
                    args.push(self.typed(arg, value)?);
                } else {
                    self.effects.insert(Effect::Trap(Trap::Bounds));
                }
                (operation, map)
            }
            _ => return Ok(None),
        };
        Ok(Some(result))
    }

    fn iteration(
        &mut self,
        at: usize,
        op: &str,
        a: &mut [syntax::Expr],
        args: &mut Vec<Expr>,
    ) -> Result<Type> {
        use Kind::Callback;
        // Give literals their callback context before checking the
        // arguments. The full callback signature is still checked below.
        if op == "@fold"
            && let Some(step) = self.c.functions.iter().find(|f| f.name == a[2].op)
            && let [(.., acc), (.., item), _] = step.params.as_slice()
        {
            context(&mut a[0], &item.clone().vector());
            context(&mut a[1], acc);
        }
        let vec = self.operand(&mut a[0], args)?;
        let index = Type::from("u32");
        let elem = if op != "@fold" {
            expect(&vec, &index, at)?;
            None
        } else if vec == "Bytes" {
            Some(&index)
        } else {
            Some(vec.item().ok_or((at, "expected vector".into()))?)
        };
        let acc = self.operand(&mut a[1], args)?;
        for (i, callback) in a.iter_mut().enumerate().skip(2) {
            let predicate = i == 2 && op == "@repeat_while";
            let expected = if predicate { &Type::from("bool") } else { &acc };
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
                step.name.clone(),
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
                    Type::tuple(args.iter().map(|arg| arg.ty.clone()).collect()),
                )
            }
            _ if op.starts_with("call:") || op.starts_with("try:") => {
                let (mode, name) = op.split_once(':').unwrap();
                let f = self
                    .c
                    .interfaces
                    .get(name)
                    .ok_or((at, format!("unknown interface method {name}")))?;
                args.push(self.typed(&mut a[0], &"Address".into())?);
                args.extend(self.args(&mut a[1..], &f.params, at)?);
                if mode == "try" {
                    self.effects.insert(Effect::TryCall(name.into()));
                    match f.output.as_str() {
                        "void" => (TryCall(f.name.clone()), "Outcome".into()),
                        t if super::types::integer(t) || matches!(t, "Address" | "bool") => {
                            (TryCall(f.name.clone()), f.output.clone().optional())
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    self.effects.insert(Effect::Call(name.into()));
                    (Call(f.name.clone()), f.output.clone())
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
                    self.error(&op[8..], at)?;
                    (Require, t)
                }
            }
            _ if let Some(op) = Arithmetic::parse(op) => {
                let t = self.operand(&mut a[0], args)?;
                if !super::types::integer(t.as_str()) {
                    return Err((at, "expected integer operands".into()));
                }
                args.push(self.typed(&mut a[1], &t)?);
                self.effects.insert(Effect::Trap(Trap::Arithmetic));
                (Checked(op), t)
            }
            _ if let Some(op) = Comparison::parse(op) => {
                args.push(self.value(&mut a[0])?);
                let t = &args[0].ty;
                if (matches!(t.shape, Shape::Optional(_)) || t.as_str() == "Val")
                    && !matches!(op, Comparison::Eq | Comparison::Ne)
                {
                    return Err((
                        at,
                        "options and Val support only equality comparisons".into(),
                    ));
                }
                let right = self.typed(&mut a[1], t)?;
                args.push(right);
                (Compare(op), "bool".into())
            }
            _ if let Some(op) = super::Logic::parse(op) => {
                for arg in a.iter_mut() {
                    args.push(self.typed(arg, &"bool".into())?);
                }
                (Logic(op), "bool".into())
            }
            "if:" => {
                args.push(self.typed(&mut a[0], &"bool".into())?);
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
            "true" | "false" => (Literal, "bool".into()),
            _ if op.starts_with('\'') => {
                if !valid_symbol(&op[1..op.len() - 1]) {
                    return Err((at, "invalid symbol".into()));
                }
                (Literal, "Symbol".into())
            }
            _ if op.starts_with('"') => (Literal, "String".into()),
            _ if let Some(ty) = integer_literal(op, at)? => (Literal, ty),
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
        use Kind::{Arm, Binding};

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
                .position(|n| n == &arm.op)
                .ok_or((arm.at, "unknown or repeated variant".into()))?;
            variants.remove(i);
            let fields = match (&t.shape, self.c.schemas.get(t.as_str())) {
                (_, Some(Schema::Union(cases))) => {
                    cases.iter().find(|(n, _)| n == &arm.op).unwrap().1.clone()
                }
                (Shape::Optional(inner), _) if arm.op == "Some" => {
                    vec![(**inner).clone()]
                }
                _ => vec![],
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
                for (binding, field) in bindings.iter_mut().zip(fields) {
                    let n = &binding.op;
                    let id = self.bind(n, field.clone(), binding.at)?;
                    bound.push(Expr::new(binding.at, n, Binding(id), field, vec![]));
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
            arms.push((arm, checked, bound));
        }
        if !variants.is_empty() {
            return Err((at, format!("missing variants: {}", variants.join(", "))));
        }
        let result = result.ok_or((at, "match needs a value arm".into()))?;
        for (arm, checked, mut bound) in arms {
            let value = match checked {
                Some(value) => value,
                None => self.typed(&mut arm.args[0], &result)?,
            };
            bound.insert(0, value);
            let discriminant = match self.c.schemas.get(t.as_str()) {
                Some(Schema::Numeric(cases)) => {
                    Some(cases.iter().find(|(name, _)| *name == arm.op).unwrap().1)
                }
                _ => None,
            };
            args.push(Expr::new(
                arm.at,
                &arm.op,
                Arm { discriminant },
                result.clone(),
                bound,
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
        use Kind::{Builtin, Field, TypeName, Variant};
        let (base, payload) = a.split_first_mut().unwrap();
        let is_local = self.locals.contains_key(&base.op);
        let mut kind = Variant;
        if !is_local && let Some(Schema::Union(cases)) = self.c.schemas.get(&base.op) {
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
        } else if !payload.is_empty() {
            return Err((at, "only union variants take payloads".into()));
        } else if !is_local && let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
            let (_, value) = v
                .iter()
                .find(|(n, _)| n == field)
                .ok_or((at, "unknown numeric variant".into()))?;
            kind = Kind::NumericVariant(*value);
        } else if !is_local && let Some(v) = self.c.enums.get(&base.op) {
            if !v.iter().any(|n| n == field) {
                return Err((at, "unknown variant".into()));
            }
        } else {
            let t = self.operand(base, args)?;
            if field == "length" && (t.item().is_some() || t.entries().is_some() || t == "Bytes") {
                return Ok((Builtin(Op::Len), "u32".into()));
            }
            let (index, (_, field_ty)) = self
                .c
                .records
                .get(t.as_str())
                .and_then(|fs| fs.iter().enumerate().find(|(_, (n, _))| n == field))
                .ok_or((at, "unknown field".into()))?;
            return Ok((Field(index), field_ty.clone()));
        }
        let ty = Type::from(base.op.as_str());
        args.insert(
            0,
            Expr::new(base.at, &base.op, TypeName, ty.clone(), vec![]),
        );
        Ok((kind, ty))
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
                    if self.locals.get(base).map(|(_, ty)| ty.as_str()) != Some(n) {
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
            (Construct, n.into())
        } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(n) {
            if fields.len() != a.len() {
                return Err((at, "wrong tuple field count".into()));
            }
            for (arg, field) in a.iter_mut().zip(fields) {
                args.push(self.typed(arg, field)?);
            }
            (Construct, n.into())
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
