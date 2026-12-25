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
        let fields = if let Shape::Tuple(fields) = &base.shape {
            fields.clone()
        } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(base.as_str()) {
            fields.iter().map(|f| Type::from(f.as_str())).collect()
        } else {
            return Err((at, "expected vector or tuple".into()));
        };
        let i = index
            .op
            .parse::<usize>()
            .map_err(|_| (at, "tuple field requires a literal index".to_string()))?;
        let t = fields
            .into_iter()
            .nth(i)
            .ok_or((at, "tuple index out of range".to_owned()))?;
        Ok((Op::Project(i), t))
    }
    pub(super) fn expr(&mut self, e: &mut Expr) -> Result<Type> {
        use Kind::*;
        let scoped = e.op.starts_with("$@");
        if scoped {
            e.op.remove(0);
        }
        if let Some(ty) = self.native(e)? {
            return Ok(ty);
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
            if !matches!(operand.as_str(), "i32" | "i64" | "i128" | "i256") {
                return Err((at, "negation requires a signed integer".into()));
            }
            e.op = "-".into();
            e.args.insert(
                0,
                Expr {
                    op: format!("0{}", operand.as_str()),
                    args: vec![],
                    at,
                    info: None,
                },
            );
            self.typed(&mut e.args[0], &operand)?;
            self.effects.insert(Effect::Trap(Trap::Arithmetic));
            mark(e, Checked, operand.clone());
            return Ok(operand);
        }
        let a = &mut e.args;
        let at = e.at;
        let op = e.op.as_str();
        let (name, generic) = op
            .split_once('$')
            .map_or((op, None), |(name, t)| (name, Some(t)));
        let operation = Op::parse(name);
        let builtin = || Builtin(operation.expect("checked builtin"));
        let (kind, t): (Kind, Type) = match op {
            "@concat" if a.len() == 2 => {
                let sequence = self.expr(&mut a[0])?;
                if sequence.as_str() != "Bytes" && sequence.item().is_none() {
                    return Err((at, "concat expects bytes or vectors".into()));
                }
                self.typed(&mut a[1], &sequence)?;
                (builtin(), sequence)
            }
            _ if let Some((params, result, effect)) = operation
                .filter(|_| generic.is_none())
                .and_then(signatures::signature)
                .filter(|(params, _, _)| params.len() == a.len()) =>
            {
                for (arg, ty) in a.iter_mut().zip(params) {
                    self.typed(arg, ty)?;
                }
                if let Some(effect) = effect {
                    self.effects.insert(effect);
                }
                (builtin(), result.into())
            }
            "@hex" if a.len() == 1 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                let digits = &a[0].op[1..a[0].op.len() - 1];
                if digits.is_empty()
                    || !digits.len().is_multiple_of(2)
                    || !digits.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err((at, "expected complete hexadecimal bytes".into()));
                }
                (
                    builtin(),
                    Type::from(format!("Bytes{}", digits.len() / 2).as_str()),
                )
            }
            "@log" if a.len() == 2 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                self.value(&mut a[1])?;
                self.effects.insert(Effect::Log);
                (builtin(), "void".into())
            }
            "@some" if a.len() == 1 => {
                let t = self.expr(&mut a[0])?;
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (builtin(), t.optional())
            }
            _ if op.starts_with("none:$") && a.is_empty() => {
                let t = Type::from(generic.unwrap());
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (builtin(), t.optional())
            }
            "@interop::to_xdr" if a.len() == 1 => {
                self.value(&mut a[0])?;
                (builtin(), "Bytes".into())
            }
            _ if op.starts_with("empty-map:$") && a.is_empty() => {
                let ty = Type::from(generic.unwrap());
                if ty.entries().is_none() || !ty.valid(self.c) {
                    return Err((at, "invalid map entry type".into()));
                }
                (builtin(), ty)
            }
            "@is_some" if a.len() == 1 => {
                let opt = self.expr(&mut a[0])?;
                let Shape::Optional(_) = opt.shape else {
                    return Err((at, "expected option".into()));
                };
                (builtin(), "bool".into())
            }
            "@keys" if a.len() == 1 => {
                let map = self.expr(&mut a[0])?;
                let (key, _) = map.entries().ok_or((at, "expected map".into()))?;
                (builtin(), key.clone().vector())
            }
            "@interop::values" => {
                for arg in a.iter_mut() {
                    self.value(arg)?;
                }
                (builtin(), "Vec<Val>".into())
            }
            "@wide" if a.len() == 1 => {
                if !matches!(
                    self.expr(&mut a[0])?.as_str(),
                    "u32" | "u64" | "i32" | "i64"
                ) {
                    return Err((at, "wide expects a 32-bit or 64-bit integer".into()));
                }
                (builtin(), "i128".into())
            }
            _ if op.starts_with("empty-vec:$") && a.is_empty() => {
                let t = Type::from(generic.unwrap());
                if !t.valid(self.c) {
                    return Err((at, "unsupported vector element".into()));
                }
                (builtin(), t.vector())
            }
            "@push" | "@prepend" if a.len() == 2 => {
                let vector = self.expr(&mut a[0])?;
                self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?;
                (builtin(), vector)
            }
            "@vec_set" if a.len() == 3 => {
                let vector = self.expr(&mut a[0])?;
                self.typed(&mut a[1], "u32")?;
                self.typed(
                    &mut a[2],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?;
                self.effects.insert(Effect::Trap(Trap::Bounds));
                (builtin(), vector)
            }
            "@contains" | "@index_of" if a.len() == 2 => {
                let vector = self.expr(&mut a[0])?;
                if op == "@contains"
                    && let Some((key, _)) = vector.entries()
                {
                    self.typed(&mut a[1], key)?;
                    mark(e, Builtin(Op::HasKey), "bool");
                    return Ok("bool".into());
                }
                self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?;
                (
                    builtin(),
                    if op == "@contains" {
                        "bool"
                    } else {
                        "Option<u32>"
                    }
                    .into(),
                )
            }
            _ if matches!((op, a.len()), ("@put", 3) | ("@erase", 2)) => {
                let map = self.expr(&mut a[0])?;
                let (key, value) = map.entries().ok_or((at, "expected map".into()))?;
                self.typed(&mut a[1], key)?;
                if let Some(arg) = a.get_mut(2) {
                    self.typed(arg, value)?;
                } else {
                    self.effects.insert(Effect::Trap(Trap::Bounds));
                }
                (builtin(), map)
            }
            "@unpack" if a.len() == 1 => {
                let row = self.value(&mut a[0])?;
                if !self.c.records.contains_key(row.as_str())
                    || self.c.local_records.contains(row.as_str())
                {
                    return Err((at, "expected a contract record".into()));
                }
                self.effects.insert(Effect::Trap(Trap::Decode));
                (builtin(), "void".into())
            }
            "exists:" | "read:" if a.len() == 1 => {
                let n = a[0].op.trim_start_matches('#').to_owned();
                let t = self.key(&n, &mut a[0].args, at)?;
                let inner = Type::from(t.as_str());
                mark(&mut a[0], Read, inner.clone().optional());
                self.effects.insert(Effect::Read(n));
                if op == "exists:" {
                    (builtin(), "bool".into())
                } else {
                    if !inner.option_element(self.c) {
                        return Err((at, "unsupported option element".into()));
                    }
                    (builtin(), inner.optional())
                }
            }
            "@fold" | "@repeat" | "@repeat_while" | "@buffered_range"
                if a.len() == if op == "@repeat_while" { 4 } else { 3 } =>
            {
                // Give literals their callback context before checking the
                // arguments. The full callback signature is still checked below.
                if op == "@fold"
                    && let Some(step) = self.c.functions.iter().find(|f| f.name == a[2].op)
                    && let [(.., acc), (.., item), _] = step.params.as_slice()
                {
                    context(&mut a[0], &format!("Vec<{item}>"));
                    context(&mut a[1], acc);
                }
                let vec = self.expr(&mut a[0])?;
                let elem = if op != "@fold" {
                    expect(&vec, "u32", at)?;
                    None
                } else if vec == "Bytes" {
                    Some("u32")
                } else {
                    Some(vec.item().ok_or((at, "expected vector".into()))?.as_str())
                };
                let acc = self.expr(&mut a[1])?;
                for (i, callback) in a.iter_mut().enumerate().skip(2) {
                    let predicate = i == 2 && op == "@repeat_while";
                    let expected = if predicate { "bool" } else { acc.as_str() };
                    let step = self
                        .c
                        .functions
                        .iter()
                        .find(|f| {
                            f.name == callback.op
                                && callback.args.is_empty()
                                && f.name != "__constructor"
                        })
                        .ok_or((at, "expected step function".into()))?;
                    if step
                        .params
                        .iter()
                        .map(|p| p.1.as_str())
                        .ne(std::iter::once(acc.as_str()).chain(elem).chain(["u32"]))
                        || step.output != expected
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
                    mark(callback, LocalCall, expected);
                }
                (builtin(), acc)
            }
            "vec:" | "@len" | "@get" | "@remove" | "@host::deploy" | "@verify_ed25519"
            | "@bytes" | "@slice" | "@g1_add" | "@g1_mul" | "@g1_neg" => {
                let types = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                let names = types.iter().map(Type::as_str).collect::<Vec<_>>();
                let mut kind = builtin();
                let t: Type = match (op, names.as_slice()) {
                    ("vec:", [first, ..])
                        if *first != "void" && names.iter().all(|s| s == first) =>
                    {
                        types[0].clone().vector()
                    }
                    ("@len", [_]) if types[0].item().is_some() => "u32".into(),
                    ("@len", [t]) if *t == "Bytes" || types[0].entries().is_some() => "u32".into(),
                    ("@slice", ["Bytes", "u32", "u32"]) => {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        "Bytes".into()
                    }
                    ("@slice", [_, "u32", "u32"]) if types[0].item().is_some() => {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        types[0].clone()
                    }
                    ("@g1_add", [x, y]) if x == y && matches!(*x, "Bytes64" | "Bytes96") => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        types[0].clone()
                    }
                    ("@g1_mul", ["Bytes64" | "Bytes96", "u256"]) => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        types[0].clone()
                    }
                    ("@g1_neg", ["Bytes64" | "Bytes96"]) => {
                        self.effects.insert(Effect::Trap(Trap::Host));
                        types[0].clone()
                    }
                    ("@get", [_, "u32"]) => {
                        let (op, ty) = self.projection(&types[0], &a[1], at)?;
                        kind = Builtin(op);
                        ty
                    }
                    ("@remove", [_, "u32"]) if types[0].item().is_some() => {
                        self.effects.insert(Effect::Trap(Trap::Bounds));
                        types[0].clone()
                    }
                    ("@bytes", [t]) if *t == "String" || byte_length(t).is_some() => "Bytes".into(),
                    ("@host::deploy", ["Bytes32", "Bytes32", args])
                        if *args == "Vec<Val>" || args.starts_with("Tuple<") =>
                    {
                        self.effects.insert(Effect::Deploy);
                        "Address".into()
                    }
                    ("@verify_ed25519", ["Bytes32", "Bytes32" | "Bytes", "Bytes64"]) => {
                        self.effects.insert(Effect::Trap(Trap::Signature));
                        "void".into()
                    }
                    _ => return Err((at, format!("invalid arguments for {op}"))),
                };
                (kind, t)
            }
            "tuple:" => {
                if !(1..=MAX_TUPLE_FIELDS).contains(&a.len()) {
                    return Err((
                        at,
                        format!("tuple requires 1 to {MAX_TUPLE_FIELDS} elements"),
                    ));
                }
                let parts = a
                    .iter_mut()
                    .map(|arg| self.value(arg))
                    .collect::<Result<Vec<_>>>()?;
                (Construct, Type::tuple(parts))
            }
            _ if op.starts_with("call:") || op.starts_with("try:") => {
                let (mode, name) = op.split_once(':').unwrap();
                let f = self
                    .c
                    .interfaces
                    .get(name)
                    .ok_or((at, format!("unknown interface method {name}")))?;
                self.typed(&mut a[0], "Address")?;
                self.args(&mut a[1..], &f.params, at)?;
                if mode == "try" {
                    self.effects.insert(Effect::TryCall(name.into()));
                    match f.output.as_str() {
                        "void" => (TryCall, "Outcome".into()),
                        t if super::types::integer(t) || matches!(t, "Address" | "bool") => {
                            (TryCall, Type::from(f.output.as_str()).optional())
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    self.effects.insert(Effect::Call(name.into()));
                    (Call, f.output.as_str().into())
                }
            }
            _ if (op == "read-default:" && a.len() == 2) || op.starts_with("require:") => {
                let target = &mut a[0];
                let name = target.op.trim_start_matches('#').to_string();
                let t = self.key(&name, &mut target.args, at)?;
                self.effects.insert(Effect::Read(name));
                mark(target, Read, Type::from(t.as_str()).optional());
                if op == "read-default:" {
                    self.typed(&mut a[1], &t)?;
                    (Default, t.as_str().into())
                } else {
                    self.error(&op[8..], at)?;
                    (Require, t.as_str().into())
                }
            }
            "+" | "-" | "*" | "/" | "%" => {
                let t = self.expr(&mut a[0])?;
                if !super::types::integer(t.as_str()) {
                    return Err((at, "expected integer operands".into()));
                }
                self.typed(&mut a[1], &t)?;
                self.effects.insert(Effect::Trap(Trap::Arithmetic));
                (Checked, t)
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let t = self.value(&mut a[0])?;
                if (matches!(t.shape, Shape::Optional(_)) || t == "Val")
                    && !matches!(op, "==" | "!=")
                {
                    return Err((
                        at,
                        "options and Val support only equality comparisons".into(),
                    ));
                }
                self.typed(&mut a[1], &t)?;
                (Compare, "bool".into())
            }
            "!" | "&&" | "||" => {
                for arg in a.iter_mut() {
                    self.typed(arg, "bool")?
                }
                (Logic, "bool".into())
            }
            "if:" => {
                self.typed(&mut a[0], "bool")?;
                let (first, other) = if a[1].op.starts_with("fail:") {
                    (2, 1)
                } else {
                    (1, 2)
                };
                let t = self.expr(&mut a[first])?;
                self.typed(&mut a[other], &t)?;
                (Branch, t)
            }
            "match:" => {
                let t = self.expr(&mut a[0])?;
                let mut variants = self
                    .c
                    .variants(&t)
                    .ok_or((at, "match needs an enum, union or option".into()))?;
                let mut result: Option<Type> = None;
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
                            vec![inner.as_str().into()]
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
                    if !discard {
                        if fields.len() != bindings.len() {
                            return Err((
                                arm.at,
                                "bind every payload field or explicitly discard with (..)".into(),
                            ));
                        }
                        for (binding, field) in bindings.iter_mut().zip(fields) {
                            let n = &binding.op;
                            if self.binding_conflicts(n)
                                || self
                                    .locals
                                    .insert(n.clone(), field.as_str().into())
                                    .is_some()
                            {
                                return Err((binding.at, "duplicate binding".into()));
                            }
                            mark(binding, Value, field.as_str());
                        }
                    }
                    if body.op.starts_with("fail:") {
                        for binding in bindings {
                            self.locals.remove(&binding.op);
                        }
                        continue;
                    }
                    let arm_ty = if let Some(prev) = &result {
                        self.typed(body, prev)?;
                        prev.clone()
                    } else {
                        self.expr(body)?
                    };
                    for binding in bindings {
                        self.locals.remove(&binding.op);
                    }
                    mark(arm, Branch, arm_ty.clone());
                    result = Some(arm_ty);
                }
                if !variants.is_empty() {
                    return Err((at, format!("missing variants: {}", variants.join(", "))));
                }
                let result = result.ok_or((at, "match needs a value arm".into()))?;
                for arm in &mut a[1..] {
                    if arm.args[0].op.starts_with("fail:") {
                        self.typed(&mut arm.args[0], &result)?;
                        mark(arm, Branch, result.clone());
                    }
                }
                (Match, result)
            }
            _ if op.starts_with('.') => {
                let field = &op[1..];
                let (base, payload) = a.split_first_mut().unwrap();
                let is_local = self.locals.contains_key(&base.op);
                if !is_local && let Some(Schema::Union(cases)) = self.c.schemas.get(&base.op) {
                    let (_, types) = cases
                        .iter()
                        .find(|(name, _)| name == field)
                        .ok_or((at, "unknown union variant".into()))?;
                    if payload.len() != types.len() {
                        return Err((at, "wrong union payload length".into()));
                    }
                    for (arg, ty) in payload.iter_mut().zip(types) {
                        self.typed(arg, ty)?;
                    }
                    let t = base.op.clone();
                    mark(base, Value, t.as_str());
                    (Variant, t.as_str().into())
                } else if !payload.is_empty() {
                    return Err((at, "only union variants take payloads".into()));
                } else if !is_local && let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
                    if !v.iter().any(|(n, _)| n == field) {
                        return Err((at, "unknown numeric variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, t.as_str());
                    (Variant, t.as_str().into())
                } else if !is_local && let Some(v) = self.c.enums.get(&base.op) {
                    if !v.iter().any(|n| n == field) {
                        return Err((at, "unknown variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, t.as_str());
                    (Variant, t.as_str().into())
                } else {
                    let t = self.expr(base)?;
                    if field == "length"
                        && (t.item().is_some() || t.entries().is_some() || t == "Bytes")
                    {
                        e.op = "@len".into();
                        mark(e, Builtin(Op::Len), "u32");
                        return Ok("u32".into());
                    }
                    let (_, field_ty) = self
                        .c
                        .records
                        .get(t.as_str())
                        .and_then(|fs| fs.iter().find(|(n, _)| n == field))
                        .ok_or((at, "unknown field".into()))?;
                    (Field, field_ty.as_str().into())
                }
            }
            _ if op.starts_with('@') => {
                let n = &op[1..];
                if let Some(fields) = self.c.records.get(n) {
                    {
                        let mut values = std::mem::take(a);
                        let base = values
                            .last()
                            .and_then(|v| v.op.strip_prefix(".."))
                            .map(str::to_owned);
                        if let Some(base) = &base {
                            if self.locals.get(base).map(Type::as_str) != Some(n) {
                                return Err((
                                    at,
                                    "record update requires a local of the same type".into(),
                                ));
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
                                a.push(Expr {
                                    at,
                                    op: format!(".{field}"),
                                    args: vec![Expr {
                                        at,
                                        op: base.clone(),
                                        args: vec![],
                                        info: None,
                                    }],
                                    info: None,
                                });
                            } else {
                                return Err((
                                    at,
                                    format!("expected field `{field}` in declaration order"),
                                ));
                            }
                        }
                        if values.next().is_some() {
                            return Err((
                                at,
                                "unexpected, repeated or out-of-order record field".into(),
                            ));
                        }
                    }
                    self.args(a, fields, at)?;
                    (Construct, n.into())
                } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(n) {
                    if fields.len() != a.len() {
                        return Err((at, "wrong tuple field count".into()));
                    }
                    for (arg, field) in a.iter_mut().zip(fields) {
                        self.typed(arg, field)?;
                    }
                    (Construct, n.into())
                } else {
                    let f = self
                        .c
                        .functions
                        .iter()
                        .find(|f| f.name == n && n != "__constructor")
                        .ok_or((at, format!("unknown function `{n}`")))?;
                    self.args(a, &f.params, at)?;
                    self.calls.insert(n.into());
                    (LocalCall, f.output.as_str().into())
                }
            }
            "true" | "false" => (Value, "bool".into()),
            _ if op.starts_with('\'') => {
                if !valid_symbol(&op[1..op.len() - 1]) {
                    return Err((at, "invalid symbol".into()));
                }
                (Value, "Symbol".into())
            }
            _ if op.starts_with('"') => (Value, "String".into()),
            _ if let Some(ty) = integer_literal(op, at)? => (Value, ty),
            _ => (
                Value,
                self.locals
                    .get(op)
                    .ok_or((at, format!("unknown value `{op}`")))?
                    .clone(),
            ),
        };
        // Imported bodies already passed this check in their defining
        // scope. Parent helpers cannot make those built-ins ambiguous.
        if !scoped
            && matches!(kind, Builtin(_) | Default | Construct | Field)
            && name.starts_with('@')
            && self
                .c
                .functions
                .iter()
                .any(|f| name[1..] == f.name && f.params.len() == a.len())
        {
            return Err((at, format!("ambiguous builtin call `{}`", &name[1..])));
        }
        match kind {
            Builtin(_) if generic.is_some() => e.op.truncate(name.len()),
            Call | TryCall | Require => e.op = op.split_once(':').unwrap().1.into(),
            _ => {}
        }
        check_type_limits(&t, at)?;
        e.info = Some(Info {
            kind,
            ty: t.clone(),
        });
        Ok(t)
    }
}
