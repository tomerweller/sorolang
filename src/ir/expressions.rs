use super::*;
impl Checker<'_> {
    pub(super) fn expr(&mut self, e: &mut Expr) -> Result<Type> {
        use Kind::*;
        let a = &mut e.args;
        let at = e.at;
        let op = e.op.as_str();
        let (name, generic) = op
            .split_once('$')
            .map_or((op, None), |(name, t)| (name, Some(t)));
        let operation = Op::parse(name);
        let builtin = || Builtin(operation.expect("checked builtin"));
        let (kind, t): (Kind, Type) = match op {
            _ if let Some((params, result, effect)) = operation
                .filter(|_| generic.is_none())
                .and_then(signatures::signature)
                .filter(|(params, _, _)| params.len() == a.len()) =>
            {
                for (arg, ty) in a.iter_mut().zip(params) {
                    self.typed(arg, ty)?;
                }
                if let Some(effect) = effect {
                    self.effects.insert(effect.into());
                }
                (builtin(), result.into())
            }
            "@hex" if a.len() == 1 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                let digits = a[0].op.trim_matches('"');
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
                self.expr(&mut a[1])?;
                self.effects.insert("log".into());
                (builtin(), "void".into())
            }
            "@some" if a.len() == 1 => {
                let t = self.expr(&mut a[0])?;
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (builtin(), t.optional())
            }
            _ if op.starts_with("@none$") && a.is_empty() => {
                let t = Type::from(generic.unwrap());
                if !t.option_element(self.c) {
                    return Err((at, "unsupported option element".into()));
                }
                (builtin(), t.optional())
            }
            "@to_xdr" if a.len() == 1 => {
                self.expr(&mut a[0])?;
                (builtin(), "Bytes".into())
            }
            _ if op.starts_with("@empty_map$") && a.is_empty() => {
                let ty = generic.unwrap();
                if !valid_type(self.c, ty) {
                    return Err((at, "invalid map entry type".into()));
                }
                (builtin(), ty.into())
            }
            "@is_some" | "@unwrap" if a.len() == 1 => {
                let opt = self.expr(&mut a[0])?;
                let Shape::Optional(inner) = opt.shape else {
                    return Err((at, "expected option".into()));
                };
                if op == "@unwrap" {
                    self.effects.insert("trap:unwrap".into());
                    (builtin(), *inner)
                } else {
                    (builtin(), "bool".into())
                }
            }
            "@keys" if a.len() == 1 => {
                let map = self.expr(&mut a[0])?;
                let (key, _) = map.entries().ok_or((at, "expected map".into()))?;
                (builtin(), key.clone().vector())
            }
            "@values" => {
                for arg in a {
                    self.expr(arg)?;
                }
                (builtin(), "Vec<Val>".into())
            }
            "@wide" if a.len() == 1 => {
                if !matches!(self.expr(&mut a[0])?.as_str(), "u32" | "u64") {
                    return Err((at, "wide expects u32 or u64".into()));
                }
                (builtin(), "i128".into())
            }
            _ if op.starts_with("@empty_vec$") && a.is_empty() => {
                let t = generic.unwrap();
                if !valid_type(self.c, t) {
                    return Err((at, "unsupported vector element".into()));
                }
                (builtin(), Type::from(t).vector())
            }
            "@push" | "@prepend" if a.len() == 2 => {
                let vector = self.expr(&mut a[0])?;
                self.typed(
                    &mut a[1],
                    vector.item().ok_or((at, "expected vector".into()))?,
                )?;
                (builtin(), vector)
            }
            _ if matches!((op, a.len()), ("@lookup" | "@put", 3) | ("@erase", 2)) => {
                let map = self.expr(&mut a[0])?;
                let (key, value) = map.entries().ok_or((at, "expected map".into()))?;
                self.typed(&mut a[1], key)?;
                if let Some(arg) = a.get_mut(2) {
                    self.typed(arg, value)?;
                }
                (builtin(), if op == "@lookup" { value.clone() } else { map })
            }
            _ if op.starts_with("@fixed$")
                && a.len() == 1
                && generic.and_then(byte_length).is_some() =>
            {
                self.typed(&mut a[0], "Bytes")?;
                self.effects.insert("trap:decode".into());
                (builtin(), generic.unwrap().into())
            }
            _ if op.starts_with("@decode$") && a.len() == 1 => {
                let t = generic.unwrap();
                if !valid_type(self.c, t) {
                    return Err((at, "unsupported decode target".into()));
                }
                self.typed(&mut a[0], "Val")?;
                self.effects.insert("trap:decode".into());
                (builtin(), t.into())
            }
            "network_id" => {
                self.effects.insert("read:network".into());
                (builtin(), "Bytes32".into())
            }
            "ledger_timestamp" => {
                self.effects.insert("read:timestamp".into());
                (builtin(), "u64".into())
            }
            "unit" => (builtin(), "Unit".into()),
            "@present" | "@optional" if a.len() == 1 => {
                let n = a[0].op.trim_start_matches('#').to_owned();
                let t = self.key(&n, &mut a[0].args, at)?;
                mark(&mut a[0], Read, &format!("Option<{t}>"));
                self.effects.insert(format!("read:{n}"));
                (
                    builtin(),
                    if op == "@present" {
                        "bool".into()
                    } else {
                        Type::from(t.as_str()).optional()
                    },
                )
            }
            "@fold" | "@repeat" if a.len() == 3 => {
                let vec = self.expr(&mut a[0])?;
                let elem = if op == "@repeat" {
                    expect(&vec, "u32", at)?;
                    None
                } else if vec == "Bytes" {
                    Some("u32")
                } else {
                    Some(vec.item().ok_or((at, "expected vector".into()))?.as_str())
                };
                let acc = self.expr(&mut a[1])?;
                let step = self
                    .c
                    .functions
                    .iter()
                    .find(|f| {
                        f.name == a[2].op && a[2].args.is_empty() && f.name != "__constructor"
                    })
                    .ok_or((at, "expected step function".into()))?;
                if step
                    .params
                    .iter()
                    .map(|p| p.1.as_str())
                    .ne(std::iter::once(acc.as_str()).chain(elem).chain(["u32"]))
                    || step.output != acc.as_str()
                {
                    return Err((
                        at,
                        "step must take (accumulator, [item,] index) and return accumulator".into(),
                    ));
                }
                self.calls.insert(step.name.clone());
                mark(&mut a[2], LocalCall, &acc);
                (builtin(), acc)
            }
            "@vec" | "@len" | "@contains" | "@get" | "@remove" | "@deploy" | "@verify_ed25519"
            | "@verify_secp256r1" | "@bytes" | "@slice" | "@g1_add" | "@g1_mul" | "@g1_neg"
            | "@vec_set" | "@index_of" => {
                let types = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                let names = types.iter().map(Type::as_str).collect::<Vec<_>>();
                let mut kind = builtin();
                let t: Type = match (op, names.as_slice()) {
                    ("@vec", [first, ..]) if names.iter().all(|s| s == first) => {
                        types[0].clone().vector()
                    }
                    ("@len", [_]) if types[0].item().is_some() => "u32".into(),
                    ("@len", [t]) if *t == "Bytes" || types[0].entries().is_some() => "u32".into(),
                    ("@slice", ["Bytes", "u32", "u32"]) => "Bytes".into(),
                    ("@slice", [_, "u32", "u32"]) if types[0].item().is_some() => types[0].clone(),
                    ("@vec_set", [v, "u32", _]) if types[0].item() == Some(&types[2]) => {
                        (*v).into()
                    }
                    ("@g1_add", [x, y]) if x == y && matches!(*x, "Bytes64" | "Bytes96") => {
                        types[0].clone()
                    }
                    ("@g1_mul", ["Bytes64" | "Bytes96", "u256"]) => types[0].clone(),
                    ("@g1_neg", ["Bytes64" | "Bytes96"]) => types[0].clone(),
                    ("@contains", [_, _]) if types[0].item() == Some(&types[1]) => "bool".into(),
                    ("@index_of", [_, _]) if types[0].item() == Some(&types[1]) => {
                        "Option<u32>".into()
                    }
                    ("@get", [_, "u32"]) if types[0].item().is_some() => {
                        types[0].item().unwrap().clone()
                    }
                    ("@get", [v, "u32"]) => {
                        let index = a[1].op.replace('_', "").parse::<usize>().map_err(|_| {
                            (at, "tuple field requires a literal index".to_string())
                        })?;
                        kind = Builtin(Op::Project(index));
                        if let Shape::Tuple(fields) = &types[0].shape {
                            fields.get(index).cloned()
                        } else if let Some(Schema::Tuple(fields)) = self.c.schemas.get(*v) {
                            fields.get(index).map(|f| Type::from(f.as_str()))
                        } else {
                            return Err((at, "expected vector or tuple".into()));
                        }
                        .ok_or((at, "tuple index out of range".into()))?
                    }
                    ("@remove", [_, "u32"]) if types[0].item().is_some() => types[0].clone(),
                    ("@bytes", [t]) if *t == "String" || byte_length(t).is_some() => "Bytes".into(),
                    ("@deploy", ["Bytes32", "Bytes32", args])
                        if *args == "Vec<Val>" || args.starts_with("Tuple<") =>
                    {
                        self.effects.insert("deploy".into());
                        "Address".into()
                    }
                    ("@verify_ed25519", ["Bytes32", "Bytes32" | "Bytes", "Bytes64"])
                    | ("@verify_secp256r1", ["Bytes65", "Bytes32", "Bytes64"]) => {
                        self.effects.insert("trap:signature".into());
                        "void".into()
                    }
                    _ => return Err((at, format!("invalid arguments for {op}"))),
                };
                (kind, t)
            }
            _ if op.ends_with("i32") && op.as_bytes()[0].is_ascii_digit() => {
                let value = op[..op.len() - 3]
                    .parse::<i32>()
                    .map_err(|_| (at, "invalid i32 literal".into()))?;
                (Builtin(Op::I32(value)), "i32".into())
            }
            "self" => (Value, "Address".into()),
            "ledger_sequence" | "max_live_until_ledger" => {
                self.effects.insert("read:sequence".into());
                (Value, "u32".into())
            }
            "@tuple" => {
                let parts = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                (Construct, Type::tuple(parts))
            }
            "@address" | "@muxed_id" => {
                if a.len() != 1 {
                    return Err((at, "expected one muxed address".into()));
                }
                self.typed(&mut a[0], "MuxedAddress")?;
                (
                    Field,
                    if op == "@address" {
                        "Address"
                    } else {
                        "Option<u64>"
                    }
                    .into(),
                )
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
                self.effects.insert(op.to_string());
                if mode == "try" {
                    match f.output.as_str() {
                        "void" => (TryCall, "Outcome".into()),
                        "u64" | "u32" | "i128" | "Address" | "bool" => {
                            (TryCall, Type::from(f.output.as_str()).optional())
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    (Call, f.output.as_str().into())
                }
            }
            _ if op.ends_with("u128") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 4]
                    .replace('_', "")
                    .parse::<u128>()
                    .map_err(|_| (at, "invalid u128 literal".into()))?;
                (Value, "u128".into())
            }
            _ if op.ends_with("i128") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 4]
                    .replace('_', "")
                    .parse::<i128>()
                    .map_err(|_| (at, "invalid i128 literal".into()))?;
                (Value, "i128".into())
            }
            _ if op == "??" || op.starts_with("require:") => {
                let target = &mut a[0];
                let name = target.op.trim_start_matches('#').to_string();
                let t = self.key(&name, &mut target.args, at)?;
                self.effects.insert(format!("read:{name}"));
                mark(target, Read, &format!("Option<{t}>"));
                if op == "??" {
                    self.typed(&mut a[1], &t)?;
                    (Default, t.as_str().into())
                } else {
                    self.error(&op[8..], at)?;
                    (Require, t.as_str().into())
                }
            }
            "+" | "-" | "*" | "/" => {
                let t = self.expr(&mut a[0])?;
                if !matches!(t.as_str(), "i128" | "u128" | "u32" | "i32") {
                    return Err((at, "expected integer operands".into()));
                }
                self.typed(&mut a[1], &t)?;
                self.effects.insert("trap:arithmetic".into());
                (Checked, t)
            }
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let t = self.expr(&mut a[0])?;
                if matches!(t.shape, Shape::Optional(_)) && !matches!(op, "==" | "!=") {
                    return Err((at, "options support only equality comparisons".into()));
                }
                self.typed(&mut a[1], &t)?;
                (Compare, "bool".into())
            }
            "!" | "&&" | "||" => {
                for arg in a {
                    self.typed(arg, "bool")?
                }
                (Logic, "bool".into())
            }
            "if:" => {
                self.typed(&mut a[0], "bool")?;
                let t = self.expr(&mut a[1])?;
                self.typed(&mut a[2], &t)?;
                (Branch, t)
            }
            "match:" => {
                let t = self.expr(&mut a[0])?;
                let mut variants = self
                    .c
                    .variants(&t)
                    .ok_or((at, "match needs an enum or union".into()))?;
                let mut result: Option<Type> = None;
                for arm in &mut a[1..] {
                    let i = variants
                        .iter()
                        .position(|n| n == &arm.op)
                        .ok_or((arm.at, "unknown or repeated variant".into()))?;
                    variants.remove(i);
                    let (body, bindings) = arm.args.split_first_mut().unwrap();
                    if !bindings.is_empty() {
                        let Some(Schema::Union(cases)) = self.c.schemas.get(t.as_str()) else {
                            return Err((arm.at, "only union cases have payloads".into()));
                        };
                        let (_, fields) = cases.iter().find(|(n, _)| n == &arm.op).unwrap();
                        if fields.len() != bindings.len() {
                            return Err((arm.at, "wrong number of payload bindings".into()));
                        }
                        for (binding, field) in bindings.iter_mut().zip(fields) {
                            let n = &binding.op;
                            if reserved(n)
                                || self.c.storage.contains_key(n)
                                || self
                                    .locals
                                    .insert(n.clone(), field.as_str().into())
                                    .is_some()
                            {
                                return Err((binding.at, "duplicate binding".into()));
                            }
                            mark(binding, Value, field);
                        }
                    }
                    let t = self.expr(body)?;
                    for binding in bindings {
                        self.locals.remove(&binding.op);
                    }
                    if let Some(prev) = &result {
                        expect(&t, prev, arm.at)?
                    }
                    mark(arm, Branch, &t);
                    result = Some(t);
                }
                if !variants.is_empty() {
                    return Err((at, format!("missing variants: {}", variants.join(", "))));
                }
                (Match, result.unwrap())
            }
            _ if op.starts_with('.') => {
                let field = &op[1..];
                let (base, payload) = a.split_first_mut().unwrap();
                if let Some(Schema::Union(cases)) = self.c.schemas.get(&base.op) {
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
                    mark(base, Value, &t);
                    (Variant, t.as_str().into())
                } else if !payload.is_empty() {
                    return Err((at, "only union variants take payloads".into()));
                } else if let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
                    if !v.iter().any(|(n, _)| n == field) {
                        return Err((at, "unknown numeric variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t.as_str().into())
                } else if let Some(v) = self.c.enums.get(&base.op) {
                    if !v.iter().any(|n| n == field) {
                        return Err((at, "unknown variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t.as_str().into())
                } else {
                    let t = self.expr(base)?;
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
            _ if op.starts_with('\'') => (Value, "Symbol".into()),
            _ if op.starts_with('"') => (Value, "String".into()),
            _ if op.as_bytes()[0].is_ascii_digit() => {
                op.replace('_', "")
                    .parse::<u32>()
                    .map_err(|_| (at, "invalid u32 literal".into()))?;
                (Value, "u32".into())
            }
            _ => (
                Value,
                self.locals
                    .get(op)
                    .ok_or((at, format!("unknown value `{op}`")))?
                    .clone(),
            ),
        };
        match kind {
            Builtin(_) if generic.is_some() => e.op.truncate(name.len()),
            Call | TryCall | Require => e.op = op.split_once(':').unwrap().1.into(),
            _ => {}
        }
        e.info = Some(Info {
            kind,
            ty: t.clone(),
        });
        Ok(t)
    }
}
