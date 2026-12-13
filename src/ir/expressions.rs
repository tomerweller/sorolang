use super::*;
impl Checker<'_> {
    pub(super) fn expr(&mut self, e: &mut Expr) -> Result<String> {
        use Kind::*;
        let a = &mut e.args;
        let at = e.at;
        let op = e.op.as_str();
        let (kind, t) = match op {
            _ if let Some((params, result, effect)) =
                signatures::signature(op).filter(|(params, _, _)| params.len() == a.len()) =>
            {
                for (arg, ty) in a.iter_mut().zip(params) {
                    self.typed(arg, ty)?;
                }
                if let Some(effect) = effect {
                    self.effects.insert(effect.into());
                }
                (Builtin, result.into())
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
                (Builtin, format!("Bytes{}", digits.len() / 2))
            }
            "@log" if a.len() == 2 && a[0].op.starts_with('"') => {
                self.typed(&mut a[0], "String")?;
                self.expr(&mut a[1])?;
                self.effects.insert("log".into());
                (Builtin, "void".into())
            }
            "@some" if a.len() == 1 => {
                let t = self.expr(&mut a[0])?;
                if !option_element(self.c, &t) {
                    return Err((at, "unsupported option element".into()));
                }
                (Builtin, format!("Option<{t}>"))
            }
            _ if op.starts_with("@none$") && a.is_empty() => {
                let t = &op[6..];
                if !option_element(self.c, t) {
                    return Err((at, "unsupported option element".into()));
                }
                (Builtin, format!("Option<{t}>"))
            }
            "@to_xdr" if a.len() == 1 => {
                self.expr(&mut a[0])?;
                (Builtin, "Bytes".into())
            }
            _ if op.starts_with("@empty_map$") && a.is_empty() => {
                let ty = &op[11..];
                if !valid_type(self.c, ty) {
                    return Err((at, "invalid map entry type".into()));
                }
                (Builtin, ty.into())
            }
            "@is_some" | "@unwrap" if a.len() == 1 => {
                let opt = self.expr(&mut a[0])?;
                let inner = option_inner(&opt).ok_or((at, "expected option".into()))?;
                if op == "@unwrap" {
                    self.effects.insert("trap:unwrap".into());
                    (Builtin, inner.into())
                } else {
                    (Builtin, "bool".into())
                }
            }
            "@keys" if a.len() == 1 => {
                let map = self.expr(&mut a[0])?;
                let (key, _) = map_types(&map).ok_or((at, "expected map".into()))?;
                (Builtin, format!("Vec<{key}>"))
            }
            "@values" => {
                for arg in a {
                    self.expr(arg)?;
                }
                (Builtin, "Vec<Val>".into())
            }
            "@wide" if a.len() == 1 => {
                if !matches!(self.expr(&mut a[0])?.as_str(), "u32" | "u64") {
                    return Err((at, "wide expects u32 or u64".into()));
                }
                (Builtin, "i128".into())
            }
            _ if op.starts_with("@empty_vec$") && a.is_empty() => {
                let t = &op[11..];
                let supported = matches!(
                    t,
                    "Address" | "u32" | "i128" | "Val" | "String" | "Symbol" | "u256" | "Bytes"
                ) || byte_length(t).is_some()
                    || self.c.records.contains_key(t)
                    || self.c.schemas.contains_key(t)
                    || (map_types(t).is_some() && valid_type(self.c, t));
                if !supported {
                    return Err((at, "unsupported vector element".into()));
                }
                (Builtin, format!("Vec<{t}>"))
            }
            "@push" | "@prepend" if a.len() == 2 => {
                let vector = self.expr(&mut a[0])?;
                self.typed(
                    &mut a[1],
                    element(&vector).ok_or((at, "expected vector".into()))?,
                )?;
                (Builtin, vector)
            }
            _ if matches!((op, a.len()), ("@lookup" | "@put", 3) | ("@erase", 2)) => {
                let map = self.expr(&mut a[0])?;
                let (key, value) = map_types(&map).ok_or((at, "expected map".into()))?;
                self.typed(&mut a[1], key)?;
                if let Some(arg) = a.get_mut(2) {
                    self.typed(arg, value)?;
                }
                (Builtin, if op == "@lookup" { value.into() } else { map })
            }
            _ if op.starts_with("@fixed$") && a.len() == 1 && byte_length(&op[7..]).is_some() => {
                self.typed(&mut a[0], "Bytes")?;
                self.effects.insert("trap:decode".into());
                (Builtin, op[7..].into())
            }
            _ if op.starts_with("@decode$") && a.len() == 1 => {
                let t = &op[8..];
                if !matches!(t, "Symbol" | "i128" | "Values" | "Fields" | "Bytes")
                    && !self.c.records.contains_key(t)
                {
                    return Err((at, "unsupported decode target".into()));
                }
                self.typed(&mut a[0], "Val")?;
                self.effects.insert("trap:decode".into());
                (
                    Builtin,
                    match t {
                        "Values" => "Vec<Val>",
                        "Fields" => "Map<Symbol,Val>",
                        _ => t,
                    }
                    .into(),
                )
            }
            "network_id" => {
                self.effects.insert("read:network".into());
                (Builtin, "Bytes32".into())
            }
            "ledger_timestamp" => {
                self.effects.insert("read:timestamp".into());
                (Builtin, "u64".into())
            }
            "unit" => (Builtin, "Unit".into()),
            "no_id" => (Builtin, "OptionalId".into()),
            "@present" | "@optional" if a.len() == 1 => {
                let n = a[0].op.trim_start_matches('#').to_owned();
                let t = self.key(&n, &mut a[0].args, at)?;
                mark(&mut a[0], Read, &format!("Option<{t}>"));
                self.effects.insert(format!("read:{n}"));
                (
                    Builtin,
                    if op == "@present" {
                        "bool".into()
                    } else {
                        format!("Option<{t}>")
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
                    Some(element(&vec).ok_or((at, "expected vector".into()))?)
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
                    || step.output != acc
                {
                    return Err((
                        at,
                        "step must take (accumulator, [item,] index) and return accumulator".into(),
                    ));
                }
                self.calls.insert(step.name.clone());
                mark(&mut a[2], LocalCall, &acc);
                (Fold, acc)
            }
            "@vec" | "@len" | "@contains" | "@get" | "@remove" | "@deploy" | "@pair"
            | "@verify_ed25519" | "@verify_secp256r1" | "@bytes" | "@slice" | "@g1_add"
            | "@g1_mul" | "@g1_neg" | "@vec_set" | "@index_of" => {
                let types = a
                    .iter_mut()
                    .map(|arg| self.expr(arg))
                    .collect::<Result<Vec<_>>>()?;
                let names = types.iter().map(String::as_str).collect::<Vec<_>>();
                let t = match (op, names.as_slice()) {
                    ("@vec", [first, ..]) if names.iter().all(|s| s == first) => {
                        format!("Vec<{first}>")
                    }
                    ("@len", [v]) if element(v).is_some() => "u32".into(),
                    ("@len", [t]) if *t == "Bytes" || map_types(t).is_some() => "u32".into(),
                    ("@slice", ["Bytes", "u32", "u32"]) => "Bytes".into(),
                    ("@slice", [v, "u32", "u32"]) if element(v).is_some() => v.to_string(),
                    ("@vec_set", [v, "u32", item]) if element(v) == Some(*item) => (*v).into(),
                    ("@g1_add", [x, y]) if x == y && matches!(*x, "Bytes64" | "Bytes96") => {
                        x.to_string()
                    }
                    ("@g1_mul", [x @ ("Bytes64" | "Bytes96"), "u256"]) => x.to_string(),
                    ("@g1_neg", [x @ ("Bytes64" | "Bytes96")]) => x.to_string(),
                    ("@contains", [v, t]) if element(v) == Some(*t) => "bool".into(),
                    ("@index_of", [v, t]) if element(v) == Some(*t) => "Option<u32>".into(),
                    ("@get", [v, "u32"]) if element(v).is_some() => element(v).unwrap().into(),
                    ("@get", [v, "u32"]) => {
                        let Some(Schema::Tuple(fields)) = self.c.schemas.get(*v) else {
                            return Err((at, "expected vector or tuple struct".into()));
                        };
                        a[1].op
                            .replace('_', "")
                            .parse::<usize>()
                            .ok()
                            .and_then(|i| fields.get(i))
                            .cloned()
                            .ok_or((at, "tuple field requires an in-range literal index".into()))?
                    }
                    ("@remove", [v, "u32"]) if element(v).is_some() => v.to_string(),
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
                    ("@pair", ["i128", "i128"]) => "Pair".into(),
                    ("@pair", ["Address", "i128"]) => "AddressAmount".into(),
                    _ => return Err((at, format!("invalid arguments for {op}"))),
                };
                (Builtin, t)
            }
            _ if op.ends_with("i32") && op.as_bytes()[0].is_ascii_digit() => {
                op[..op.len() - 3]
                    .parse::<i32>()
                    .map_err(|_| (at, "invalid i32 literal".into()))?;
                (Builtin, "i32".into())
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
                (Construct, format!("Tuple<{}>", parts.join(",")))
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
                        "OptionalId"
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
                            (TryCall, format!("Option<{}>", f.output))
                        }
                        _ => return Err((at, "unsupported recoverable result type".into())),
                    }
                } else {
                    (Call, f.output.clone())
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
                    (Default, t)
                } else {
                    self.error(&op[8..], at)?;
                    (Require, t)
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
                if t.starts_with("Option<") && !matches!(op, "==" | "!=") {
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
                let mut result: Option<String> = None;
                for arm in &mut a[1..] {
                    let i = variants
                        .iter()
                        .position(|n| n == &arm.op)
                        .ok_or((arm.at, "unknown or repeated variant".into()))?;
                    variants.remove(i);
                    let (body, bindings) = arm.args.split_first_mut().unwrap();
                    if !bindings.is_empty() {
                        let Some(Schema::Union(cases)) = self.c.schemas.get(&t) else {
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
                                || self.locals.insert(n.clone(), field.clone()).is_some()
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
                    (Variant, t)
                } else if !payload.is_empty() {
                    return Err((at, "only union variants take payloads".into()));
                } else if let Some(Schema::Numeric(v)) = self.c.schemas.get(&base.op) {
                    if !v.iter().any(|(n, _)| n == field) {
                        return Err((at, "unknown numeric variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t)
                } else if let Some(v) = self.c.enums.get(&base.op) {
                    if !v.iter().any(|n| n == field) {
                        return Err((at, "unknown variant".into()));
                    }
                    let t = base.op.clone();
                    mark(base, Value, &t);
                    (Variant, t)
                } else {
                    let t = self.expr(base)?;
                    let (_, field_ty) = self
                        .c
                        .records
                        .get(&t)
                        .and_then(|fs| fs.iter().find(|(n, _)| n == field))
                        .ok_or((at, "unknown field".into()))?;
                    (Field, field_ty.clone())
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
                    (LocalCall, f.output.clone())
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
        mark(e, kind, &t);
        Ok(t)
    }
}
