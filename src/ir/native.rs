//! Context-dependent literals and collection expressions. Resolve these before
//! lowering so the backend sees the same operations as for named built-ins.
use super::*;

pub(crate) fn context(e: &mut Expr, want: &str) {
    if integer(want) && want != "u32" {
        if e.op == "neg:"
            && want.starts_with('i')
            && e.args[0].op.bytes().all(|b| b.is_ascii_digit())
        {
            e.op = format!("-{}{want}", e.args.remove(0).op);
        } else if e.op.bytes().all(|b| b.is_ascii_digit()) && !e.op.is_empty() {
            e.op.push_str(want);
        }
    }
    match e.op.trim_start_matches('$') {
        "none" if let Some(t) = option_inner(want) => e.op = format!("none:${t}"),
        "empty-vec:" if let Some(t) = element(want) => e.op = format!("empty-vec:${t}"),
        "empty-map:" if map_types(want).is_some() => e.op = format!("empty-map:${want}"),
        "map:" if map_types(want).is_some() => e.op = format!("map:{want}"),
        "test-map:" if let Some((key, value)) = map_types(want) => {
            for [k, v] in e.args.as_chunks_mut::<2>().0 {
                context(k, key);
                context(v, value);
            }
        }
        "vec:" if let Some(t) = element(want) => {
            for a in &mut e.args {
                context(a, t)
            }
        }
        "tuple:" if let Some(fields) = tuple_fields(want) => {
            for (a, t) in e.args.iter_mut().zip(fields) {
                context(a, t)
            }
        }
        "@some" if let Some(t) = option_inner(want) => {
            for a in &mut e.args {
                context(a, t)
            }
        }
        "if:" => {
            for a in e.args.iter_mut().skip(1) {
                context(a, want)
            }
        }
        _ => (),
    }
}

impl Checker<'_> {
    fn authorization(&self, e: &mut Expr) -> Result<()> {
        let at = e.at;
        let mut call = e.args.remove(0);
        let name = call.op.strip_prefix("call:").unwrap();
        let method = self
            .c
            .interfaces
            .get(name)
            .ok_or_else(|| (at, format!("unknown interface method {name}")))?;
        let target = call.args.remove(0);
        let node = |op: &str, args| Expr::node(at, op, args);
        let context = node(
            "@ContractContext",
            vec![
                node(":contract", vec![target]),
                node(
                    ":fn_name",
                    vec![node(&format!("'{}'", method.name), vec![])],
                ),
                node(":args", vec![node(&format!("auth-args:{name}"), call.args)]),
            ],
        );
        let invocation = node(
            "@SubContractInvocation",
            vec![
                node(":context", vec![context]),
                node(":sub_invocations", vec![node("@interop::values", vec![])]),
            ],
        );
        let entry = node(
            "@interop::values",
            vec![node("'Contract'", vec![]), invocation],
        );
        *e = node(
            "@interop::authorize_calls",
            vec![node("@interop::values", vec![entry])],
        );
        Ok(())
    }

    pub(super) fn native(&mut self, e: &mut Expr) -> Result<Option<Type>> {
        let at = e.at;
        if let Some(name) = e.op.strip_prefix("bind:") {
            let value = self.value(&mut e.args[0])?;
            if self.binding_conflicts(name) || self.locals.insert(name.into(), value).is_some() {
                return Err((at, "duplicate binding".into()));
            }
            let ty = self.value(&mut e.args[1])?;
            self.locals.remove(name);
            mark(e, Kind::Builtin(Op::Bind), ty.clone());
            return Ok(Some(ty));
        }
        if e.op == "@deploy"
            && e.args.len() == 3
            && !self
                .c
                .functions
                .iter()
                .any(|f| f.name == "deploy" && f.params.len() == 3)
        {
            e.op = "@host::deploy".into()
        }
        if e.op == "authorize:" {
            self.authorization(e)?
        }
        if let Some(name) = e.op.strip_prefix("auth-args:") {
            self.args(&mut e.args, &self.c.interfaces[name].params, at)?;
            e.op = "@interop::values".into();
            mark(e, Kind::Builtin(Op::Values), "Vec<Val>");
            return Ok(Some("Vec<Val>".into()));
        }
        if let Some(name) = e.op.strip_prefix('#')
            && self.locals.contains_key(name)
            && e.args.len() == 1
        {
            e.args.insert(0, Expr::node(at, name, vec![]));
            e.op = "@get".into();
        }
        if e.op == ".append" && e.args.len() == 2 && !self.c.schemas.contains_key(&e.args[0].op) {
            e.op = "@push".into()
        }
        if let Some(target) = e.op.strip_prefix("map:") {
            if e.args.len() > 96 {
                return Err((at, "at most 48 map entries per literal".into()));
            }
            let ty = if target.is_empty() {
                let k = self.value(&mut e.args[0])?;
                let v = self.value(&mut e.args[1])?;
                format!("Map<{k},{v}>")
            } else {
                target.to_owned()
            };
            check_type_limits(&ty, at)?;
            let map = Type::from(ty.as_str());
            if !map.valid(self.c) {
                return Err((at, "invalid map entry type".into()));
            }
            let (key, value) = map.entries().unwrap();
            let mut m = Expr::node(at, "empty-map:", vec![]);
            mark(&mut m, Kind::Builtin(Op::EmptyMap), map.clone());
            let mut args = std::mem::take(&mut e.args).into_iter();
            while let Some(mut k) = args.next() {
                let mut v = args.next().unwrap();
                if k.info.is_none() {
                    self.typed(&mut k, key)?;
                    self.typed(&mut v, value)?;
                }
                m = Expr::node(at, "@put", vec![m, k, v]);
                mark(&mut m, Kind::Builtin(Op::Put), map.clone());
            }
            *e = m;
            return Ok(Some(map));
        }
        if let Some(to) = e.op.strip_prefix("cast:") {
            if matches!(
                e.args[0].op.trim_start_matches('$'),
                "empty-vec:" | "empty-map:" | "none" | "map:"
            ) {
                let ty = Type::from(to);
                self.typed(&mut e.args[0], &ty)?;
                *e = e.args.remove(0);
                return Ok(Some(ty));
            }
            let mut from = self.value(&mut e.args[0])?;
            // Reuse the checked i128 conversions. Widening first is exact
            // even for u64::MAX, and keeps the operand single-evaluation.
            if matches!(from.as_str(), "i32" | "u32" | "i64" | "u64")
                && integer(to)
                && from.as_str() != to
                && to != "i128"
            {
                let mut wide = Expr::node(at, "@wide", std::mem::take(&mut e.args));
                mark(&mut wide, Kind::Builtin(Op::Wide), "i128");
                if to == "u256" {
                    let mut unsigned = Expr::node(at, "@as_u128", vec![wide]);
                    mark(&mut unsigned, Kind::Builtin(Op::AsU128), "u128");
                    self.effects.insert("trap:arithmetic".into());
                    e.args.push(unsigned);
                    from = "u128".into();
                } else {
                    e.args.push(wide);
                    from = "i128".into();
                }
            }
            let op = match (from.as_str(), to) {
                ("i32" | "u32" | "i64" | "u64", "i128") => Op::Wide,
                ("u256", "u128") => Op::NarrowU128,
                ("i256", "i128") => Op::NarrowI128,
                ("Bytes", t) if byte_length(t).is_some() => Op::Fixed,
                ("Val", t) if valid_type(self.c, t) => Op::Decode,
                _ => Op::parse(&format!("@as_{to}"))
                    .filter(|op| {
                        signatures::signature(*op).is_some_and(|(p, _, _)| p == [from.as_str()])
                    })
                    .ok_or_else(|| {
                        (
                            at,
                            format!(
                                "unsupported conversion from {} to {}",
                                source_name(&from),
                                source_name(to)
                            ),
                        )
                    })?,
            };
            if matches!(op, Op::Fixed | Op::Decode) {
                self.effects.insert("trap:decode".into());
            } else if let Some((_, _, Some(effect))) = signatures::signature(op) {
                self.effects.insert(effect.into());
            }
            let ty = Type::from(to);
            e.op = Op::ALL.iter().find(|(_, v)| *v == op).unwrap().0.into();
            mark(e, Kind::Builtin(op), ty.clone());
            return Ok(Some(ty));
        }
        if e.op == ".with" && e.args.len() == 3 && !self.c.schemas.contains_key(&e.args[0].op) {
            let t = self.value(&mut e.args[0])?;
            let (op, k, v) = match &t.shape {
                Shape::Map(k, v) => (Op::Put, k.as_str(), v.as_str()),
                Shape::Vector(v) => (Op::VecSet, "u32", v.as_str()),
                _ if t == "Bytes" => (Op::SetByte, "u32", "u32"),
                _ => return Err((at, "with requires a map, vector or bytes".into())),
            };
            self.typed(&mut e.args[1], k)?;
            self.typed(&mut e.args[2], v)?;
            if op != Op::Put {
                self.effects.insert("trap:bounds".into());
            }
            mark(e, Kind::Builtin(op), t.clone());
            return Ok(Some(t));
        }
        if e.op == "default:" || e.op.starts_with("demand:") {
            let failure = e.op.strip_prefix("demand:").map(str::to_owned);
            let mut source = e.args.remove(0);
            let (op, t) =
                if source.op.starts_with('#') || matches!(source.op.as_str(), "@get" | "$@get") {
                    if source.op.starts_with('#') {
                        source
                            .args
                            .insert(0, Expr::node(at, &source.op[1..], vec![]));
                    }
                    let [mut map, mut key]: [Expr; 2] = source
                        .args
                        .try_into()
                        .map_err(|_| (at, "expected one map index".to_owned()))?;
                    let m = self.value(&mut map)?;
                    if let Some((k, v)) = m.entries() {
                        self.typed(&mut key, k)?;
                        e.args.splice(..0, [map, key]);
                        (Op::LookupOr, v.clone())
                    } else {
                        self.typed(&mut key, "u32")?;
                        let (projection, item) = self.projection(&m, &key, at)?;
                        let Shape::Optional(v) = &item.shape else {
                            return Err((at, "expected an optional element".into()));
                        };
                        let mut get = Expr::node(at, "@get", vec![map, key]);
                        mark(&mut get, Kind::Builtin(projection), item.clone());
                        e.args.insert(0, get);
                        (Op::OrElse, (**v).clone())
                    }
                } else {
                    let Shape::Optional(v) = self.value(&mut source)?.shape else {
                        return Err((
                            at,
                            "expected an option, map index or optional(storage)".into(),
                        ));
                    };
                    e.args.insert(0, source);
                    (Op::OrElse, *v)
                };
            if let Some(error) = failure {
                if op == Op::OrElse && error == "trap" {
                    self.effects.insert("trap:unwrap".into());
                    mark(e, Kind::Builtin(Op::Unwrap), t.clone());
                    return Ok(Some(t));
                }
                e.args.push(Expr::node(at, format!("fail:{error}"), vec![]));
            }
            self.typed(e.args.last_mut().unwrap(), &t)?;
            mark(e, Kind::Builtin(op), t.clone());
            return Ok(Some(t));
        }
        Ok(None)
    }
}
