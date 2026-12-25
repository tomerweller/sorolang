//! Context-dependent literals and collection expressions. Resolve these before
//! lowering so the backend sees the same operations as for named built-ins.
use super::*;

pub(crate) fn context(e: &mut Expr, want: &Type) {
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
        "none" if matches!(want.shape, Shape::Optional(_)) => {
            e.op = "none:".into();
            e.annotation = Some(Box::new(want.clone()));
        }
        "empty-vec:" if want.item().is_some() => e.annotation = Some(Box::new(want.clone())),
        "empty-map:" | "map:" if want.entries().is_some() => {
            e.annotation = Some(Box::new(want.clone()))
        }
        "test-map:" if let Some((key, value)) = want.entries() => {
            for [k, v] in e.args.as_chunks_mut::<2>().0 {
                context(k, key);
                context(v, value);
            }
        }
        "vec:" if let Some(t) = want.item() => {
            for a in &mut e.args {
                context(a, t)
            }
        }
        "tuple:" if let Shape::Tuple(fields) = &want.shape => {
            for (a, t) in e.args.iter_mut().zip(fields) {
                context(a, t)
            }
        }
        "@some" if let Shape::Optional(t) = &want.shape => {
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
            let ty = Type::from("Val").vector();
            mark(e, Kind::Builtin(Op::Values), ty.clone());
            return Ok(Some(ty));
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
        if e.op == "map:" {
            if e.args.len() > 96 {
                return Err((at, "at most 48 map entries per literal".into()));
            }
            let map = if let Some(target) = e.annotation.take() {
                *target
            } else {
                let k = self.value(&mut e.args[0])?;
                let v = self.value(&mut e.args[1])?;
                Type::map(k, v)
            };
            check_type_limits(&map, at)?;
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
        if e.op == "cast:" {
            let ty = *e.annotation.take().expect("cast target");
            let to = ty.as_str();
            if matches!(
                e.args[0].op.trim_start_matches('$'),
                "empty-vec:" | "empty-map:" | "none" | "map:"
            ) {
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
                    self.effects.insert(Effect::Trap(Trap::Arithmetic));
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
                ("Bytes", _) if matches!(ty.shape, Shape::Fixed(_)) => Op::Fixed,
                ("Val", _) if ty.valid(self.c) => Op::Decode,
                _ => Op::parse(&format!("@as_{to}"))
                    .filter(|op| {
                        signatures::signature(*op)
                            .is_some_and(|(p, _, _)| p.as_slice() == std::slice::from_ref(&from))
                    })
                    .ok_or_else(|| {
                        (
                            at,
                            format!(
                                "unsupported conversion from {} to {}",
                                source_name(&from),
                                source_name(&ty)
                            ),
                        )
                    })?,
            };
            if matches!(op, Op::Fixed | Op::Decode) {
                self.effects.insert(Effect::Trap(Trap::Decode));
            } else if let Some((_, _, Some(effect))) = signatures::signature(op) {
                self.effects.insert(effect);
            }
            e.op = Op::ALL.iter().find(|(_, v)| *v == op).unwrap().0.into();
            mark(e, Kind::Builtin(op), ty.clone());
            return Ok(Some(ty));
        }
        if e.op == ".with" && e.args.len() == 3 && !self.c.schemas.contains_key(&e.args[0].op) {
            let t = self.value(&mut e.args[0])?;
            let index = Type::from("u32");
            let (op, k, v) = match &t.shape {
                Shape::Map(k, v) => (Op::Put, k.as_ref(), v.as_ref()),
                Shape::Vector(v) => (Op::VecSet, &index, v.as_ref()),
                _ if t == "Bytes" => (Op::SetByte, &index, &index),
                _ => return Err((at, "with requires a map, vector or bytes".into())),
            };
            self.typed(&mut e.args[1], k)?;
            self.typed(&mut e.args[2], v)?;
            if op != Op::Put {
                self.effects.insert(Effect::Trap(Trap::Bounds));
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
                        self.typed(&mut key, &"u32".into())?;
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
                        return Err((at, "expected an option, map index or storage read".into()));
                    };
                    e.args.insert(0, source);
                    (Op::OrElse, *v)
                };
            if let Some(error) = failure {
                if op == Op::OrElse && error == "trap" {
                    self.effects.insert(Effect::Trap(Trap::Unwrap));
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
