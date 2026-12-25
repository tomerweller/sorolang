//! Context-dependent literals and collection expressions. Resolve these before
//! lowering so the backend sees the same operations as for named built-ins.
use super::*;

pub(crate) fn context(e: &mut syntax::Expr, want: &Type) {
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
    fn authorization(&self, e: &mut syntax::Expr) -> Result<()> {
        let at = e.at;
        let mut call = e.args.remove(0);
        let name = call.op.strip_prefix("call:").unwrap();
        let method = self
            .c
            .interfaces
            .get(name)
            .ok_or_else(|| (at, format!("unknown interface method {name}")))?;
        let target = call.args.remove(0);
        let node = |op: &str, args| syntax::Expr::node(at, op, args);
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

    pub(super) fn native(&mut self, e: &mut syntax::Expr) -> Result<Option<Expr>> {
        let at = e.at;
        if let Some(name) = e.op.strip_prefix("bind:") {
            let value = self.value(&mut e.args[0])?;
            let id = self.bind(name, value.ty.clone(), at)?;
            let body = self.value(&mut e.args[1])?;
            self.locals.remove(name);
            return Ok(Some(Expr::new(
                at,
                &e.op,
                Kind::Builtin(Op::Bind(id)),
                body.ty.clone(),
                vec![value, body],
            )));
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
            let args = self.args(&mut e.args, &self.c.interfaces[name].params, at)?;
            return Ok(Some(Expr::new(
                at,
                "@interop::values",
                Kind::Builtin(Op::Values),
                Type::from("Val").vector(),
                args,
            )));
        }
        if let Some(name) = e.op.strip_prefix('#')
            && self.locals.contains_key(name)
            && e.args.len() == 1
        {
            e.args.insert(0, syntax::Expr::node(at, name, vec![]));
            e.op = "@get".into();
        }
        if e.op == ".append" && e.args.len() == 2 && !self.c.schemas.contains_key(&e.args[0].op) {
            e.op = "@push".into()
        }
        if e.op == "map:" {
            if e.args.len() > 96 {
                return Err((at, "at most 48 map entries per literal".into()));
            }
            let mut entries = e.args.as_chunks_mut::<2>().0.iter_mut();
            let mut first = None;
            let map = if let Some(target) = e.annotation.take() {
                *target
            } else {
                let [key, value] = entries.next().unwrap();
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
            let mut m = Expr::new(
                at,
                "empty-map:",
                Kind::Builtin(Op::EmptyMap),
                map.clone(),
                vec![],
            );
            let rest = entries.map(|[k, v]| Ok([self.typed(k, key)?, self.typed(v, value)?]));
            for pair in first.into_iter().map(Ok).chain(rest) {
                let [k, v] = pair?;
                m = Expr::new(
                    at,
                    "@put",
                    Kind::Builtin(Op::Put),
                    map.clone(),
                    vec![m, k, v],
                );
            }
            return Ok(Some(m));
        }
        if e.op == "cast:" {
            let ty = *e.annotation.take().expect("cast target");
            let to = ty.as_str();
            if matches!(
                e.args[0].op.trim_start_matches('$'),
                "empty-vec:" | "empty-map:" | "none" | "map:"
            ) {
                return self.typed(&mut e.args[0], &ty).map(Some);
            }
            let mut operand = self.value(&mut e.args[0])?;
            // Reuse the checked i128 conversions. Widening first is exact
            // even for u64::MAX, and keeps the operand single-evaluation.
            if matches!(operand.ty.as_str(), "i32" | "u32" | "i64" | "u64")
                && integer(to)
                && operand.ty.as_str() != to
                && to != "i128"
            {
                operand = Expr::new(at, "@wide", Kind::Builtin(Op::Wide), "i128", vec![operand]);
                if to == "u256" {
                    operand = Expr::new(
                        at,
                        "@as_u128",
                        Kind::Builtin(Op::AsU128),
                        "u128",
                        vec![operand],
                    );
                    self.effects.insert(Effect::Trap(Trap::Arithmetic));
                }
            }
            let from = &operand.ty;
            let op = match (from.as_str(), to) {
                ("i32" | "u32" | "i64" | "u64", "i128") => Op::Wide,
                ("u256", "u128") => Op::NarrowU128,
                ("i256", "i128") => Op::NarrowI128,
                ("Bytes", _) if matches!(ty.shape, Shape::Fixed(_)) => Op::Fixed,
                ("Val", _) if ty.valid(self.c) => Op::Decode,
                _ => Op::parse(&format!("@as_{to}"))
                    .filter(|op| {
                        signatures::signature(*op)
                            .is_some_and(|(p, _, _)| p.as_slice() == std::slice::from_ref(from))
                    })
                    .ok_or_else(|| {
                        (
                            at,
                            format!(
                                "unsupported conversion from {} to {}",
                                source_name(from),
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
            let name = Op::ALL.iter().find(|(_, v)| *v == op).unwrap().0;
            return Ok(Some(Expr::new(
                at,
                name,
                Kind::Builtin(op),
                ty,
                vec![operand],
            )));
        }
        if e.op == ".with" && e.args.len() == 3 && !self.c.schemas.contains_key(&e.args[0].op) {
            let base = self.value(&mut e.args[0])?;
            let t = &base.ty;
            let index = Type::from("u32");
            let (op, k, v) = match &t.shape {
                Shape::Map(k, v) => (Op::Put, k.as_ref(), v.as_ref()),
                Shape::Vector(v) => (Op::VecSet, &index, v.as_ref()),
                _ if t == "Bytes" => (Op::SetByte, &index, &index),
                _ => return Err((at, "with requires a map, vector or bytes".into())),
            };
            let key = self.typed(&mut e.args[1], k)?;
            let value = self.typed(&mut e.args[2], v)?;
            if op != Op::Put {
                self.effects.insert(Effect::Trap(Trap::Bounds));
            }
            return Ok(Some(Expr::new(
                at,
                &e.op,
                Kind::Builtin(op),
                t.clone(),
                vec![base, key, value],
            )));
        }
        if e.op == "default:" || e.op.starts_with("demand:") {
            let failure = e.op.strip_prefix("demand:").map(str::to_owned);
            let mut source = e.args.remove(0);
            let (op, t, mut args) =
                if source.op.starts_with('#') || matches!(source.op.as_str(), "@get" | "$@get") {
                    if source.op.starts_with('#') {
                        source
                            .args
                            .insert(0, syntax::Expr::node(at, &source.op[1..], vec![]));
                    }
                    let [mut map, mut key]: [syntax::Expr; 2] = source
                        .args
                        .try_into()
                        .map_err(|_| (at, "expected one map index".to_owned()))?;
                    let map = self.value(&mut map)?;
                    if let Some((k, v)) = map.ty.entries() {
                        let key = self.typed(&mut key, k)?;
                        (Op::LookupOr, v.clone(), vec![map, key])
                    } else {
                        let key = self.typed(&mut key, &"u32".into())?;
                        let (projection, item) = self.projection(&map.ty, &key, at)?;
                        let Shape::Optional(v) = &item.shape else {
                            return Err((at, "expected an optional element".into()));
                        };
                        let get = Expr::new(
                            at,
                            "@get",
                            Kind::Builtin(projection),
                            item.clone(),
                            vec![map, key],
                        );
                        (Op::OrElse, (**v).clone(), vec![get])
                    }
                } else {
                    let source = self.value(&mut source)?;
                    let Shape::Optional(v) = &source.ty.shape else {
                        return Err((at, "expected an option, map index or storage read".into()));
                    };
                    (Op::OrElse, (**v).clone(), vec![source])
                };
            if let Some(error) = failure {
                if op == Op::OrElse && error == "trap" {
                    self.effects.insert(Effect::Trap(Trap::Unwrap));
                    return Ok(Some(Expr::new(
                        at,
                        &e.op,
                        Kind::Builtin(Op::Unwrap),
                        t,
                        args,
                    )));
                }
                e.args
                    .push(syntax::Expr::node(at, format!("fail:{error}"), vec![]));
            }
            args.push(self.typed(e.args.last_mut().unwrap(), &t)?);
            return Ok(Some(Expr::new(at, &e.op, Kind::Builtin(op), t, args)));
        }
        Ok(None)
    }
}
