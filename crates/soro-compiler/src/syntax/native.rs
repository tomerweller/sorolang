use super::*;
use std::collections::BTreeSet;

impl Parser<'_> {
    pub(super) fn collection(&mut self, at: usize) -> Result<Expr> {
        if self.eat(":") {
            self.need("]")?;
            return Ok(Expr::new(
                at,
                ExprKind::Map {
                    entries: vec![],
                    annotation: None,
                },
            ));
        }
        if self.eat("]") {
            return Ok(Expr::new(
                at,
                ExprKind::Vec {
                    items: vec![],
                    annotation: None,
                },
            ));
        }
        let first = self.expr(0)?;
        if self.eat(":") {
            let mut entries = vec![(first, self.expr(0)?)];
            while !self.list_end("]")? {
                let key = self.expr(0)?;
                self.need(":")?;
                entries.push((key, self.expr(0)?));
            }
            Ok(Expr::new(
                at,
                ExprKind::Map {
                    entries,
                    annotation: None,
                },
            ))
        } else {
            let mut items = vec![first];
            while !self.list_end("]")? {
                items.push(self.expr(0)?);
            }
            Ok(Expr::new(
                at,
                ExprKind::Vec {
                    items,
                    annotation: None,
                },
            ))
        }
    }

    pub(super) fn authorization(&mut self, at: usize, principal: Expr, call: Expr) -> Result<Expr> {
        let ExprKind::Member {
            base,
            name: method,
            args: Some(call_args),
        } = call.kind
        else {
            return Err((
                at,
                "expected target.method(arguments) after authorizes".into(),
            ));
        };
        let mut args = vec![
            principal,
            *base,
            Expr::new(at, ExprKind::Symbol(method)),
            Expr::new(
                at,
                ExprKind::Vec {
                    items: call_args,
                    annotation: None,
                },
            ),
        ];
        if self.eat("with") {
            args.push(self.expr(5)?);
        }
        Ok(Expr::env(at, test_helpers::helper::auth, args))
    }

    pub(super) fn test_value(&mut self) -> Result<Expr> {
        let at = self.at();
        let next = self.tokens.get(self.pos + 1).map(|t| t.0);
        if matches!(self.token(), "mock" | "deny") && next == Some("auth") {
            let kind = if self.token() == "mock" {
                ExprKind::MockAuth
            } else {
                ExprKind::DenyAuth
            };
            self.pos += 2;
            return Ok(Expr::new(at, kind));
        }
        if self.token() == "setup" && next != Some("(") {
            self.pos += 1;
            let slot = self.ident()?;
            let indices = self.indices()?;
            self.need("=")?;
            let value = Box::new(self.expr(0)?);
            return Ok(Expr::new(
                at,
                ExprKind::Setup {
                    slot,
                    indices,
                    value,
                },
            ));
        }
        if self.token() == "mock" && next == Some("call") {
            self.pos += 1;
            let call = self.expr(0)?;
            let ExprKind::InterfaceCall {
                try_call: false,
                method,
                target,
                args,
            } = call.kind
            else {
                return Err((at, "expected interface call".into()));
            };
            self.need("=>")?;
            let response = Box::new(self.expr(0)?);
            return Ok(Expr::new(
                at,
                ExprKind::MockCall {
                    method,
                    target,
                    args,
                    response,
                },
            ));
        }
        let mut value = self.expr(0)?;
        if self.eat("fails") {
            let expected = if self.token().starts_with(|c: char| c.is_ascii_digit()) {
                self.expr(7)?
            } else {
                let name = self.failure_target()?;
                if let Some((group, case)) = name.split_once('.') {
                    Expr::new(
                        at,
                        ExprKind::Member {
                            base: Box::new(Expr::new(at, ExprKind::Ident(group.into()))),
                            name: case.into(),
                            args: None,
                        },
                    )
                } else {
                    Expr::new(at, ExprKind::Ident(name))
                }
            };
            value = Expr::new(
                at,
                ExprKind::Binary {
                    op: BinaryOp::Eq,
                    left: Box::new(Expr::env(at, test_helpers::helper::fails, vec![value])),
                    right: Box::new(Expr::env(at, test_helpers::helper::error, vec![expected])),
                },
            );
        }
        Ok(value)
    }
}

// Only unshadowed indexed storage can turn `name[key]` into a ledger read.
// Singleton reads and setup statements have their own explicit syntax.
pub(super) fn resolve_test(test: &mut TestCase, c: &Contract) {
    let mut slots: BTreeSet<_> = c
        .storage
        .iter()
        .filter(|(name, st)| !st.indices.is_empty() && !TestCase::reserved(name))
        .map(|(name, _)| name.as_str())
        .collect();
    for (param, _) in &test.params {
        slots.remove(param.as_str());
    }
    for step in &mut test.checks {
        resolve(step, c, &mut slots);
    }
}

fn resolve(e: &mut Expr, c: &Contract, slots: &mut BTreeSet<&str>) {
    // The contract wins a name collision. Explicit env:: remains unambiguous.
    let declared = |name: &str| {
        c.constructs(name)
            || c.functions.iter().any(|f| f.public && f.name == name)
            || c.exports.iter().any(|export| {
                c.modules.get(&export.module).is_some_and(|(module, _, _)| {
                    export
                        .methods(&module.groups)
                        .iter()
                        .any(|method| method == name)
                })
            })
    };
    match &mut e.kind {
        ExprKind::Index { base, indices }
            if let ExprKind::Ident(slot) = &base.kind
                && slots.contains(slot.as_str()) =>
        {
            let slot = slot.clone();
            let indices = std::mem::take(indices);
            e.kind = ExprKind::Inspect { slot, indices };
        }
        ExprKind::Call {
            name,
            scope: CallScope::Local,
            args,
        } if test_helpers::is_test_helper(name) && !declared(name) => {
            let args = std::mem::take(args);
            *e = Expr::env(e.at, name, args);
        }
        _ => (),
    }
    // The count is in the outer scope. Neither the index nor bindings in
    // the body shadow a storage name after the loop ends.
    let mut resolve_loop = |index: &str, count: &mut Expr, body: &mut [Expr]| {
        resolve(count, c, slots);
        let mut inner = slots.clone();
        inner.remove(index);
        for step in body {
            resolve(step, c, &mut inner);
        }
    };
    if let ExprKind::For { index, count, body } = &mut e.kind {
        return resolve_loop(index, count, body);
    }
    if let ExprKind::NamespacedCall {
        ns: Namespace::Env,
        name,
        args,
    } = &mut e.kind
    {
        if name == test_helpers::helper::collect
            && let [count, index, body] = args.as_mut_slice()
            && let ExprKind::Ident(index) = &index.kind
        {
            return resolve_loop(index, count, std::slice::from_mut(body));
        }
        if name == test_helpers::helper::inspect
            && let [arg] = args.as_slice()
            && let ExprKind::Ident(slot) = &arg.kind
        {
            e.kind = ExprKind::Inspect {
                slot: slot.clone(),
                indices: vec![],
            };
            return;
        }
    }
    // Apply the outer type while `some` still identifies the optional layer.
    // The test host receives just the wrapped value (or Void for `none`).
    let context = |arg: &mut Expr, ty: &Type| {
        let mode = crate::ir::LiteralContext::Test {
            some_is_declared: declared("some"),
        };
        crate::ir::context(arg, ty, mode);
    };
    match &mut e.kind {
        ExprKind::TestLet {
            annotation: Some(ty),
            value,
            ..
        } => context(value, ty),
        ExprKind::Setup {
            slot,
            indices,
            value,
        } => {
            if let Some(st) = c.storage.get(slot) {
                for (arg, ty) in indices
                    .iter_mut()
                    .chain([value.as_mut()])
                    .zip(st.indices.iter().chain([&st.ty]))
                {
                    context(arg, ty);
                }
            }
        }
        ExprKind::Inspect { slot, indices } => {
            if let Some(st) = c.storage.get(slot) {
                for (arg, ty) in indices.iter_mut().zip(&st.indices) {
                    context(arg, ty);
                }
            }
        }
        _ => (),
    }
    for child in e.children_mut() {
        resolve(child, c, slots);
    }
    match &mut e.kind {
        ExprKind::TestLet { name, .. } => {
            slots.remove(name.as_str());
        }
        ExprKind::None(_) => e.kind = ExprKind::Ident("unit".into()),
        ExprKind::Call {
            name,
            scope: CallScope::Local,
            args,
        } if name == "some" && args.len() == 1 && !declared("some") => {
            *e = args.remove(0);
        }
        ExprKind::NamespacedCall {
            ns: Namespace::Env,
            name,
            args,
        } if name == test_helpers::helper::ledger
            && let [a0, a1] = args.as_slice()
            && matches!(&a0.kind, ExprKind::FieldArg { name, .. } if name == "sequence")
            && matches!(&a1.kind, ExprKind::FieldArg { name, .. } if name == "timestamp") =>
        {
            for arg in args.iter_mut() {
                if let ExprKind::FieldArg { value, .. } = &arg.kind {
                    *arg = Expr::clone(value);
                }
            }
            context(&mut args[1], &Type::U64);
        }
        _ => (),
    }
}
