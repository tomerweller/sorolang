use super::*;

impl Expr {
    pub(crate) fn node(at: usize, op: impl Into<String>, args: Vec<Self>) -> Self {
        Self {
            at,
            op: op.into(),
            args,
            annotation: None,
        }
    }
}

impl Parser<'_> {
    pub(super) fn collection(&mut self, at: usize) -> Result<Expr> {
        let mut items = vec![];
        let map = if self.eat(":") {
            self.need("]")?;
            true
        } else if self.eat("]") {
            false
        } else {
            items.push(self.expr(0)?);
            let map = self.eat(":");
            if map {
                items.push(self.expr(0)?)
            }
            while !self.list_end("]")? {
                items.push(self.expr(0)?);
                if map {
                    self.need(":")?;
                    items.push(self.expr(0)?)
                }
            }
            map
        };
        let op = match (self.testing, map, items.is_empty()) {
            (true, true, _) => "test-map:",
            (false, true, true) => "empty-map:",
            (false, false, true) => "empty-vec:",
            (false, true, false) => "map:",
            (_, false, _) => "vec:",
        };
        Ok(Expr::node(at, op, items))
    }

    pub(super) fn authorization(
        &mut self,
        at: usize,
        principal: Expr,
        mut call: Expr,
    ) -> Result<Expr> {
        let Some(method) = call.op.strip_prefix('.').and_then(|m| m.strip_suffix("()")) else {
            return Err((
                at,
                "expected target.method(arguments) after authorizes".into(),
            ));
        };
        let target = call.args.remove(0);
        let mut args = vec![
            principal,
            target,
            Expr::node(at, format!("'{method}'"), vec![]),
            Expr::node(at, "vec:", call.args),
        ];
        if self.eat("with") {
            args.push(self.expr(5)?)
        }
        Ok(Expr::node(at, "@env::auth", args))
    }

    pub(super) fn test_value(&mut self) -> Result<Expr> {
        let at = self.at();
        let next = self.tokens.get(self.pos + 1).map(|t| t.0);
        if matches!(self.token(), "mock" | "deny") && next == Some("auth") {
            let op = if self.token() == "mock" {
                "mock auth"
            } else {
                "deny auth"
            };
            self.pos += 2;
            return Ok(Expr::node(at, op, vec![]));
        }
        if self.token() == "setup" && next != Some("(") {
            self.pos += 1;
            let slot = self.ident()?;
            let mut args = self.indices()?;
            self.need("=")?;
            args.push(self.expr(0)?);
            return Ok(Expr::node(at, format!("@setup:{slot}"), args));
        }
        if self.token() == "mock" && next == Some("call") {
            self.pos += 1;
            let mut call = self.expr(0)?;
            if !call.op.starts_with("call:") {
                return Err((at, "expected interface call".into()));
            }
            self.need("=>")?;
            call.op.insert_str(0, "@mock:");
            call.args.push(self.expr(0)?);
            return Ok(call);
        }
        let mut value = self.expr(0)?;
        if self.eat("fails") {
            let expected = if self.token().starts_with(|c: char| c.is_ascii_digit()) {
                self.expr(7)?
            } else {
                let name = self.failure_target()?;
                Expr::node(at, name, vec![])
            };
            value = Expr::node(
                at,
                "==",
                vec![
                    Expr::node(at, "@env::fails", vec![value]),
                    Expr::node(at, "@env::error", vec![expected]),
                ],
            );
        }
        Ok(value)
    }
}

// Resolve test helpers only after the fixture's declarations are available.
// A contract method wins a name collision. Explicit env:: remains unambiguous.
pub(super) fn resolve_test(e: &mut Expr, c: &Contract) {
    let at = e.at;
    let public_method = |name: &str| {
        c.functions.iter().any(|f| f.public && f.name == name)
            || c.exports.iter().any(|export| {
                c.modules.get(&export.module).is_some_and(|(module, _, _)| {
                    export
                        .methods(&module.groups)
                        .iter()
                        .any(|method| method == name)
                })
            })
    };
    if let Some(slot) = e.op.strip_prefix('#') {
        if c.storage.contains_key(slot) {
            e.op = format!("@inspect:{slot}");
        } else if e.args.len() == 1 {
            e.args.insert(0, Expr::node(at, slot, vec![]));
            e.op = "@env::get".into();
        }
    } else if let Some(name) = e.op.strip_prefix('@')
        && let Some(helper) = super::test_helpers::test_helper(name)
        && !public_method(name)
    {
        e.op = helper.into();
    }
    if e.op == super::test_helpers::helper::inspect
        && e.args.len() == 1
        && e.args[0].args.is_empty()
    {
        e.op = format!("@inspect:{}", e.args.remove(0).op);
        return;
    }
    // Apply the outer type while `some` still identifies the optional layer.
    // The test host receives just the wrapped value (or Void for `none`).
    let context = |arg: &mut Expr, ty: &Type| crate::ir::context(arg, ty, public_method("some"));
    match e.op.as_str() {
        op if op.starts_with("let:") => {
            if let Some(ty) = &e.annotation {
                context(&mut e.args[0], ty);
            }
        }
        op if op.starts_with("@setup:") || op.starts_with("@inspect:") => {
            if let Some(st) = c.storage.get(op.split_once(':').unwrap().1) {
                for (arg, ty) in e.args.iter_mut().zip(st.indices.iter().chain([&st.ty])) {
                    context(arg, ty);
                }
            }
        }
        _ => (),
    }
    for arg in &mut e.args {
        resolve_test(arg, c)
    }
    match e.op.as_str() {
        "none" | "none:" if e.args.is_empty() => *e = Expr::node(at, "unit", vec![]),
        "@some" if e.args.len() == 1 && !public_method("some") => *e = e.args.remove(0),
        "@env::ledger"
            if e.args.len() == 2 && e.args[0].op == ":sequence" && e.args[1].op == ":timestamp" =>
        {
            for arg in &mut e.args {
                *arg = arg.args.remove(0)
            }
            context(&mut e.args[1], &Type::U64);
        }
        _ => (),
    }
}
