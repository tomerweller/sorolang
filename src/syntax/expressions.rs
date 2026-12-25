use super::*;

const MAX_DEPTH: usize = 64;

// A chain of binary operators or projections grows the tree without
// recursing in the parser. Check the composed tree before handing it to
// recursive consumers (including Clone and Drop).
fn check_depth(e: &Expr, remaining: usize) -> Result<()> {
    if remaining == 0 && !e.args.is_empty() {
        return Err((e.at, "expression too deeply nested".into()));
    }
    for child in &e.args {
        check_depth(child, remaining - 1)?;
    }
    Ok(())
}

impl Parser<'_> {
    pub(super) fn indices(&mut self) -> Result<Vec<Expr>> {
        let mut args = vec![];
        if self.eat("[") {
            loop {
                args.push(self.expr(0)?);
                if self.list_end("]")? {
                    break;
                }
            }
        }
        Ok(args)
    }
    pub(super) fn args(&mut self) -> Result<Vec<Expr>> {
        self.call_args(false)
    }
    fn call_args(&mut self, error_helper: bool) -> Result<Vec<Expr>> {
        if self.newline() {
            return Err((self.at(), "keep `(` on the call line".into()));
        }
        let mut items = vec![];
        self.need("(")?;
        if !self.eat(")") {
            loop {
                if self.eat(".") {
                    let at = self.at();
                    self.need(".")?;
                    let base = self.ident()?;
                    items.push(Expr {
                        op: format!("..{base}"),
                        at,
                        args: vec![],
                        annotation: None,
                        info: None,
                    });
                } else if self
                    .token()
                    .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && self.tokens.get(self.pos + 1).is_some_and(|t| t.0 == ":")
                    && self.tokens.get(self.pos + 2).is_some_and(|t| t.0 != ":")
                {
                    let at = self.at();
                    let field = self.ident()?;
                    self.need(":")?;
                    items.push(Expr {
                        op: format!(":{field}"),
                        at,
                        args: vec![self.expr(0)?],
                        annotation: None,
                        info: None,
                    });
                } else {
                    items.push(self.expression(0, error_helper)?);
                }
                if self.list_end(")")? {
                    break;
                }
            }
        }
        Ok(items)
    }
    pub(super) fn expr(&mut self, min: u8) -> Result<Expr> {
        self.expression(min, false)
    }
    fn expression(&mut self, min: u8, error_helper: bool) -> Result<Expr> {
        let at = self.at();
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err((at, "expression too deeply nested".into()));
        }
        let mut lhs =
            if self.testing && self.token() == "try" && self.tokens[self.pos + 1].0 != "call" {
                self.pos += 1;
                let method = self.ident()?;
                let mut args = vec![Expr::node(at, format!("'{method}'"), vec![])];
                args.extend(self.args()?);
                Expr::node(at, "@env::try_call", args)
            } else if matches!(self.token(), "call" | "try") {
                let prefix = if self.eat("try") { "try:" } else { "call:" };
                self.need("call")?;
                let interface = self.ident()?;
                self.need("(")?;
                let mut args = vec![self.expr(0)?];
                self.need(")")?;
                self.need(".")?;
                let method = self.ident()?;
                args.extend(self.args()?);
                Expr {
                    op: format!("{prefix}{interface}.{method}"),
                    args,
                    at,
                    annotation: None,
                    info: None,
                }
            } else if self.eat("fail") {
                Expr {
                    op: format!("fail:{}", self.failure_target()?),
                    args: vec![],
                    at,
                    annotation: None,
                    info: None,
                }
            } else if matches!(self.token(), "env" | "host" | "interop")
                && self.tokens[self.pos + 1].0 == ":"
                && self.tokens[self.pos + 2].0 == ":"
            {
                let ns = self.ident()?;
                self.need(":")?;
                self.need(":")?;
                let name = self.ident()?;
                if ns == "env" && super::test_helpers::test_helper(&name).is_none() {
                    return Err((at, format!("unknown test helper `env::{name}`")));
                }
                if ns == "host" && name != "deploy" {
                    return Err((
                        at,
                        "expected `host::deploy`; use `upgrade hash` for upgrades".into(),
                    ));
                }
                Expr {
                    op: format!("@{ns}::{name}"),
                    args: self.call_args(ns == "env" && name == "error")?,
                    at,
                    annotation: None,
                    info: None,
                }
            } else if self.storage_verb() {
                let verb = self.token();
                self.pos += 1;
                let pos = self.at();
                let mut name = self.ident()?;
                let indices = self.indices()?;
                if !indices.is_empty() {
                    name.insert(0, '#');
                }
                let location = Expr::node(pos, name, indices);
                // An adjacent else belongs to the nearest read. Parentheses
                // close an optional read before an enclosing check's else.
                let op = if verb == "read" && self.eat("else") {
                    format!("require:{}", self.failure_target()?)
                } else {
                    format!("{verb}:")
                };
                Expr::node(at, op, vec![location])
            } else if self.eat("require") {
                let target = self.expr(7)?;
                self.need("else")?;
                Expr::node(
                    at,
                    format!("demand:{}", self.failure_target()?),
                    vec![target],
                )
            } else if self.eat("if") {
                self.if_expr(at)?
            } else if self.eat("match") {
                let mut args = vec![self.expr(0)?];
                self.need("{")?;
                loop {
                    let at = self.at();
                    let op = self.ident()?;
                    let mut bindings = vec![];
                    if self.eat("(") {
                        if self.eat(".") {
                            self.need(".")?;
                            self.need(")")?;
                            bindings.push(Expr {
                                op: "..".into(),
                                at,
                                args: vec![],
                                annotation: None,
                                info: None,
                            });
                        } else {
                            loop {
                                bindings.push(Expr {
                                    at: self.at(),
                                    op: self.ident()?,
                                    args: vec![],
                                    annotation: None,
                                    info: None,
                                });
                                if self.list_end(")")? {
                                    break;
                                }
                            }
                        }
                    }
                    self.need("=>")?;
                    bindings.insert(0, self.expr(0)?);
                    args.push(Expr {
                        op,
                        args: bindings,
                        at,
                        annotation: None,
                        info: None,
                    });
                    if self.list_end("}")? {
                        break;
                    }
                }
                Expr {
                    op: "match:".into(),
                    args,
                    at,
                    annotation: None,
                    info: None,
                }
            } else if self.eat("-") {
                let mut arg = self.expr(7)?;
                if arg.op.as_bytes()[0].is_ascii_digit() && negate_signed(&mut arg.op) {
                    arg
                } else {
                    Expr {
                        op: "neg:".into(),
                        at,
                        args: vec![arg],
                        annotation: None,
                        info: None,
                    }
                }
            } else if self.eat("!") {
                Expr {
                    op: "!".into(),
                    args: vec![self.expr(7)?],
                    at,
                    annotation: None,
                    info: None,
                }
            } else if self.eat("[") {
                self.collection(at)?
            } else if self.eat("(") {
                let mut bindings = vec![];
                while !self.testing && self.eat("let") {
                    if bindings.len() >= MAX_DEPTH {
                        return Err((at, "too many expression bindings".into()));
                    }
                    let pos = self.at();
                    let name = self.ident()?;
                    self.need("=")?;
                    let value = self.expr(0)?;
                    self.need(";")?;
                    bindings.push((pos, name, value));
                }
                let e = self.expr(0)?;
                let mut result = if self.eat(",") {
                    let mut items = vec![e];
                    while !self.eat(")") {
                        items.push(self.expr(0)?);
                        if self.list_end(")")? {
                            break;
                        }
                    }
                    Expr::node(at, "tuple:", items)
                } else {
                    self.need(")")?;
                    e
                };
                for (pos, name, value) in bindings.into_iter().rev() {
                    result = Expr::node(pos, format!("bind:{name}"), vec![value, result]);
                }
                result
            } else {
                let token = self.token();
                let mut args = vec![];
                let mut op;
                if token.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '"') {
                    op = literal(token, at)?;
                    self.pos += 1;
                } else {
                    // Constructors and variant qualifiers can name a UDT. The
                    // declaration still determines whether this is a valid call.
                    op = if !error_helper
                        && self
                            .tokens
                            .get(self.pos + 1)
                            .is_some_and(|t| matches!(t.0, "(" | "."))
                    {
                        self.udt_name()?
                    } else {
                        self.argument_name(error_helper)?
                    };
                    if self.token() == "(" && !self.newline() {
                        args = self.call_args(self.testing && op == "error")?;
                        op.insert(0, '@');
                    } else if self.token() == "[" && !self.newline() {
                        op.insert(0, '#');
                        args = self.indices()?
                    }
                }
                Expr {
                    op,
                    args,
                    at,
                    annotation: None,
                    info: None,
                }
            };
        let mut chain = 0;
        let mut compared = false;
        loop {
            if self.token() == "[" && !self.newline() {
                let mut args = vec![lhs];
                args.extend(self.indices()?);
                if args.len() != 2 {
                    return Err((at, "expected one index".into()));
                }
                lhs = Expr::node(at, if self.testing { "@env::get" } else { "@get" }, args);
                chain += 1;
                if chain > MAX_DEPTH {
                    return Err((at, "expression too long".into()));
                }
                continue;
            }
            if self.eat(".") {
                if (lhs.op.starts_with("require:") || lhs.op.starts_with("demand:"))
                    && self.tokens[self.pos - 2].0 != ")"
                {
                    return Err((at, "parenthesize the expression before field access".into()));
                }
                if chain >= MAX_DEPTH {
                    return Err((at, "too many fields".into()));
                }
                chain += 1;
                let field =
                    self.argument_name(error_helper && chain == 1 && lhs.args.is_empty())?;
                // Preserve parentheses until we can distinguish module calls
                // from union constructors using the complete set of aliases.
                let mut args = vec![lhs];
                let call = self.token() == "(" && !self.newline();
                if call {
                    args.extend(self.args()?);
                }
                lhs = Expr {
                    op: if call {
                        format!(".{field}()")
                    } else {
                        format!(".{field}")
                    },
                    args,
                    at,
                    annotation: None,
                    info: None,
                };
                continue;
            }
            let op = self.token();
            let prec = match op {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" | ">" | "<" | ">=" | "<=" | "in" => 3,
                "authorizes" if self.testing => 4,
                "??" => 4,
                "+" | "-" | "++" => 5,
                "*" | "/" | "%" => 6,
                "as" => 7,
                _ => break,
            };
            if prec < min {
                break;
            }
            if prec == 3 {
                if compared {
                    return Err((self.at(), "parenthesize chained comparisons".into()));
                }
                compared = true;
            }
            chain += 1;
            if chain > MAX_DEPTH {
                return Err((at, "expression too long".into()));
            }
            let at = self.at();
            self.pos += 1;
            if op == "as" {
                let ty = self.type_name()?;
                lhs = Expr::node(at, "cast:", vec![lhs]);
                lhs.annotation = Some(Box::new(ty));
                continue;
            }
            let rhs = self.expr(prec + 1)?;
            lhs = match op {
                "authorizes" => self.authorization(at, lhs, rhs)?,
                "in" if self.testing => Expr::node(at, "in:", vec![lhs, rhs]),
                "in" => Expr::node(at, "@contains", vec![rhs, lhs]),
                "++" if self.testing => Expr::node(at, "++", vec![lhs, rhs]),
                "++" => Expr::node(at, "@concat", vec![lhs, rhs]),
                "??" if lhs.op == "read:" => {
                    Expr::node(at, "read-default:", vec![lhs.args.remove(0), rhs])
                }
                "??" => Expr::node(at, "default:", vec![lhs, rhs]),
                _ => Expr::node(at, op, vec![lhs, rhs]),
            };
        }
        self.depth -= 1;
        if chain != 0 || self.depth == 0 {
            check_depth(&lhs, MAX_DEPTH)?;
        }
        Ok(lhs)
    }

    // Only the final identifier in env::error(Case) or env::error(Group.Case)
    // is a case. Nested calls and the group still use ordinary name limits.
    fn argument_name(&mut self, error_helper: bool) -> Result<String> {
        if error_helper
            && self
                .tokens
                .get(self.pos + 1)
                .is_some_and(|t| matches!(t.0, ")" | ","))
        {
            self.error_case()
        } else {
            self.ident()
        }
    }

    // Contextual verbs leave names like `exists` available for callbacks,
    // locals and contract methods, including across statement boundaries.
    fn storage_verb(&self) -> bool {
        if self.testing || !matches!(self.token(), "read" | "exists") {
            return false;
        }
        let (next, pos) = self.tokens[self.pos + 1];
        next.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && !matches!(next, "else" | "as" | "in")
            && !self.src[self.offset() + self.token().len()..pos].contains('\n')
    }

    fn if_expr(&mut self, at: usize) -> Result<Expr> {
        let cond = self.expr(0)?;
        self.need("{")?;
        let yes = self.expr(0)?;
        self.need("}")?;
        self.need("else")?;
        let no = if self.eat("if") {
            let nested = self.at();
            self.depth += 1;
            let value = self.if_expr(nested)?;
            self.depth -= 1;
            value
        } else {
            self.need("{")?;
            let value = self.expr(0)?;
            self.need("}")?;
            value
        };
        Ok(Expr {
            op: "if:".into(),
            args: vec![cond, yes, no],
            at,
            annotation: None,
            info: None,
        })
    }
}

pub(super) fn negate_signed(value: &mut String) -> bool {
    if ["i32", "i64", "i128", "i256"]
        .iter()
        .any(|t| value.ends_with(t))
    {
        value.insert(0, '-');
        true
    } else {
        false
    }
}

// Normalize once for the compiler and the host test evaluator.
pub(super) fn literal(token: &str, at: usize) -> Result<String> {
    if token.starts_with('"') {
        let mut chars = token.chars();
        let mut result = String::new();
        while let Some(c) = chars.next() {
            result.push(if c == '\\' {
                match chars.next() {
                    Some('n') => '\n',
                    Some('r') => '\r',
                    Some('t') => '\t',
                    Some(c) => c,
                    None => return Err((at, "invalid escape".into())),
                }
            } else {
                c
            });
        }
        return Ok(result);
    }
    if token.starts_with('\'') {
        let sym = &token[1..token.len() - 1];
        if !valid_symbol(sym) {
            return Err((at, "invalid symbol".into()));
        }
        return Ok(token.into());
    }
    let suffix = ["u32", "i32", "u64", "i64", "i128", "u128", "u256", "i256"]
        .into_iter()
        .find(|t| token.ends_with(t))
        .unwrap_or("");
    let raw_digits = &token[..token.len() - suffix.len()];
    let (raw_digits, radix) = raw_digits
        .strip_prefix("0x")
        .map_or((raw_digits, 10), |s| (s, 16));
    let digits = raw_digits.replace('_', "");
    if matches!(suffix, "u256" | "i256") {
        // Parse the unsigned magnitude first so -2^255 survives unary minus.
        let n = soroban_env_common::U256::from_str_radix(&digits, radix)
            .map_err(|_| (at, "invalid 256-bit literal".into()))?;
        return Ok(format!("{n}{suffix}"));
    }
    let value =
        u128::from_str_radix(&digits, radix).map_err(|_| (at, "invalid integer literal".into()))?;
    if suffix == "u32" && value > u128::from(u32::MAX) {
        return Err((at, "invalid u32 literal".into()));
    }
    Ok(format!("{value}{suffix}"))
}
