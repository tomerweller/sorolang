use super::*;

const MAX_DEPTH: usize = 64;

// A chain of binary operators or projections grows the tree without
// recursing in the parser. Check the composed tree before handing it to
// recursive consumers (including Clone and Drop).
fn check_depth(e: &Expr, remaining: usize) -> Result<()> {
    e.try_visit_children(&mut |child| {
        if remaining == 0 {
            return Err((e.at, "expression too deeply nested".into()));
        }
        check_depth(child, remaining - 1)
    })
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
                    items.push(Expr::new(at, ExprKind::Spread(self.ident()?)));
                } else if self
                    .token()
                    .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                    && self.tokens.get(self.pos + 1).is_some_and(|t| t.0 == ":")
                    && self.tokens.get(self.pos + 2).is_some_and(|t| t.0 != ":")
                {
                    let at = self.at();
                    let name = self.ident()?;
                    self.need(":")?;
                    items.push(Expr::new(
                        at,
                        ExprKind::FieldArg {
                            name,
                            value: Box::new(self.expr(0)?),
                        },
                    ));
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
                let mut args = vec![Expr::new(at, ExprKind::Symbol(method))];
                args.extend(self.args()?);
                Expr::new(
                    at,
                    ExprKind::NamespacedCall {
                        ns: Namespace::Env,
                        name: test_helpers::helper::try_call.into(),
                        args,
                    },
                )
            } else if matches!(self.token(), "call" | "try") {
                let try_call = self.eat("try");
                self.need("call")?;
                let interface = self.ident()?;
                self.need("(")?;
                let target = Box::new(self.expr(0)?);
                self.need(")")?;
                self.need(".")?;
                let method = self.ident()?;
                let args = self.args()?;
                Expr::new(
                    at,
                    ExprKind::InterfaceCall {
                        try_call,
                        method: format!("{interface}.{method}"),
                        target,
                        args,
                    },
                )
            } else if self.eat("fail") {
                Expr::new(at, ExprKind::Fail(self.failure_target()?))
            } else if matches!(self.token(), "env" | "host" | "interop")
                && self.tokens[self.pos + 1].0 == ":"
                && self.tokens[self.pos + 2].0 == ":"
            {
                let ns = match self.ident()?.as_str() {
                    "env" => Namespace::Env,
                    "host" => Namespace::Host,
                    "interop" => Namespace::Interop,
                    _ => unreachable!(),
                };
                self.need(":")?;
                self.need(":")?;
                let name = self.ident()?;
                if ns == Namespace::Env && !test_helpers::is_test_helper(&name) {
                    return Err((at, format!("unknown test helper `env::{name}`")));
                }
                if ns == Namespace::Host && name != "deploy" {
                    return Err((
                        at,
                        "expected `host::deploy`; use `upgrade hash` for upgrades".into(),
                    ));
                }
                let args = self.call_args(ns == Namespace::Env && name == "error")?;
                Expr::new(at, ExprKind::NamespacedCall { ns, name, args })
            } else if self.storage_verb() {
                let verb = self.token();
                self.pos += 1;
                let pos = self.at();
                let name = self.ident()?;
                let keys = self.indices()?;
                let target = StorageTarget {
                    at: pos,
                    name,
                    keys,
                };
                // An adjacent else belongs to the nearest read. Parentheses
                // close an optional read before an enclosing check's else.
                let kind = if verb == "exists" {
                    ExprKind::StorageExists(target)
                } else if self.eat("else") {
                    ExprKind::StorageRead {
                        target,
                        mode: ReadMode::Require(self.failure_target()?),
                    }
                } else {
                    ExprKind::StorageRead {
                        target,
                        mode: ReadMode::Optional,
                    }
                };
                Expr::new(at, kind)
            } else if self.eat("require") {
                let value = Box::new(self.expr(7)?);
                self.need("else")?;
                Expr::new(
                    at,
                    ExprKind::Demand {
                        value,
                        error: self.failure_target()?,
                    },
                )
            } else if self.eat("if") {
                self.if_expr(at)?
            } else if self.eat("match") {
                let scrutinee = Box::new(self.expr(0)?);
                self.need("{")?;
                let mut arms = vec![];
                loop {
                    let arm_at = self.at();
                    let variant = self.ident()?;
                    let bindings = if self.eat("(") {
                        if self.eat(".") {
                            self.need(".")?;
                            self.need(")")?;
                            MatchBindings::Discard
                        } else {
                            let mut fields = vec![];
                            loop {
                                let pos = self.at();
                                fields.push((self.ident()?, pos));
                                if self.list_end(")")? {
                                    break;
                                }
                            }
                            MatchBindings::Fields(fields)
                        }
                    } else {
                        MatchBindings::Fields(vec![])
                    };
                    self.need("=>")?;
                    let body = self.expr(0)?;
                    arms.push(MatchArm {
                        at: arm_at,
                        variant,
                        bindings,
                        body,
                    });
                    if self.list_end("}")? {
                        break;
                    }
                }
                Expr::new(at, ExprKind::Match { scrutinee, arms })
            } else if self.eat("-") {
                let mut arg = self.expr(7)?;
                if let ExprKind::Int(lit) = &mut arg.kind
                    && negate_signed(lit)
                {
                    arg
                } else {
                    Expr::new(
                        at,
                        ExprKind::Unary {
                            op: UnaryOp::Neg,
                            operand: Box::new(arg),
                        },
                    )
                }
            } else if self.eat("!") {
                Expr::new(
                    at,
                    ExprKind::Unary {
                        op: UnaryOp::Not,
                        operand: Box::new(self.expr(7)?),
                    },
                )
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
                    Expr::new(at, ExprKind::Tuple(items))
                } else {
                    self.need(")")?;
                    e
                };
                for (pos, name, value) in bindings.into_iter().rev() {
                    result = Expr::new(
                        pos,
                        ExprKind::Bind {
                            name,
                            value: Box::new(value),
                            body: Box::new(result),
                        },
                    );
                }
                result
            } else {
                let token = self.token();
                if token.starts_with('"') {
                    let text = string_literal(token, at)?;
                    self.pos += 1;
                    Expr::new(at, ExprKind::Str(text))
                } else if token.starts_with('\'') {
                    let sym = symbol_literal(token, at)?;
                    self.pos += 1;
                    Expr::new(at, ExprKind::Symbol(sym))
                } else if token.starts_with(|c: char| c.is_ascii_digit()) {
                    let lit = int_literal(token, at)?;
                    self.pos += 1;
                    Expr::new(at, ExprKind::Int(lit))
                } else {
                    // Constructors and variant qualifiers can name a UDT. The
                    // declaration still determines whether this is a valid call.
                    let name = if !error_helper
                        && self
                            .tokens
                            .get(self.pos + 1)
                            .is_some_and(|t| matches!(t.0, "(" | "."))
                    {
                        self.udt_name()?
                    } else {
                        self.argument_name(error_helper)?
                    };
                    let kind = if self.token() == "(" && !self.newline() {
                        let args = self.call_args(self.testing && name == "error")?;
                        ExprKind::Call {
                            name,
                            scope: CallScope::Local,
                            args,
                        }
                    } else if self.token() == "[" && !self.newline() {
                        let indices = self.indices()?;
                        ExprKind::Index {
                            base: Box::new(Expr::new(at, ExprKind::Ident(name))),
                            indices,
                        }
                    } else {
                        match name.as_str() {
                            "true" => ExprKind::Bool(true),
                            "false" => ExprKind::Bool(false),
                            "none" => ExprKind::None(None),
                            _ => ExprKind::Ident(name),
                        }
                    };
                    Expr::new(at, kind)
                }
            };
        let mut chain = 0;
        let mut compared = false;
        loop {
            if self.token() == "[" && !self.newline() {
                let mut indices = self.indices()?;
                if indices.len() != 1 {
                    return Err((at, "expected one index".into()));
                }
                lhs = if self.testing {
                    Expr::new(
                        at,
                        ExprKind::NamespacedCall {
                            ns: Namespace::Env,
                            name: test_helpers::helper::get.into(),
                            args: vec![lhs, indices.remove(0)],
                        },
                    )
                } else {
                    Expr::new(
                        at,
                        ExprKind::Index {
                            base: Box::new(lhs),
                            indices,
                        },
                    )
                };
                chain += 1;
                if chain > MAX_DEPTH {
                    return Err((at, "expression too long".into()));
                }
                continue;
            }
            if self.eat(".") {
                if matches!(
                    lhs.kind,
                    ExprKind::Demand { .. }
                        | ExprKind::StorageRead {
                            mode: ReadMode::Require(_),
                            ..
                        }
                ) && self.tokens[self.pos - 2].0 != ")"
                {
                    return Err((at, "parenthesize the expression before field access".into()));
                }
                if chain >= MAX_DEPTH {
                    return Err((at, "too many fields".into()));
                }
                chain += 1;
                let field = self.argument_name(
                    error_helper && chain == 1 && matches!(lhs.kind, ExprKind::Ident(_)),
                )?;
                let args = (self.token() == "(" && !self.newline())
                    .then(|| self.args())
                    .transpose()?;
                lhs = Expr::new(
                    at,
                    ExprKind::Member {
                        base: Box::new(lhs),
                        name: field,
                        args,
                    },
                );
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
                lhs = Expr::new(
                    at,
                    ExprKind::Cast {
                        expr: Box::new(lhs),
                        ty: Box::new(ty),
                    },
                );
                continue;
            }
            let rhs = self.expr(prec + 1)?;
            lhs = match op {
                "authorizes" => self.authorization(at, lhs, rhs)?,
                "??" => match lhs.kind {
                    ExprKind::StorageRead {
                        target,
                        mode: ReadMode::Optional,
                    } => Expr::new(
                        at,
                        ExprKind::StorageRead {
                            target,
                            mode: ReadMode::Default(Box::new(rhs)),
                        },
                    ),
                    _ => Expr::new(
                        at,
                        ExprKind::Default {
                            value: Box::new(lhs),
                            fallback: Box::new(rhs),
                        },
                    ),
                },
                _ => {
                    let op = match op {
                        "+" => BinaryOp::Add,
                        "-" => BinaryOp::Sub,
                        "*" => BinaryOp::Mul,
                        "/" => BinaryOp::Div,
                        "%" => BinaryOp::Rem,
                        "==" => BinaryOp::Eq,
                        "!=" => BinaryOp::Ne,
                        "<" => BinaryOp::Lt,
                        "<=" => BinaryOp::Le,
                        ">" => BinaryOp::Gt,
                        ">=" => BinaryOp::Ge,
                        "&&" => BinaryOp::And,
                        "||" => BinaryOp::Or,
                        "in" => BinaryOp::In,
                        "++" => BinaryOp::Concat,
                        _ => unreachable!(),
                    };
                    Expr::new(
                        at,
                        ExprKind::Binary {
                            op,
                            left: Box::new(lhs),
                            right: Box::new(rhs),
                        },
                    )
                }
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
            && !self
                .between(self.at() + self.token().len(), pos)
                .contains('\n')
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
        Ok(Expr::new(
            at,
            ExprKind::If {
                cond: Box::new(cond),
                then_expr: Box::new(yes),
                else_expr: Box::new(no),
            },
        ))
    }
}

pub(super) fn negate_signed(lit: &mut IntLit) -> bool {
    if lit.suffix.as_ref().is_some_and(Type::is_signed) {
        lit.digits.insert(0, '-');
        true
    } else {
        false
    }
}

pub(super) fn string_literal(token: &str, at: usize) -> Result<String> {
    let mut chars = token[1..token.len() - 1].chars();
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
    Ok(result)
}

pub(super) fn symbol_literal(token: &str, at: usize) -> Result<String> {
    let sym = &token[1..token.len() - 1];
    if !valid_symbol(sym) {
        return Err((at, "invalid symbol".into()));
    }
    Ok(sym.into())
}

// Normalize once for the compiler and the host test evaluator.
pub(super) fn int_literal(token: &str, at: usize) -> Result<IntLit> {
    let suffix_str = ["u32", "i32", "u64", "i64", "i128", "u128", "u256", "i256"]
        .into_iter()
        .find(|t| token.ends_with(t))
        .unwrap_or("");
    let raw_digits = &token[..token.len() - suffix_str.len()];
    let (raw_digits, radix) = raw_digits
        .strip_prefix("0x")
        .map_or((raw_digits, 10), |s| (s, 16));
    let digits = raw_digits.replace('_', "");
    let suffix = (!suffix_str.is_empty()).then(|| Type::builtin(suffix_str).unwrap());
    let normalized = if matches!(suffix, Some(Type::U256 | Type::I256)) {
        // Parse the unsigned magnitude first so -2^255 survives unary minus.
        soroban_env_common::U256::from_str_radix(&digits, radix)
            .map_err(|_| (at, "invalid 256-bit literal".into()))?
            .to_string()
    } else {
        let value = u128::from_str_radix(&digits, radix)
            .map_err(|_| (at, "invalid integer literal".into()))?;
        if suffix == Some(Type::U32) && value > u128::from(u32::MAX) {
            return Err((at, "invalid u32 literal".into()));
        }
        value.to_string()
    };
    Ok(IntLit {
        digits: normalized,
        suffix,
    })
}
