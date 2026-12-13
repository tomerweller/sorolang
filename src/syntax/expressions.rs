use super::*;
impl Parser<'_> {
    pub(super) fn indices(&mut self) -> Result<Vec<Expr>> {
        let mut args = vec![];
        if self.eat("[") {
            loop {
                args.push(self.expr(0)?);
                if self.eat("]") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(args)
    }
    pub(super) fn args(&mut self) -> Result<Vec<Expr>> {
        let mut items = vec![];
        self.need("(")?;
        if !self.eat(")") {
            loop {
                items.push(self.expr(0)?);
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        Ok(items)
    }
    pub(super) fn expr(&mut self, min: u8) -> Result<Expr> {
        let at = self.at();
        self.depth += 1;
        if self.depth > 64 {
            return Err((at, "expression too deeply nested".into()));
        }
        let mut lhs = if matches!(self.token(), "call" | "try") {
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
                info: None,
            }
        } else if self.eat("require") {
            let target = self.expr(7)?;
            self.need("else")?;
            Expr {
                op: format!("require:{}", self.ident()?),
                args: vec![target],
                at,
                info: None,
            }
        } else if self.eat("if") {
            let cond = self.expr(0)?;
            self.need("{")?;
            let yes = self.expr(0)?;
            self.need("}")?;
            self.need("else")?;
            self.need("{")?;
            let no = self.expr(0)?;
            self.need("}")?;
            Expr {
                op: "if:".into(),
                args: vec![cond, yes, no],
                at,
                info: None,
            }
        } else if self.eat("match") {
            let mut args = vec![self.expr(0)?];
            self.need("{")?;
            loop {
                let at = self.at();
                let op = self.ident()?;
                let mut bindings = vec![];
                if self.eat("(") {
                    loop {
                        bindings.push(Expr {
                            at: self.at(),
                            op: self.ident()?,
                            args: vec![],
                            info: None,
                        });
                        if self.eat(")") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.need("=>")?;
                bindings.insert(0, self.expr(0)?);
                args.push(Expr {
                    op,
                    args: bindings,
                    at,
                    info: None,
                });
                if self.eat("}") {
                    break;
                }
                self.need(",")?;
            }
            Expr {
                op: "match:".into(),
                args,
                at,
                info: None,
            }
        } else if self.eat("!") {
            Expr {
                op: "!".into(),
                args: vec![self.expr(7)?],
                at,
                info: None,
            }
        } else if self.eat("(") {
            let e = self.expr(0)?;
            self.need(")")?;
            e
        } else {
            let token = self.token();
            let mut args = vec![];
            let mut op;
            if token.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '"') {
                op = token.into();
                self.pos += 1;
            } else {
                op = self.ident()?;
                if self.eat(":") {
                    self.need(":")?;
                    self.need("<")?;
                    if op == "empty_map" {
                        let key = self.ident()?;
                        self.need(",")?;
                        let value = if self.token() == "Vec" {
                            self.type_name()?
                        } else {
                            self.ident()?
                        };
                        op = format!("empty_map$Map<{key},{value}>");
                    } else if op == "none" && self.token() == "Vec" {
                        op = format!("none${}", self.type_name()?);
                    } else {
                        op = format!("{}${}", op, self.ident()?);
                    }
                    self.need(">")?;
                }
                if self.token() == "(" {
                    op.insert(0, '@');
                    args = self.args()?
                } else if self.token() == "[" {
                    op.insert(0, '#');
                    args = self.indices()?
                }
            }
            Expr {
                op,
                args,
                at,
                info: None,
            }
        };
        let mut chain = 0;
        loop {
            if self.eat(".") {
                if chain >= 64 {
                    return Err((at, "too many fields".into()));
                }
                chain += 1;
                let field = self.ident()?;
                let mut args = vec![lhs];
                if self.token() == "(" {
                    args.extend(self.args()?);
                    if args.len() == 1 {
                        return Err((at, "omit parentheses for a fieldless variant".into()));
                    }
                }
                lhs = Expr {
                    op: format!(".{field}"),
                    args,
                    at,
                    info: None,
                };
                continue;
            }
            let op = self.token();
            let prec = match op {
                "||" => 1,
                "&&" => 2,
                "==" | "!=" | ">" | "<" | ">=" | "<=" => 3,
                "??" => 4,
                "+" | "-" => 5,
                "*" | "/" => 6,
                _ => break,
            };
            if prec < min {
                break;
            }
            chain += 1;
            if chain > 64 {
                return Err((at, "expression too long".into()));
            }
            let at = self.at();
            self.pos += 1;
            lhs = Expr {
                info: None,
                op: op.into(),
                args: vec![lhs, self.expr(prec + 1)?],
                at,
            };
        }
        self.depth -= 1;
        Ok(lhs)
    }
}
