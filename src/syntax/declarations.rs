use super::*;
impl Parser<'_> {
    fn import_path(&mut self) -> Result<String> {
        let mut path = self.ident()?;
        while self.eat("/") {
            path.push('/');
            path.push_str(&self.ident()?);
        }
        Ok(path)
    }

    fn event(&mut self, c: &mut Contract, at: usize) -> Result<()> {
        let name = self.ident()?;
        self.document(c, at, format!("event {name}"))?;
        self.need("(")?;
        let mut prefix = vec![];
        if !self.eat(")") {
            loop {
                let Some(symbol) = self
                    .token()
                    .strip_prefix('\'')
                    .and_then(|s| s.strip_suffix('\''))
                else {
                    return Err((self.at(), "expected event prefix symbol".into()));
                };
                if prefix.len() == 2
                    || symbol.len() > 32
                    || !symbol
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err((
                        self.at(),
                        "expected at most two valid event prefix symbols".into(),
                    ));
                }
                prefix.push(symbol.to_owned());
                self.pos += 1;
                if self.eat(")") {
                    break;
                }
                self.need(",")?;
            }
        }
        let format = if self.eat("single") {
            EventFormat::Single
        } else if self.eat("vec") {
            EventFormat::Vec
        } else {
            EventFormat::Map
        };
        self.need("{")?;
        let mut fields = vec![];
        let mut topics = 0;
        while !self.eat("}") {
            let pos = self.at();
            if self.eat("topic") {
                if topics != fields.len() {
                    return Err((pos, "event topics must precede data fields".into()));
                }
                topics += 1;
            }
            let field = self.ident()?;
            if field.len() > 30 || fields.iter().any(|(n, _)| n == &field) {
                return Err((pos, "invalid or duplicate event field".into()));
            }
            self.document(c, pos, format!("event {name}.{field}"))?;
            self.need(":")?;
            fields.push((field, self.type_name()?));
            if !self.eat(",") {
                self.need("}")?;
                break;
            }
        }
        if format == EventFormat::Single && fields.len() > topics + 1 {
            return Err((at, "single event accepts at most one data field".into()));
        }
        if c.events
            .insert(
                name,
                Event {
                    at,
                    prefix,
                    fields,
                    topics,
                    format,
                },
            )
            .is_some()
        {
            return Err((at, "duplicate event".into()));
        }
        Ok(())
    }
    pub(super) fn contract(mut self) -> Result<Contract> {
        let mut c = Contract::default();
        self.need("contract")?;
        c.name = self.ident()?;
        self.need("{")?;
        let mut used = std::collections::BTreeSet::new();
        while !self.eat("}") {
            let at = self.at();
            if self.eat("use") {
                let path = self.import_path()?;
                let mut names = vec![];
                if self.eat("{") {
                    loop {
                        names.push(format!("{path}/{}", self.ident()?));
                        if !self.eat(",") {
                            self.need("}")?;
                            break;
                        }
                    }
                } else {
                    names.push(path);
                }
                // Extensions are bundled contract members. Parse them in the
                // caller's scope, including normal collision and policy checks.
                let mut imports = vec![];
                for name in names {
                    let member = crate::modules::member(&name, false)
                        .ok_or_else(|| (at, format!("unknown extension {name}")))?;
                    if !used.insert(member.path) {
                        return Err((at, format!("duplicate extension {name}")));
                    }
                    // Only the bundled SDK schema can stand in for raw host contexts.
                    c.has_auth_context |= member.path == "stellar/auth/AuthContext";
                    let mut tokens = lex(member.source).map_err(|(_, msg)| (at, msg))?;
                    tokens.pop();
                    imports.extend(tokens.into_iter().map(|(t, _)| (t, at)));
                }
                self.tokens.splice(self.pos..self.pos, imports);
                continue;
            }
            if self.eat("event") {
                self.event(&mut c, at)?;
                continue;
            }
            if self.eat("module") {
                let alias = self.ident()?;
                self.need("=")?;
                let lib = self.import_path()?;
                self.need("(")?;
                let existing = self.eat("existing");
                self.need(")")?;
                if c.modules.insert(alias, (lib, at, existing)).is_some() {
                    return Err((at, "duplicate module".into()));
                }
                continue;
            }
            if self.eat("export") {
                let mut items = vec![self.ident()?];
                while self.eat(",") {
                    items.push(self.ident()?);
                }
                self.need("from")?;
                let alias = self.ident()?;
                c.exports
                    .extend(items.into_iter().map(|item| (alias.clone(), item, at)));
                continue;
            }
            if self.eat("policy") {
                let module = self.ident()?;
                self.need("{")?;
                let mut rules = std::collections::BTreeMap::new();
                while !self.eat("}") {
                    let guard = if self.eat("always") {
                        None
                    } else {
                        self.need("when")?;
                        let condition = self.expr(0)?;
                        self.need("else")?;
                        Some(Stmt {
                            op: "check".into(),
                            name: self.ident()?,
                            args: vec![condition],
                            at,
                        })
                    };
                    self.need(":")?;
                    loop {
                        let method = self.ident()?;
                        if rules.insert(method, guard.clone()).is_some() {
                            return Err((at, "overlapping policy".into()));
                        }
                        if !self.eat(",") {
                            break;
                        }
                    }
                }
                if c.policies.insert(module, rules).is_some() {
                    return Err((at, "duplicate policy".into()));
                }
                continue;
            }
            if self.eat("interface") {
                let interface = self.ident()?;
                self.need("{")?;
                while !self.eat("}") {
                    self.need("fn")?;
                    let name = self.ident()?;
                    let params = self.params(&mut c, &format!("{interface}.{name}"))?;
                    let output = if self.eat("->") {
                        self.type_name()?
                    } else {
                        "void".into()
                    };
                    let method = format!("{interface}.{name}");
                    let f = Func {
                        name,
                        params,
                        output,
                        view: false,
                        public: false,
                        body: vec![],
                        at,
                    };
                    if c.interfaces.insert(method, f).is_some() {
                        return Err((at, "duplicate method".into()));
                    }
                    self.eat(";");
                }
                continue;
            }
            if self.eat("error") {
                let name = self.ident()?;
                self.document(&mut c, at, format!("error {name}"))?;
                self.need("=")?;
                let code = self
                    .token()
                    .parse::<u32>()
                    .map_err(|_| (self.at(), "expected error number".into()))?;
                self.pos += 1;
                if c.errors.values().any(|&v| v == code) || c.errors.insert(name, code).is_some() {
                    return Err((at, "duplicate error".into()));
                }
                self.eat(";");
                continue;
            }
            if matches!(self.token(), "struct" | "enum" | "union") {
                let record = self.eat("struct");
                let union = !record && self.eat("union");
                if !record && !union {
                    self.need("enum")?
                }
                let n = self.ident()?;
                self.document(&mut c, at, format!("type {n}"))?;
                if c.records.contains_key(&n)
                    || c.enums.contains_key(&n)
                    || c.schemas.contains_key(&n)
                    || crate::ir::byte_length(&n).is_some()
                    || matches!(
                        n.as_str(),
                        "bool"
                            | "i32"
                            | "i64"
                            | "u64"
                            | "u128"
                            | "i256"
                            | "u256"
                            | "Bytes"
                            | "Val"
                            | "Unit"
                            | "BoolMap"
                            | "Pair"
                            | "AddressAmount"
                            | "MuxedAddress"
                            | "OptionalId"
                            | "AmountMap"
                            | "IndexMap"
                            | "WeightMap"
                            | "AddressListMap"
                            | "StringMap"
                            | "Map"
                            | "Outcome"
                            | "u32"
                            | "i128"
                            | "Address"
                            | "Symbol"
                            | "String"
                            | "Error"
                            | "void"
                    )
                {
                    return Err((at, "duplicate or reserved type".into()));
                }
                if record && self.token() == "(" {
                    let types = self.payload(&mut c, Some(&n))?;
                    c.schemas.insert(n, Schema::Tuple(types));
                    continue;
                }
                if union || (!record && self.eat(":")) {
                    if !union {
                        self.need("u32")?;
                    }
                    self.need("{")?;
                    let mut cases = vec![];
                    let mut numbers = vec![];
                    let mut seen = std::collections::BTreeSet::new();
                    loop {
                        let pos = self.at();
                        let tag = self.ident()?;
                        self.document(&mut c, pos, format!("type {n}.{tag}"))?;
                        if !seen.insert(tag.clone()) {
                            return Err((at, "duplicate variant".into()));
                        }
                        if union {
                            let fields = if self.token() == "(" {
                                self.payload(&mut c, None)?
                            } else {
                                vec![]
                            };
                            cases.push((tag, fields));
                        } else {
                            self.need("=")?;
                            let value = self
                                .token()
                                .parse::<u32>()
                                .map_err(|_| (at, "expected u32 discriminant".to_string()))?;
                            self.pos += 1;
                            if numbers.iter().any(|(_, v)| *v == value) {
                                return Err((at, "duplicate discriminant".into()));
                            }
                            numbers.push((tag, value));
                        }
                        if self.eat("}") {
                            break;
                        }
                        self.need(",")?;
                    }
                    c.schemas.insert(
                        n,
                        if union {
                            Schema::Union(cases)
                        } else {
                            Schema::Numeric(numbers)
                        },
                    );
                    continue;
                }
                self.need("{")?;
                let mut fields = vec![];
                loop {
                    let pos = self.at();
                    let field = self.ident()?;
                    self.document(&mut c, pos, format!("type {n}.{field}"))?;
                    if field.len() > 30 || fields.iter().any(|(f, _)| f == &field) {
                        return Err((at, "invalid or duplicate field".into()));
                    }
                    let t = if record {
                        self.need(":")?;
                        self.type_name()?
                    } else {
                        String::new()
                    };
                    fields.push((field, t));
                    if self.eat("}") {
                        break;
                    }
                    self.need(",")?;
                }
                if record {
                    c.records.insert(n, fields);
                } else {
                    c.enums
                        .insert(n, fields.into_iter().map(|(f, _)| f).collect());
                }
                continue;
            }
            if let Some(class) = ["temporary", "persistent", "instance"]
                .iter()
                .position(|&s| self.eat(s))
            {
                let name = self.ident()?;
                let mut indices = vec![];
                if self.eat("[") {
                    loop {
                        indices.push(self.ident()?);
                        if self.eat("]") {
                            break;
                        }
                        self.need(",")?;
                    }
                }
                self.need(":")?;
                let ty = self.type_name()?;
                let key = if self.eat("key") {
                    let tagged = self.eat("[");
                    let k = self.token();
                    if !k.starts_with('\'') {
                        return Err((self.at(), "expected symbol key".into()));
                    }
                    self.pos += 1;
                    let key = &k[1..k.len() - 1];
                    if tagged {
                        self.need("]")?;
                        if !indices.is_empty() {
                            return Err((at, "indexed keys already use vectors".into()));
                        }
                        format!("#{key}")
                    } else {
                        key.into()
                    }
                } else {
                    name.clone()
                };
                if c.storage.contains_key(&name)
                    || c.storage
                        .values()
                        .any(|v| v.key == key && v.class == class as i64)
                {
                    return Err((at, "duplicate storage name or key".into()));
                }
                c.storage.insert(
                    name,
                    Storage {
                        class: class as i64,
                        key,
                        indices,
                        ty,
                        at,
                    },
                );
                self.eat(";");
                continue;
            }
            let init = self.eat("init");
            let public = init || self.eat("pub");
            let view = self.eat("view");
            let name = if init {
                "__constructor".into()
            } else {
                self.need("fn")?;
                self.ident()?
            };
            if (!init && name.starts_with("__") && name != "__check_auth")
                || c.functions.iter().any(|f| f.name == name)
            {
                return Err((at, "duplicate or reserved function name".into()));
            }
            let generic = if self.eat("<") {
                if public {
                    return Err((at, "generic functions must be private".into()));
                }
                let t = self.ident()?;
                self.need(":")?;
                self.need("Ordered")?;
                self.need(">")?;
                Some(t)
            } else {
                None
            };
            self.document(&mut c, at, format!("fn {name}"))?;
            let params = self.params(&mut c, &name)?;
            let output = if self.eat("->") {
                if init {
                    return Err((at, "constructor must not return a value".into()));
                }
                self.type_name()?
            } else {
                "void".into()
            };
            self.need("{")?;
            let mut body = vec![];
            while !self.eat("}") {
                body.push(self.statement()?);
                self.eat(";");
            }
            let f = Func {
                name,
                public,
                view,
                params,
                output,
                body,
                at,
            };
            if let Some(param) = generic {
                for t in ["u32", "i128"] {
                    let mut specialized = f.clone();
                    specialized.name = format!("{}${t}", f.name);
                    for (_, ty) in &mut specialized.params {
                        if *ty == param {
                            *ty = t.into()
                        }
                    }
                    if specialized.output == param {
                        specialized.output = t.into()
                    }
                    if c.functions.iter().any(|old| old.name == specialized.name) {
                        return Err((at, "duplicate specialization".into()));
                    }
                    c.functions.push(specialized);
                }
            } else {
                c.functions.push(f)
            }
        }
        while self.eat("test") {
            let name = self.token();
            if !name.starts_with('"') {
                return Err((self.at(), "expected test title".into()));
            }
            self.pos += 1;
            self.need("{")?;
            let mut asserted = false;
            let checks = self.test_steps(&mut asserted, 0)?;
            if !asserted {
                return Err((self.at(), "test needs an assertion".into()));
            }
            c.tests.push((name.to_string(), checks));
        }
        if !self.token().is_empty() {
            return Err((self.at(), "unexpected tokens after contract".into()));
        }
        Ok(c)
    }
}
