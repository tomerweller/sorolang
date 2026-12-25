use super::*;
impl Parser<'_> {
    // Only export overrides interpret escapes. Decode once, before applying
    // the XDR byte limit, so `\\x20` can still spell a literal `\x20`.
    fn export_doc(&mut self, offset: usize) -> Result<Option<Doc>> {
        let Some(text) = self.docs.remove(&offset) else {
            return Ok(None);
        };
        let mut decoded = String::new();
        let mut chars = text.chars();
        while let Some(ch) = chars.next() {
            if ch == '\\' && chars.as_str().starts_with("x20") {
                chars.nth(2);
                decoded.push(' ');
            } else {
                if ch == '\\' && chars.as_str().starts_with('\\') {
                    chars.next();
                }
                decoded.push(ch);
            }
        }
        Self::checked_doc(&decoded, offset).map(Some)
    }
    fn event(&mut self, c: &mut Contract, at: usize, doc: usize) -> Result<()> {
        let name = self.ident()?;
        self.document(c, doc, format!("event {name}"))?;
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
                if prefix.len() == 2 || !valid_symbol(symbol) {
                    return Err((
                        self.at(),
                        "expected at most two valid event prefix symbols".into(),
                    ));
                }
                prefix.push(symbol.to_owned());
                self.pos += 1;
                if self.list_end(")")? {
                    break;
                }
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
            let doc = self.offset();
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
            self.document(c, doc, format!("event {name}.{field}"))?;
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
    pub(super) fn contract(
        mut self,
        imports: &mut Imports,
        dir: &std::path::Path,
    ) -> Result<Contract> {
        let mut c = self.contract_body(imports, dir)?;
        while self.eat("test") {
            c.tests.push(self.test_case()?);
        }
        self.finish()?;
        Ok(c)
    }
    pub(super) fn contract_body(
        &mut self,
        imports: &mut Imports,
        dir: &std::path::Path,
    ) -> Result<Contract> {
        let mut c = Contract::default();
        self.need("contract")?;
        c.name = self.ident()?;
        if imports.is_root() {
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Build {
                linker_marker: Vec<String>,
            }
            match std::fs::read(dir.join("soro.build.json")) {
                Ok(data) => {
                    let config: Build = serde_json::from_slice(&data)
                        .map_err(|e| (self.at(), format!("soro.build.json: {e}")))?;
                    c.sdk_linker = config.linker_marker.contains(&c.name);
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err((self.at(), format!("soro.build.json: {e}"))),
            }
        }
        self.need("{")?;
        self.members(&mut c, imports, dir, None)?;
        self.need("}")?;
        Ok(c)
    }
    pub(super) fn test_case(&mut self) -> Result<TestCase> {
        let title_at = self.at();
        let name = self.token();
        if !name.starts_with('"') {
            return Err((title_at, "expected test title".into()));
        }
        self.pos += 1;
        let params = if self.token() == "(" {
            self.params(&mut Contract::default(), "test")?
        } else {
            vec![]
        };
        let fixture = if self.eat("with") {
            Some(self.ident()?)
        } else {
            None
        };
        self.need("{")?;
        let mut asserted = false;
        self.testing = true;
        let checks = self.test_steps(&mut asserted, 0, !params.is_empty())?;
        self.testing = false;
        if !asserted {
            return Err((title_at, "test needs an assertion".into()));
        }
        Ok(TestCase {
            name: name.to_string(),
            params,
            fixture,
            checks,
        })
    }

    pub(super) fn finish(&self) -> Result<()> {
        if !self.token().is_empty() {
            return Err((self.at(), "unexpected tokens after contract".into()));
        }
        Ok(())
    }

    fn proof_rule(&mut self, at: usize, id: String, spec: &mut Spec) -> Result<()> {
        let params = self.params(&mut Contract::default(), "rule")?;
        self.need("{")?;
        let mut assumptions = vec![];
        while self.eat("assume") {
            assumptions.push(self.expr(0)?);
            self.terminate()?;
        }
        self.proof_path(
            id,
            ProofRule {
                at,
                params,
                assumptions,
                steps: vec![],
                goal: RuleGoal::Reject,
            },
            spec,
            0,
        )
    }

    // Each terminal path is a separate safety rule and witness. Only the
    // common prefix is cloned; branch-local bindings cannot escape.
    fn proof_path(
        &mut self,
        id: String,
        mut rule: ProofRule<Expr>,
        spec: &mut Spec,
        depth: usize,
    ) -> Result<()> {
        let at = rule.at;
        let steps = &mut rule.steps;
        while matches!(self.token(), "let" | "call" | "assume") {
            if self.eat("assume") {
                steps.push(RuleStep::Assume(self.expr(0)?));
                self.terminate()?;
                continue;
            }
            let (binding, annotation) = if self.eat("let") {
                let name = self.ident()?;
                let ty = self.binding_type()?;
                self.need("=")?;
                if self.token() == "symbolic"
                    && self.tokens.get(self.pos + 1).is_some_and(|t| t.0 == "<")
                {
                    self.pos += 2;
                    let actual = self.type_name()?;
                    self.need(">")?;
                    self.need("(")?;
                    self.need(")")?;
                    if ty.is_some_and(|t| t != actual) {
                        return Err((at, "symbolic binding type mismatch".into()));
                    }
                    steps.push(RuleStep::Symbolic { name, ty: actual });
                    self.terminate()?;
                    continue;
                }
                if self.token() != "call" {
                    steps.push(RuleStep::Let {
                        name,
                        ty,
                        value: self.expr(0)?,
                    });
                    self.terminate()?;
                    continue;
                }
                (Some(name), ty)
            } else {
                (None, None)
            };
            self.need("call")?;
            let method = self.ident()?;
            let args = self.args()?;
            steps.push(RuleStep::Call {
                binding,
                annotation,
                method,
                args,
            });
            self.terminate()?;
        }
        if self.eat("if") {
            if depth >= 16 {
                return Err((at, "rule branches nested too deeply".into()));
            }
            let cond = self.expr(0)?;
            let mut yes = rule.clone();
            yes.steps.push(RuleStep::Assume(cond.clone()));
            rule.steps.push(RuleStep::Assume(Expr {
                at: cond.at,
                op: "!".into(),
                args: vec![cond],
                annotation: None,
                info: None,
            }));
            self.need("{")?;
            self.proof_path(format!("{id}__then"), yes, spec, depth + 1)?;
            self.need("else")?;
            self.need("{")?;
            self.proof_path(format!("{id}__else"), rule, spec, depth + 1)?;
            return self.need("}");
        }
        if !steps.iter().any(|s| matches!(s, RuleStep::Call { .. })) {
            return Err((at, "rule requires a public call".into()));
        }
        let goal = if self.eat("rejects") {
            if !matches!(steps.last(), Some(RuleStep::Call { .. })) {
                return Err((at, "rejects must immediately follow a call".into()));
            }
            RuleGoal::Reject
        } else if self.eat("satisfy") {
            RuleGoal::Satisfy(self.expr(0)?)
        } else {
            self.need("assert")?;
            RuleGoal::Assert(self.expr(0)?)
        };
        self.terminate()?;
        self.need("}")?;
        rule.goal = goal;
        if spec.rules.insert(id, rule).is_some() {
            return Err((at, "duplicate proof rule or branch name".into()));
        }
        Ok(())
    }

    fn specification(&mut self) -> Result<Spec> {
        self.need("{")?;
        let mut spec = Spec::default();
        let mut names = std::collections::BTreeSet::new();
        while !self.eat("}") {
            // An invariant expression can itself start with parentheses.
            let method = self.token() == "invariant"
                && self.tokens.get(self.pos + 1).is_some_and(|t| t.0 == "(")
                && self.tokens[self.pos + 2..]
                    .iter()
                    .skip_while(|t| {
                        t.0 == ","
                            || t.0
                                .starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
                    })
                    .take(2)
                    .map(|t| t.0)
                    .eq([")", "{"]);
            if !method && self.eat("invariant") {
                spec.invariants.push(self.expr(0)?);
                self.terminate()?;
                continue;
            }
            let at = self.at();
            let name = self.ident()?;
            if name == "rule" && self.token() != "(" {
                let id = self.ident()?;
                if !names.insert(id.clone()) {
                    return Err((at, "duplicate proof rule".into()));
                }
                self.proof_rule(at, id, &mut spec)?;
                continue;
            }
            self.need("(")?;
            let mut params = vec![];
            if !self.eat(")") {
                loop {
                    params.push(self.ident()?);
                    if self.list_end(")")? {
                        break;
                    }
                }
            }
            self.need("{")?;
            let mut clauses = vec![];
            while !self.eat("}") {
                self.need("ensures")?;
                clauses.push(self.expr(0)?);
                self.terminate()?;
            }
            if clauses.is_empty() {
                return Err((at, "expected at least one ensures clause".into()));
            }
            if spec.methods.insert(name, (at, params, clauses)).is_some() {
                return Err((at, "duplicate method specification".into()));
            }
        }
        if spec.methods.is_empty() && spec.invariants.is_empty() && spec.rules.is_empty() {
            return Err((self.at(), "empty spec block".into()));
        }
        Ok(spec)
    }

    fn check_type_name(c: &Contract, n: &str, at: usize) -> Result<()> {
        if c.has_type(n)
            || c.error_groups.contains_key(n)
            || crate::ir::builtin_type(n)
            || matches!(
                n,
                "Map"
                    | "Vec"
                    | "Option"
                    | "Tuple"
                    | "Outcome"
                    | "Error"
                    | "void"
                    | "Any"
                    | "HostError"
            )
        {
            return Err((at, "duplicate or reserved type".into()));
        }
        Ok(())
    }

    fn key_symbol(&mut self) -> Result<String> {
        let token = self.token();
        if !token.starts_with('\'') {
            return Err((self.at(), "expected storage key symbol".into()));
        }
        let symbol = &token[1..token.len() - 1];
        if !valid_symbol(symbol) {
            return Err((self.at(), "invalid storage key symbol".into()));
        }
        self.pos += 1;
        Ok(symbol.into())
    }

    // Index names are local to the declaration. Validate the exact wire
    // shape here; storage operations already supply the indices in order.
    fn indexed_key(&mut self, names: &[String], types: &[Type]) -> Result<StorageKey> {
        let at = self.at();
        let vector = self.eat("[");
        let tag = if vector && self.token().starts_with('\'') {
            let tag = self.key_symbol()?;
            self.need(",")?;
            Some(tag)
        } else {
            None
        };
        for (i, name) in names.iter().enumerate() {
            if i != 0 {
                self.need(",")?;
            }
            if !self.eat(name) {
                return Err((
                    self.at(),
                    format!("expected index `{name}`; use each index once in declaration order"),
                ));
            }
        }
        if vector {
            self.need("]")?;
        }
        match (tag, vector, types) {
            (Some(tag), _, _) => Ok(StorageKey::Tagged(tag)),
            (None, true, [ty]) if ty == "Address" => Ok(StorageKey::WrappedAddress),
            (None, false, [ty]) if ty == "Address" => Ok(StorageKey::Bare(BareIndex::Address)),
            (None, false, [ty]) if ty == "u64" => Ok(StorageKey::Bare(BareIndex::U64)),
            (None, false, [ty]) if ty == "u128" => Ok(StorageKey::Bare(BareIndex::U128)),
            _ => Err((at, "expected a symbol-prefixed vector, a single Address in brackets, or a bare Address, u64 or u128 index".into())),
        }
    }

    pub(super) fn members(
        &mut self,
        c: &mut Contract,
        imports: &mut Imports,
        dir: &std::path::Path,
        mut profile: Option<&mut Contract>,
    ) -> Result<()> {
        while !matches!(self.token(), "}" | "") {
            let at = self.at();
            let doc = self.offset();
            if let Some(base) = profile.as_deref_mut()
                && self.eat("expose")
            {
                let name = self.ident()?;
                let f = base
                    .functions
                    .iter_mut()
                    .find(|f| f.name == name)
                    .ok_or_else(|| (at, format!("unknown test export {name}")))?;
                f.public = true;
                self.eat(";");
                continue;
            }
            if self.eat("spec") {
                if profile.is_some() || !imports.is_root() {
                    return Err((at, "spec belongs in the root contract".into()));
                }
                if c.spec.is_some() {
                    return Err((at, "duplicate spec block".into()));
                }
                c.spec = Some(self.specification()?);
                continue;
            }
            if self.eat("const") {
                let name = self.ident()?;
                self.need("=")?;
                let negative = self.eat("-");
                let token = self.token();
                if !token.starts_with(|c: char| c.is_ascii_digit()) {
                    return Err((at, "expected integer constant".into()));
                }
                let mut value = expressions::literal(token, at)?;
                if negative && !expressions::negate_signed(&mut value) {
                    return Err((at, "negative constant requires a signed suffix".into()));
                }
                self.pos += 1;
                if c.constants.insert(name, value).is_some() {
                    return Err((at, "duplicate constant".into()));
                }
                self.terminate()?;
                continue;
            }
            if self.eat("use") {
                self.import(c, imports, dir, at, None)?;
                continue;
            }
            if matches!(&self.tokens[self.pos..], [("private", _), ("event", _), ..]) {
                return Err((
                    at,
                    "use `event` to publish a schema or `emit(topics: …, data: …)` for a raw event"
                        .into(),
                ));
            }
            if self.eat("event") {
                self.event(c, at, doc)?;
                continue;
            }
            if self.eat("module") {
                let alias = self.ident()?;
                self.need("=")?;
                self.import(c, imports, dir, at, Some(alias))?;
                continue;
            }
            if self.eat("group") {
                let name = self.ident()?;
                self.need("{")?;
                let mut methods = vec![self.ident()?];
                while self.eat(",") && self.token() != "}" {
                    methods.push(self.ident()?);
                }
                self.need("}")?;
                if c.groups.insert(name, methods).is_some() {
                    return Err((at, "duplicate export group".into()));
                }
                continue;
            }
            if self.eat("export") {
                let doc = self.export_doc(doc)?;
                if self.token() == "error" && !matches!(self.tokens[self.pos + 1].0, "from" | ",") {
                    self.pos += 1;
                    let group = self.ident()?;
                    self.need(".")?;
                    let case = self.error_case()?;
                    self.need("from")?;
                    let module = self.ident()?;
                    if doc.is_none() {
                        return Err((at, "export error requires documentation".into()));
                    }
                    c.error_docs.push(Export {
                        module,
                        item: format!("{group}.{case}"),
                        at,
                        doc,
                    });
                    continue;
                }
                let mut items = vec![self.ident()?];
                while self.eat(",") && self.token() != "from" {
                    items.push(self.ident()?);
                }
                self.need("from")?;
                let alias = self.ident()?;
                c.exports.extend(items.into_iter().map(|item| Export {
                    module: alias.clone(),
                    item,
                    at,
                    doc: doc.clone(),
                }));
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
                        Some(Guard {
                            error: self.failure_target()?,
                            condition,
                            at,
                        })
                    };
                    self.need(":")?;
                    loop {
                        let method = self.ident()?;
                        if rules.insert(method, guard.clone()).is_some() {
                            return Err((at, "overlapping policy".into()));
                        }
                        if !self.eat(",") || matches!(self.token(), "}" | "when" | "always") {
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
                    let params = self.params(c, &format!("{interface}.{name}"))?;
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
                        throws: None,
                        tuple_success: false,
                        view: false,
                        public: false,
                        imported: false,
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
            if self.eat("errors") {
                let group = if self.token() == "{" {
                    "Error".to_string()
                } else {
                    let n = self.ident()?;
                    Self::check_type_name(c, &n, at)?;
                    n
                };
                if c.error_groups.contains_key(&group) {
                    return Err((at, "duplicate errors block".into()));
                }
                self.document(c, doc, format!("errors {group}"))?;
                self.need("{")?;
                let mut names = vec![];
                loop {
                    let doc = self.offset();
                    let name = self.error_case()?;
                    if name == "trap" {
                        return Err((at, "reserved failure name".into()));
                    }

                    self.document(c, doc, format!("error {group}.{name}"))?;
                    self.need("=")?;
                    let code = self
                        .token()
                        .parse::<u32>()
                        .map_err(|_| (self.at(), "expected error number".into()))?;
                    self.pos += 1;
                    if !c.errors.declare(&group, &name, code) {
                        return Err((at, "duplicate error".into()));
                    }
                    names.push(name);
                    if self.list_end("}")? {
                        break;
                    }
                }
                c.error_groups.insert(group, names);
                self.eat(";");
                continue;
            }
            let published = self.eat("pub");
            if published && !matches!(self.token(), "enum" | "union" | "fn" | "view") {
                return Err((at, "expected `pub fn`, `pub view fn`, `pub enum` or `pub union`; use `record` for published records".into()));
            }
            let local_record = self.eat("local");
            if local_record && self.token() != "struct" {
                return Err((at, "expected `local struct`".into()));
            }
            if matches!(self.token(), "record" | "struct" | "enum" | "union") {
                let kind = self.token();
                self.pos += 1;
                let record = matches!(kind, "struct" | "record");
                let union = kind == "union";
                let n = self.udt_name()?;
                if published || kind == "record" {
                    c.public_types.insert(n.clone());
                }
                if local_record {
                    if self.token() != "{" {
                        return Err((at, "local struct requires named fields".into()));
                    }
                    c.local_records.insert(n.clone());
                }
                self.document(c, doc, format!("type {n}"))?;
                Self::check_type_name(c, &n, at)?;
                if record && self.token() == "(" {
                    let types = self.payload(c, Some(&n))?;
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
                        let pos = self.offset();
                        let tag = self.ident()?;
                        self.document(c, pos, format!("type {n}.{tag}"))?;
                        if !seen.insert(tag.clone()) {
                            return Err((at, "duplicate variant".into()));
                        }
                        if union {
                            let fields = if self.token() == "(" {
                                self.payload(c, None)?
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
                        if self.list_end("}")? {
                            break;
                        }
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
                let mut variants = vec![];
                loop {
                    let pos = self.offset();
                    let field = self.ident()?;
                    self.document(c, pos, format!("type {n}.{field}"))?;
                    if field.len() > 30
                        || fields.iter().any(|(f, _)| f == &field)
                        || variants.contains(&field)
                    {
                        return Err((at, "invalid or duplicate field".into()));
                    }
                    if record {
                        self.need(":")?;
                        fields.push((field, self.type_name()?));
                    } else {
                        variants.push(field);
                    }
                    if self.list_end("}")? {
                        break;
                    }
                }
                if record {
                    c.records.insert(n, fields);
                } else {
                    c.enums.insert(n, variants);
                }
                continue;
            }
            let class = match self.token() {
                "temporary" => Some(StorageClass::Temporary),
                "persistent" => Some(StorageClass::Persistent),
                "instance" => Some(StorageClass::Instance),
                _ => None,
            };
            if let Some(class) = class {
                self.pos += 1;
                let name = self.ident()?;
                let mut indices = vec![];
                let mut names = vec![];
                if self.eat("[") {
                    loop {
                        let pos = self.at();
                        let index = self.ident()?;
                        if names.contains(&index) {
                            return Err((pos, format!("duplicate storage index `{index}`")));
                        }
                        names.push(index);
                        self.need(":")?;
                        indices.push(self.type_name()?);
                        if self.list_end("]")? {
                            break;
                        }
                    }
                }
                self.need(":")?;
                let ty = self.type_name()?;
                if self.token() == "layout" {
                    return Err((self.at(), "use `key` to specify the ledger key".into()));
                }
                let explicit_key = self.eat("key");
                let key = if !indices.is_empty() {
                    if !explicit_key {
                        return Err((
                            self.at(),
                            "indexed storage requires an explicit `key`".into(),
                        ));
                    }
                    self.indexed_key(&names, &indices)?
                } else if !explicit_key {
                    StorageKey::ImplicitSymbol(name.clone())
                } else if self.token().starts_with('"') {
                    let lit = expressions::literal(self.token(), self.at())?;
                    self.pos += 1;
                    StorageKey::String(lit[1..lit.len() - 1].to_owned())
                } else if self
                    .token()
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_digit)
                {
                    let value = self
                        .token()
                        .parse::<u32>()
                        .map_err(|_| (self.at(), "expected u32 storage key".to_string()))?;
                    self.pos += 1;
                    StorageKey::U32(value)
                } else if self.eat("[") {
                    let key = self.key_symbol()?;
                    self.need("]")?;
                    StorageKey::Singleton(key)
                } else {
                    StorageKey::Symbol(self.key_symbol()?)
                };
                let st = Storage {
                    path: name.clone(),
                    class,
                    key,
                    indices,
                    ty,
                    at,
                };
                if c.storage.contains_key(&name) || c.storage.values().any(|v| v.conflicts(&st)) {
                    return Err((at, "duplicate storage name or key".into()));
                }
                c.storage.insert(name, st);
                self.eat(";");
                continue;
            }
            let init = self.eat("init");
            let (name, public, view) = if init {
                ("__constructor".into(), true, false)
            } else if self.eat("authorize") {
                ("__check_auth".into(), true, false)
            } else {
                if self.token() == "entry" {
                    return Err((
                        at,
                        "use `pub fn` or `pub view fn` to export a method".into(),
                    ));
                }
                let view = self.eat("view");
                if view && self.token() != "fn" {
                    return Err((at, "use `pub view fn` for a public read-only method or `view fn` for a private helper".into()));
                }
                self.need("fn")?;
                let name = self.ident()?;
                if name.starts_with("__") {
                    return Err((
                        at,
                        "reserved function name; use `init` or `authorize` for host hooks".into(),
                    ));
                }
                (name, published, view)
            };
            if c.functions.iter().any(|f| f.name == name) {
                return Err((at, "duplicate function name".into()));
            }
            self.document(c, doc, format!("fn {name}"))?;
            let params = self.params(c, &name)?;
            let output = if self.eat("->") {
                if init {
                    return Err((at, "constructor must not return a value".into()));
                }
                self.type_name()?
            } else {
                "void".into()
            };
            let throws = if self.eat("throws") {
                if !public {
                    return Err((at, "throws requires a public contract method".into()));
                }
                let group = self.ident()?;
                Some(if group == "HostError" {
                    Throws::HostError
                } else if self.token() == ":" {
                    return Err((
                        at,
                        "expected `throws HostError` or a declared error group".into(),
                    ));
                } else {
                    let mut panics = vec![];
                    if self.eat("panics") {
                        self.need("(")?;
                        loop {
                            let owner = self.ident()?;
                            self.need(".")?;
                            panics.push(format!("{owner}.{}", self.error_case()?));
                            if !self.eat(",") {
                                break;
                            }
                        }
                        self.need(")")?;
                    }
                    Throws::Group {
                        name: group,
                        panics,
                    }
                })
            } else {
                None
            };
            let tuple_success = self.eat("abi");
            if tuple_success {
                self.need("tuple")?;
                if throws.is_none() || output != "void" || init {
                    return Err((
                        at,
                        "abi tuple requires a fallible method with no return value".into(),
                    ));
                }
            }
            let body = self.block(0)?;
            let f = Func {
                name,
                public,
                view,
                imported: false,
                params,
                output,
                throws,
                tuple_success,
                body,
                at,
            };
            c.functions.push(f);
        }
        Ok(())
    }
}
