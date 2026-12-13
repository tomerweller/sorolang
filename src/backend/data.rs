use super::*;

impl Lower<'_> {
    // Leaf helpers receive fully evaluated arguments, so nested constructors
    // cannot overwrite pending values. Records need sorted keys; storage
    // vectors keep their arguments in source order.
    pub(super) fn store_args(
        &mut self,
        cache: Option<usize>,
        params: impl ExactSizeIterator<Item = usize>,
    ) -> usize {
        let values = cache.map(|pos| pos + 8).unwrap_or_else(|| {
            let pos = self.literals.len().next_multiple_of(8);
            self.literals.resize(pos + params.len() * 8, 0xff);
            pos
        });
        for (i, param) in params.enumerate() {
            self.seq([
                I::I32Const((values + i * 8) as i32),
                I::LocalGet(param as u32),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
            ]);
        }
        values
    }
    // Build large records in one host call instead of copying a growing
    // immutable map for every field.
    pub(super) fn record(&mut self, name: &str, fields: &[(String, String)]) {
        let cache = self.records.get(name).copied();
        let mut sorted = fields.iter().enumerate().collect::<Vec<_>>();
        sorted.sort_by_key(|(_, (name, _))| name);
        let mut keys = Vec::new();
        for (_, (name, _)) in &sorted {
            keys.extend_from_slice(&(self.literals.len() as u32).to_le_bytes());
            keys.extend_from_slice(&(name.len() as u32).to_le_bytes());
            self.literals.extend_from_slice(name.as_bytes());
        }
        let symbols = self.literals.len();
        self.literals.extend(keys);
        let values = self.store_args(cache, sorted.into_iter().map(|(param, _)| param));
        for n in [symbols, values, fields.len()] {
            self.push(I::I64Const(((n as i64) << 32) | 4));
        }
        self.host("map_new_from_linear_memory");
        if let Some(pos) = cache {
            let map = self.slot();
            self.seq([
                I::LocalSet(map),
                I::I32Const(pos as i32),
                I::LocalGet(map),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
                I::LocalGet(map),
            ]);
        }
    }
    // obj_cmp requires at least one host object. Small values compare inline.
    pub(super) fn compare(&mut self, t: &str, op: &str) {
        let signed = match op {
            "==" => I::I64Eq,
            "!=" => I::I64Ne,
            "<" => I::I64LtS,
            ">" => I::I64GtS,
            "<=" => I::I64LeS,
            _ => I::I64GeS,
        };
        if t == "i32" {
            self.push(signed);
            return;
        }
        if matches!(t, "u32" | "bool")
            || matches!(self.contract.schemas.get(t), Some(Schema::Numeric(_)))
        {
            self.push(match op {
                "<" => I::I64LtU,
                ">" => I::I64GtU,
                "<=" => I::I64LeU,
                ">=" => I::I64GeU,
                _ => signed,
            });
            return;
        }
        let mixed = t.starts_with("Option<")
            || matches!(
                t,
                "Val" | "Symbol" | "i128" | "i64" | "u128" | "u64" | "u256" | "i256" | "OptionalId"
            );
        if mixed {
            // An immediate RHS (often 0i128) needs neither a spill nor an
            // object test. Only one branch executes the re-emitted constant.
            let l = self.slot();
            let rhs = if let Some(Op::Wasm(I::I64Const(n))) = self.ops.last()
                && n & 64 == 0
            {
                let value = I::I64Const(*n);
                self.ops.pop();
                self.push(I::LocalTee(l));
                value
            } else {
                let r = self.slot();
                self.seq([I::LocalSet(r), I::LocalTee(l), I::LocalGet(r), I::I64Or]);
                I::LocalGet(r)
            };
            self.seq([
                I::I64Const(64),
                I::I64And,
                I::I64Eqz,
                I::If(BlockType::Result(ValType::I32)),
                I::LocalGet(l),
                rhs.clone(),
                match (t, op) {
                    ("u64" | "u128" | "u256", "<") => I::I64LtU,
                    ("u64" | "u128" | "u256", ">") => I::I64GtU,
                    ("u64" | "u128" | "u256", "<=") => I::I64LeU,
                    ("u64" | "u128" | "u256", ">=") => I::I64GeU,
                    _ => signed.clone(),
                },
                I::Else,
                I::LocalGet(l),
                rhs,
            ]);
        }
        self.host("obj_cmp");
        self.seq([I::I64Const(0), signed]);
        if mixed {
            self.push(I::End)
        }
    }
    pub(super) fn diagnostic(&mut self, text: &str, value: Option<&Expr>) -> Result<()> {
        // Never intern the writable argument slot as part of the message.
        self.literal_args(text);
        if let Some(arg) = value {
            self.expr(arg)?;
            let v = self.slot();
            self.push(I::LocalSet(v));
            let pos = self.literals.len().next_multiple_of(8);
            self.literals.resize(pos + 8, 0xff);
            self.seq([
                I::I32Const(pos as i32),
                I::LocalGet(v),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
            ]);
            self.seq([
                I::I64Const(((pos as i64) << 32) | 4),
                I::I64Const((1 << 32) | 4),
            ]);
        } else {
            if self.literals.is_empty() {
                self.literals.push(0);
            }
            self.seq([I::I64Const(4), I::I64Const(4)]);
        }
        self.host("log_from_linear_memory");
        Ok(())
    }
    pub(super) fn literal(&mut self, text: &str, host: &'static str) {
        self.literal_args(text);
        self.host(host)
    }
    fn literal_args(&mut self, text: &str) {
        let offset = if text.is_empty() {
            0
        } else {
            self.literals
                .windows(text.len())
                .position(|v| v == text.as_bytes())
                .unwrap_or_else(|| {
                    let offset = self.literals.len();
                    self.literals.extend(text.as_bytes());
                    offset
                })
        };
        for n in [offset, text.len()] {
            self.push(I::I64Const(((n as i64) << 32) | 4))
        }
    }
    pub(super) fn tags(&mut self, a: i64, b: i64) {
        if a == b {
            self.seq([I::I64Const(255), I::I64And, I::I64Const(a), I::I64Ne]);
            return;
        }
        let slot = self.slot();
        self.seq([
            I::I64Const(255),
            I::I64And,
            I::LocalTee(slot),
            I::I64Const(a),
            I::I64Ne,
            I::LocalGet(slot),
            I::I64Const(b),
            I::I64Ne,
            I::I32And,
        ]);
    }
    pub(super) fn fail(&mut self, name: &str, at: usize) -> Result<()> {
        if name.starts_with('"') {
            self.diagnostic(&name[1..name.len() - 1], None)?;
            self.seq([I::Drop, I::Unreachable]);
            return Ok(());
        }
        if name == "trap" {
            self.push(I::Unreachable);
            return Ok(());
        }
        let code = self
            .contract
            .errors
            .get(name)
            .ok_or((at, format!("unknown error `{name}`")))?;
        let v: soroban_env_common::Val =
            soroban_env_common::Error::from_contract_error(*code).into();
        self.push(I::I64Const(v.get_payload() as i64));
        self.host("fail_with_error");
        self.push(I::Unreachable);
        Ok(())
    }
    pub(super) fn data_stmt(&mut self, s: &Stmt) -> Result<()> {
        let a = &s.args;
        if s.op == "check" {
            self.typed(&a[0], "bool")?;
            self.seq([I::I64Eqz, I::If(BlockType::Empty)]);
            self.fail(&s.name, s.at)?;
            self.push(I::End);
            return Ok(());
        }
        self.effect(s.at)?;
        match s.op.as_str() {
            "emit" => {
                let (payload, topics) = a.split_last().unwrap();
                self.host("vec_new");
                for topic in topics {
                    self.expr(topic)?;
                    self.host("vec_push_back");
                }
                self.expr(payload)?;
                self.host("contract_event");
            }
            "delete" => {
                self.key(&s.name, a, s.at)?;
                self.push(I::I64Const(self.contract.storage[&s.name].class));
                self.host("del_contract_data");
            }
            "extend" => {
                let (args, ttl) = a.split_at(a.len() - 2);
                let host = if s.name == "instance" && args.is_empty() {
                    "extend_current_contract_instance_and_code_ttl"
                } else {
                    self.key(&s.name, args, s.at)?;
                    let st = &self.contract.storage[&s.name];
                    if st.class == 2 {
                        return Err((s.at, "use extend instance".into()));
                    }
                    self.push(I::I64Const(st.class));
                    "extend_contract_data_ttl"
                };
                for arg in ttl {
                    self.typed(arg, "u32")?
                }
                self.host(host);
            }
            _ => unreachable!(),
        }
        self.push(I::Drop);
        Ok(())
    }
    pub(super) fn data_expr(&mut self, e: &Expr) -> Result<Option<String>> {
        let a = &e.args;
        let op = e.op.as_str();
        let t = match op {
            _ if op.starts_with('\'') => {
                self.symbol(&op[1..op.len() - 1], e.at)?;
                "Symbol"
            }
            _ if op.starts_with('"') => {
                self.literal(&op[1..op.len() - 1], "string_new_from_linear_memory");
                "String"
            }
            "!" => {
                self.typed(&a[0], "bool")?;
                self.seq([I::I64Eqz, I::I64ExtendI32U]);
                "bool"
            }
            "if:" | "&&" | "||" => {
                self.typed(&a[0], "bool")?;
                self.seq([I::I32WrapI64, I::If(BlockType::Result(I64))]);
                let t = if op == "||" {
                    self.push(I::I64Const(1));
                    "bool".into()
                } else {
                    self.expr(&a[1])?
                };
                self.push(I::Else);
                if op == "&&" {
                    expect(&t, "bool", e.at)?;
                    self.push(I::I64Const(0))
                } else {
                    self.typed(a.last().unwrap(), &t)?
                }
                self.push(I::End);
                return Ok(Some(t));
            }
            "==" | "!=" | "<" | ">" | "<=" | ">=" => {
                let t = self.expr(&a[0])?;
                self.typed(&a[1], &t)?;
                self.compare(&t, op);
                self.push(I::I64ExtendI32U);
                "bool"
            }
            "match:" => {
                // A nonescaping receipt needs neither a host vector nor symbol allocation.
                let direct = matches!(a[0].info.as_ref().unwrap().kind, crate::ir::Kind::TryCall);
                let t = if direct {
                    self.invoke(&a[0], true)?
                } else {
                    self.expr(&a[0])?
                };
                let variants = self
                    .contract
                    .variants(&t)
                    .ok_or((e.at, "match needs an enum or union".into()))?;
                let mut left = variants.clone();
                let tag = self.slot();
                let union = if let Some(Schema::Union(cases)) = self.contract.schemas.get(&t) {
                    let value = self.slot();
                    self.push(I::LocalTee(value));
                    Some((value, cases))
                } else {
                    None
                };
                if !direct {
                    self.push(I::I64Const(4));
                    self.host("vec_get");
                }
                self.push(I::LocalSet(tag));
                let mut result: Option<String> = None;
                for arm in &a[1..] {
                    let i = left
                        .iter()
                        .position(|n| n == &arm.op)
                        .ok_or((arm.at, "unknown or repeated variant".into()))?;
                    left.remove(i);
                    self.push(I::LocalGet(tag));
                    if direct {
                        let index = variants.iter().position(|name| name == &arm.op).unwrap();
                        self.seq([I::I64Const(index as i64), I::I64Eq]);
                    } else {
                        self.symbol(&arm.op, arm.at)?;
                        self.compare("Symbol", "==");
                    }
                    self.push(I::If(BlockType::Result(I64)));
                    // A matching symbol alone must not select a privileged
                    // branch if the encoded case has the wrong payload.
                    if let Some((value, cases)) = union {
                        let (_, fields) = cases.iter().find(|(n, _)| n == &arm.op).unwrap();
                        self.push(I::LocalGet(value));
                        self.host("vec_len");
                        self.seq([I::I64Const(((1 + fields.len() as i64) << 32) | 4), I::I64Ne]);
                        self.trap_if();
                        for (i, field) in fields.iter().enumerate() {
                            self.seq([I::LocalGet(value), I::I64Const(((1 + i as i64) << 32) | 4)]);
                            self.host("vec_get");
                            if let Some(binding) = arm.args.get(i + 1) {
                                let slot = self.slot();
                                self.push(I::LocalTee(slot));
                                self.locals
                                    .insert(binding.op.clone(), (slot, field.clone()));
                            }
                            self.validate(field);
                        }
                    }
                    let ty = self.expr(&arm.args[0])?;
                    for binding in &arm.args[1..] {
                        self.locals.remove(&binding.op);
                    }
                    if let Some(ref prev) = result {
                        expect(&ty, prev, arm.at)?
                    }
                    result = Some(ty);
                    self.push(I::Else);
                }
                if !left.is_empty() {
                    return Err((e.at, format!("missing variants: {}", left.join(", "))));
                }
                self.push(I::Unreachable);
                for _ in &a[1..] {
                    self.push(I::End)
                }
                return Ok(result);
            }
            _ if op.starts_with('.') => {
                let field = &op[1..];
                let base = &a[0];
                if let Some(Schema::Union(_)) = self.contract.schemas.get(&base.op) {
                    self.host("vec_new");
                    self.symbol(field, e.at)?;
                    self.host("vec_push_back");
                    for value in &a[1..] {
                        self.expr(value)?;
                        self.host("vec_push_back");
                    }
                    return Ok(Some(base.op.clone()));
                }
                if let Some(Schema::Numeric(variants)) = self.contract.schemas.get(&base.op) {
                    let (_, value) = variants
                        .iter()
                        .find(|(n, _)| n == field)
                        .ok_or((e.at, "unknown numeric variant".into()))?;
                    self.push(I::I64Const((i64::from(*value) << 32) | 4));
                    return Ok(Some(base.op.clone()));
                }
                if let Some(variants) = self.contract.enums.get(&base.op) {
                    if !variants.iter().any(|v| v == field) {
                        return Err((e.at, "unknown variant".into()));
                    }
                    self.host("vec_new");
                    self.symbol(field, e.at)?;
                    self.host("vec_push_back");
                    return Ok(Some(base.op.clone()));
                }
                let record = self.expr(base)?;
                let (_, t) = self
                    .contract
                    .records
                    .get(&record)
                    .and_then(|fields| fields.iter().find(|(f, _)| f == field))
                    .ok_or((e.at, "unknown field".into()))?;
                let source = match self.ops.last() {
                    Some(Op::Wasm(I::LocalGet(index)))
                        if self.locals.values().any(|(i, _)| i == index)
                            || self.fields.values().any(|(i, _)| i == index) =>
                    {
                        Some((*index, field.to_owned()))
                    }
                    _ => None,
                };
                if let Some(key) = &source
                    && let Some(&(cached, _)) = self.fields.get(key)
                {
                    self.ops.pop();
                    self.push(I::LocalGet(cached));
                    return Ok(Some(t.clone()));
                }
                let cache = self.records.get(&record).copied();
                if let Some(pos) = cache {
                    let map = self.slot();
                    let index = self.contract.records[&record]
                        .iter()
                        .filter(|(f, _)| f.as_str() < field)
                        .count();
                    let load = I::I64Load(MemArg {
                        offset: 0,
                        align: 3,
                        target: MemArgTarget::Memory(0),
                        ordering: None,
                    });
                    self.seq([
                        I::LocalTee(map),
                        I::I32Const(pos as i32),
                        load.clone(),
                        I::I64Eq,
                        I::If(BlockType::Result(I64)),
                        I::I32Const((pos + 8 * (index + 1)) as i32),
                        load,
                        I::Else,
                        I::LocalGet(map),
                    ]);
                }
                self.symbol(field, e.at)?;
                self.host("map_get");
                if cache.is_some() {
                    self.push(I::End);
                }
                let slot = self.slot();
                self.push(I::LocalTee(slot));
                self.validate(t);
                self.push(I::LocalGet(slot));
                if let Some(key) = source {
                    self.fields.insert(key, (slot, self.depth));
                }
                return Ok(Some(t.clone()));
            }
            _ if op.starts_with('@') && self.contract.records.contains_key(&op[1..]) => {
                let fields = &self.contract.records[&op[1..]];
                if fields.len() != a.len() {
                    return Err((e.at, "wrong field count".into()));
                }
                if fields.len() >= 4
                    && fields.len() <= 32
                    && !op.starts_with("@$event_")
                    && self.arithmetic.get(op).is_some_and(|&n| n >= 3)
                {
                    for arg in a {
                        self.expr(arg)?;
                    }
                    let index = self
                        .contract
                        .records
                        .keys()
                        .position(|name| name == &op[1..])
                        .unwrap();
                    self.ops.push(Op::Convert(Conversion::Record(index)));
                    return Ok(Some(op[1..].into()));
                }
                self.host("map_new");
                for ((field, t), arg) in fields.iter().zip(a) {
                    // SDK event maps omit void values. Evaluate the expression
                    // exactly once, even when the field is omitted.
                    if op.starts_with("@$event_")
                        && (matches!(t.as_str(), "OptionalId" | "Unit" | "Val")
                            || t.starts_with("Option<"))
                    {
                        let map = self.slot();
                        let value = self.slot();
                        self.push(I::LocalSet(map));
                        self.typed(arg, t)?;
                        self.seq([
                            I::LocalTee(value),
                            I::I64Const(2),
                            I::I64Ne,
                            I::If(BlockType::Result(I64)),
                            I::LocalGet(map),
                        ]);
                        self.symbol(field, e.at)?;
                        self.push(I::LocalGet(value));
                        self.host("map_put");
                        self.seq([I::Else, I::LocalGet(map), I::End]);
                        continue;
                    }
                    self.symbol(field, e.at)?;
                    self.typed(arg, t)?;
                    self.host("map_put");
                }
                &op[1..]
            }
            _ => return Ok(None),
        };
        Ok(Some(t.to_string()))
    }
}
