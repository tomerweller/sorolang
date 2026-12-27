use super::*;
use crate::syntax::{BinaryOp, ExprKind, IntLit, Namespace, StorageClass, UnaryOp};
use soroban_env_common::{I256 as Signed256, U256 as Unsigned256, num};

fn int256(x: &Int256Parts) -> Signed256 {
    num::i256_from_pieces(x.hi_hi, x.hi_lo, x.lo_hi, x.lo_lo)
}
fn uint256(x: &UInt256Parts) -> Unsigned256 {
    num::u256_from_pieces(x.hi_hi, x.hi_lo, x.lo_hi, x.lo_lo)
}
fn signed256(n: Signed256) -> ScVal {
    let (hi_hi, hi_lo, lo_hi, lo_lo) = num::i256_into_pieces(n);
    ScVal::I256(Int256Parts {
        hi_hi,
        hi_lo,
        lo_hi,
        lo_lo,
    })
}
fn unsigned256(n: Unsigned256) -> ScVal {
    let (hi_hi, hi_lo, lo_hi, lo_lo) = num::u256_into_pieces(n);
    ScVal::U256(UInt256Parts {
        hi_hi,
        hi_lo,
        lo_hi,
        lo_lo,
    })
}
fn number(x: &Int128Parts) -> i128 {
    ((x.hi as i128) << 64) | x.lo as i128
}
fn unsigned(x: &UInt128Parts) -> u128 {
    ((x.hi as u128) << 64) | x.lo as u128
}
fn signed(x: i128) -> Int128Parts {
    Int128Parts {
        hi: (x >> 64) as i64,
        lo: x as u64,
    }
}
fn unsigned_parts(x: u128) -> UInt128Parts {
    UInt128Parts {
        hi: (x >> 64) as u64,
        lo: x as u64,
    }
}
macro_rules! calc {
    ($op:expr,$x:expr,$y:expr) => {{
        let (x, y) = ($x, $y);
        match $op {
            BinaryOp::Add => x.checked_add(y),
            BinaryOp::Sub => x.checked_sub(y),
            BinaryOp::Mul => x.checked_mul(y),
            BinaryOp::Rem if y != 0 => Some(x.wrapping_rem(y)),
            BinaryOp::Rem => None,
            _ => x.checked_div(y),
        }
        .ok_or("overflow or division by zero")
    }};
}
fn utf8_str<'a>(s: &'a ScString, what: &str) -> Result<&'a str> {
    std::str::from_utf8(s.0.as_slice()).map_err(|_| format!("invalid UTF-8 in {what}"))
}

fn test_address(addr: ScAddress, muxed: bool, protocol: u32) -> Result<ScVal> {
    match &addr {
        ScAddress::Account(_) | ScAddress::Contract(_) => (),
        ScAddress::MuxedAccount(_) | ScAddress::MuxedContract(_) if !muxed => {
            return Err("address expects a G... account or C... contract; use muxed_address(...) for muxed addresses".into());
        }
        ScAddress::MuxedAccount(_) if protocol < 23 => {
            return Err("muxed account requires protocol 23 or higher".into());
        }
        ScAddress::MuxedContract(_) if protocol < 30 => {
            return Err("muxed contract requires protocol 30 or higher".into());
        }
        ScAddress::MuxedAccount(_) | ScAddress::MuxedContract(_) => (),
        _ => return Err("unsupported Stellar StrKey for this address type".into()),
    }
    Ok(ScVal::Address(addr))
}

fn parse_address_strkey(s: &ScString, muxed: bool, protocol: u32) -> Result<ScVal> {
    let text = utf8_str(s, "address StrKey")?;
    let addr = text.parse::<ScAddress>().map_err(|_| {
        if muxed {
            "invalid Stellar muxed address StrKey; expected G..., C..., M... or W..."
        } else {
            "invalid Stellar address StrKey; expected a G... account or C... contract"
        }
    })?;
    test_address(addr, muxed, protocol)
}

fn make_muxed_address(base: &ScAddress, id: u64, protocol: u32) -> Result<ScVal> {
    let addr = match base {
        ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(ed25519))) => {
            ScAddress::MuxedAccount(MuxedEd25519Account {
                id,
                ed25519: ed25519.clone(),
            })
        }
        ScAddress::Contract(contract_id) => ScAddress::MuxedContract(MuxedContract {
            id,
            contract_id: contract_id.clone(),
        }),
        other => {
            return Err(format!(
                "muxed_address(base, id) expects an unmuxed G... account or C... contract address, found {}",
                format_address(other)
            ));
        }
    };
    test_address(addr, true, protocol)
}

fn contract_address<'a>(helper_name: &str, value: &'a ScVal) -> Result<&'a ContractId> {
    match value {
        ScVal::Address(ScAddress::Contract(id)) => Ok(id),
        ScVal::Address(other) => Err(format!(
            "{helper_name} requires a contract address (C...), found {}",
            format_address(other)
        )),
        other => Err(format!(
            "{helper_name} requires a contract address (C...), found {}",
            format_scval(other)
        )),
    }
}

fn build_credit_asset(code: &ScString, issuer: &ScString) -> Result<Asset> {
    let code = utf8_str(code, "asset code")?;
    let bytes = code.as_bytes();
    if bytes.is_empty() || bytes.len() > 12 || !bytes.iter().all(u8::is_ascii_alphanumeric) {
        return Err(format!(
            "invalid asset code {code:?}; expected 1 to 12 ASCII alphanumeric characters"
        ));
    }
    let issuer_text = utf8_str(issuer, "asset issuer StrKey")?;
    let issuer = issuer_text
        .parse::<AccountId>()
        .map_err(|_| "invalid asset issuer StrKey; expected a Stellar G... account")?;
    if bytes.len() <= 4 {
        let mut padded = [0u8; 4];
        padded[..bytes.len()].copy_from_slice(bytes);
        Ok(Asset::CreditAlphanum4(AlphaNum4 {
            asset_code: AssetCode4(padded),
            issuer,
        }))
    } else {
        let mut padded = [0u8; 12];
        padded[..bytes.len()].copy_from_slice(bytes);
        Ok(Asset::CreditAlphanum12(AlphaNum12 {
            asset_code: AssetCode12(padded),
            issuer,
        }))
    }
}

// Only the raw storage helpers take a class symbol. Declared slots already
// carry the host's StorageType.
fn storage_class(kind: &ScSymbol) -> Result<StorageClass> {
    match kind.to_utf8_string_lossy().as_str() {
        "Instance" => Ok(StorageClass::Instance),
        "Persistent" => Ok(StorageClass::Persistent),
        "Temporary" => Ok(StorageClass::Temporary),
        _ => Err("unknown storage kind".into()),
    }
}

pub(super) fn expr_label(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Call { name, .. } => format!("@{name}"),
        ExprKind::NamespacedCall { ns, name, .. } => format!("@{}::{name}", ns.as_str()),
        ExprKind::Ident(name) => name.clone(),
        ExprKind::Binary { op, .. } => op.token().into(),
        ExprKind::Unary {
            op: UnaryOp::Not, ..
        } => "!".into(),
        ExprKind::Unary {
            op: UnaryOp::Neg, ..
        } => "neg:".into(),
        ExprKind::Member {
            name,
            args: Some(_),
            ..
        } => format!(".{name}()"),
        ExprKind::Member {
            name, args: None, ..
        } => format!(".{name}"),
        ExprKind::InterfaceCall {
            try_call, method, ..
        } => {
            let prefix = if *try_call { "try" } else { "call" };
            format!("{prefix}:{method}")
        }
        ExprKind::Inspect { slot, .. } => format!("@inspect:{slot}"),
        ExprKind::Setup { slot, .. } => format!("@setup:{slot}"),
        _ => "expression".into(),
    }
}

fn eval_int(lit: &IntLit) -> Result<ScVal> {
    use ScVal::*;
    match lit.suffix {
        Some(Type::I256) => Ok(signed256(lit.digits.parse().map_err(err)?)),
        Some(Type::U256) => Ok(unsigned256(lit.digits.parse().map_err(err)?)),
        Some(Type::I128) => Ok(I128(signed(lit.digits.parse::<i128>().map_err(err)?))),
        Some(Type::U128) => Ok(U128(unsigned_parts(
            lit.digits.parse::<u128>().map_err(err)?,
        ))),
        Some(Type::I64) => Ok(I64(lit.digits.parse().map_err(err)?)),
        Some(Type::U64) => Ok(U64(lit.digits.parse().map_err(err)?)),
        Some(Type::I32) => Ok(I32(lit.digits.parse().map_err(err)?)),
        Some(Type::U32) | None => Ok(U32(lit.digits.parse().map_err(err)?)),
        _ => Err("invalid integer literal".into()),
    }
}

impl Test<'_> {
    fn storage_op(
        &mut self,
        op: &str,
        class: StorageClass,
        key: &ScVal,
        value: Option<&ScVal>,
        catch: bool,
    ) -> Result<ScVal> {
        let h = &self.h;
        let key = Val::try_from_val(h, key).map_err(err)?;
        let value = value
            .map(|v| Val::try_from_val(h, v))
            .transpose()
            .map_err(err)?;
        let result = h.with_test_contract_frame(
            self.current.clone(),
            Symbol::try_from_val(h, &"fixture").map_err(err)?,
            || match (op, value) {
                (helper::store, Some(v)) => h.put_contract_data(key, v, class).map(Into::into),
                (helper::erase, _) => h.del_contract_data(key, class).map(Into::into),
                (helper::has, _) => h.has_contract_data(key, class).map(Into::into),
                (helper::ttl, _) => Ok(h
                    .get_contract_data_live_until_ledger(key, class)?
                    .saturating_sub(h.get_ledger_sequence()?.into())
                    .into()),
                (helper::read, _) if h.has_contract_data(key, class)?.into() => {
                    h.get_contract_data(key, class)
                }
                (helper::read, _) => Ok(Val::VOID.into()),
                _ => unreachable!(),
            },
        );
        let value = match result {
            Err(e) if catch => e.error.into(),
            Ok(_) if catch => {
                return self.failed(
                    ExpectationFailure::Succeeded(format!("@env::{op}")),
                    "storage operation succeeded",
                );
            }
            Err(e) => {
                return self.failed(
                    ExpectationFailure::Rejected(format!("@env::{op}"), e.error),
                    err(e),
                );
            }
            Ok(v) => v,
        };
        ScVal::try_from_val(&self.h, &value).map_err(err)
    }

    pub fn eval(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
        // On failure retain the innermost expression. Successful evaluations
        // restore the caller's site, including the enclosing assertion.
        let caller = self.site;
        self.site = e.at;
        let result = self.eval_expr(e, catch);
        if result.is_ok() {
            self.site = caller;
        }
        result
    }

    fn eval_all(&mut self, exprs: &[Expr]) -> Result<Vec<ScVal>> {
        exprs.iter().map(|a| self.eval(a, false)).collect()
    }

    fn eval_expr(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
        use ScVal::*;
        match &e.kind {
            ExprKind::Bool(b) => Ok(Bool(*b)),
            ExprKind::Int(lit) => eval_int(lit),
            ExprKind::Str(s) => Ok(String(ScString(s.as_str().try_into().map_err(err)?))),
            ExprKind::Symbol(s) => symbol(s),
            ExprKind::Ident(name) => self.eval_ident(name),
            ExprKind::Unary { op, operand } => self.eval_unary(*op, operand),
            ExprKind::Binary { op, left, right } => self.eval_binary(*op, left, right),
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let Bool(cond) = self.eval(cond, false)? else {
                    return Err("expected bool".into());
                };
                self.eval(if cond { then_expr } else { else_expr }, false)
            }
            ExprKind::Default { value, fallback } => match self.eval_optional(value)? {
                Some(value) => Ok(value),
                None => self.eval(fallback, false),
            },
            ExprKind::Demand { value, error } => self
                .eval_optional(value)?
                .ok_or_else(|| format!("required value missing: {error}")),
            ExprKind::Tuple(items) | ExprKind::Vec { items, .. } => vector(self.eval_all(items)?),
            ExprKind::Map { entries, .. } => self.eval_map(entries),
            ExprKind::Member { base, name, args } => self.eval_member(base, name, args.as_deref()),
            ExprKind::Call { name, args, .. } => self.eval_call(name, args, catch),
            ExprKind::NamespacedCall {
                ns: Namespace::Env,
                name,
                args,
            } => self.eval_env(name, args, e.at, catch),
            ExprKind::Setup {
                slot,
                indices,
                value,
            } => self.eval_storage_slot(slot, indices, Some(value), catch),
            ExprKind::Inspect { slot, indices } => {
                self.eval_storage_slot(slot, indices, None, catch)
            }
            ExprKind::InterfaceCall {
                try_call: false,
                method,
                target,
                args,
            } => self.eval_interface_call(method, target, args, None, e.at, catch),
            ExprKind::MockCall {
                method,
                target,
                args,
                response,
            } => self.eval_interface_call(method, target, args, Some(response), e.at, catch),
            ExprKind::MockAuth => {
                self.mock_auth()?;
                Ok(Void)
            }
            ExprKind::DenyAuth => {
                self.enforce_auth(vec![])?;
                Ok(Void)
            }
            _ => Err(format!("unsupported in tests: {}", expr_label(e))),
        }
    }

    fn eval_ident(&self, name: &str) -> Result<ScVal> {
        match name {
            "events" => vector(self.events.clone()),
            "auths" => auths(&self.auth),
            "unit" => Ok(ScVal::Void),
            "self" => Ok(address(&self.current)),
            _ => {
                if let Some(lit) = self.schema.constants.get(name) {
                    return eval_int(lit);
                }
                self.vars
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown test expression {name}"))
            }
        }
    }

    fn eval_unary(&mut self, op: UnaryOp, operand: &Expr) -> Result<ScVal> {
        use ScVal::*;
        let value = self.eval(operand, false)?;
        match (op, value) {
            (UnaryOp::Not, Bool(b)) => Ok(Bool(!b)),
            (UnaryOp::Neg, I32(x)) => Ok(I32(x.checked_neg().ok_or("overflow")?)),
            (UnaryOp::Neg, I64(x)) => Ok(I64(x.checked_neg().ok_or("overflow")?)),
            (UnaryOp::Neg, I256(x)) => Ok(signed256(int256(&x).checked_neg().ok_or("overflow")?)),
            (UnaryOp::Neg, I128(x)) => {
                Ok(I128(signed(number(&x).checked_neg().ok_or("overflow")?)))
            }
            _ => Err(format!(
                "unknown test expression {}",
                if op == UnaryOp::Not { "!" } else { "neg:" }
            )),
        }
    }

    fn eval_binary(&mut self, op: BinaryOp, left: &Expr, right: &Expr) -> Result<ScVal> {
        use ScVal::*;
        if matches!(op, BinaryOp::And | BinaryOp::Or) {
            let Bool(lhs) = self.eval(left, false)? else {
                return Err("expected bool".into());
            };
            if lhs == (op == BinaryOp::Or) {
                return Ok(Bool(lhs));
            }
            let Bool(rhs) = self.eval(right, false)? else {
                return Err("expected bool".into());
            };
            return Ok(Bool(rhs));
        }
        let a = self.eval(left, false)?;
        let b = self.eval(right, false)?;
        match op {
            BinaryOp::Eq => Ok(Bool(equal(&a, &b)?)),
            BinaryOp::Ne => Ok(Bool(!equal(&a, &b)?)),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
                if a.discriminant() == b.discriminant() =>
            {
                Ok(Bool(match op {
                    BinaryOp::Gt => a > b,
                    BinaryOp::Lt => a < b,
                    BinaryOp::Ge => a >= b,
                    _ => a <= b,
                }))
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                match (&a, &b) {
                    (U32(x), U32(y)) => Ok(U32(calc!(op, *x, *y)?)),
                    (I32(x), I32(y)) => Ok(I32(calc!(op, *x, *y)?)),
                    (I64(x), I64(y)) => Ok(I64(calc!(op, *x, *y)?)),
                    (U64(x), U64(y)) => Ok(U64(calc!(op, *x, *y)?)),
                    (I256(x), I256(y)) => Ok(signed256(calc!(op, int256(x), int256(y))?)),
                    (U256(x), U256(y)) => Ok(unsigned256(calc!(op, uint256(x), uint256(y))?)),
                    (I128(x), I128(y)) => Ok(I128(signed(calc!(op, number(x), number(y))?))),
                    (U128(x), U128(y)) => {
                        Ok(U128(unsigned_parts(calc!(op, unsigned(x), unsigned(y))?)))
                    }
                    _ => Err("expected matching arithmetic types".into()),
                }
            }
            BinaryOp::In => match (&a, &b) {
                (item, Vec(Some(items))) => Ok(Bool(items.iter().any(|x| x == item))),
                (key, Map(Some(items))) => Ok(Bool(items.iter().any(|row| row.key == *key))),
                _ => Err("unknown test expression in:".into()),
            },
            BinaryOp::Concat => match (&a, &b) {
                (Vec(Some(x)), Vec(Some(y))) => vector(x.iter().chain(y.iter()).cloned().collect()),
                (Bytes(x), Bytes(y)) => Ok(Bytes(ScBytes(
                    [x.as_slice(), y.as_slice()]
                        .concat()
                        .try_into()
                        .map_err(err)?,
                ))),
                _ => Err("unknown test expression ++".into()),
            },
            _ => Err(format!("unknown test expression {}", op.token())),
        }
    }

    fn eval_optional(&mut self, source: &Expr) -> Result<Option<ScVal>> {
        use ScVal::*;
        if let ExprKind::NamespacedCall {
            ns: Namespace::Env,
            name,
            args,
        } = &source.kind
            && name == helper::get
            && let [col, key] = args.as_slice()
        {
            let collection = self.eval(col, false)?;
            let key = self.eval(key, false)?;
            Ok(match (collection, key) {
                (Map(Some(m)), key) => m
                    .iter()
                    .find(|row| row.key == key)
                    .map(|row| row.val.clone()),
                (Vec(Some(v)), U32(i)) => {
                    Some(v.get(i as usize).ok_or("index out of range")?.clone())
                        .filter(|v| *v != Void)
                }
                (Bytes(v), U32(i)) => Some(U32(*v
                    .get(i as usize)
                    .ok_or("byte index out of bounds")?
                    as u32)),
                _ => return Err("invalid collection index".into()),
            })
        } else {
            let value = self.eval(source, false)?;
            Ok((value != Void).then_some(value))
        }
    }

    fn eval_map(&mut self, pairs: &[(Expr, Expr)]) -> Result<ScVal> {
        let mut entries = std::vec::Vec::with_capacity(pairs.len());
        for (k, v) in pairs {
            entries.push(ScMapEntry {
                key: self.eval(k, false)?,
                val: self.eval(v, false)?,
            });
        }
        entries.sort_by(|a, b| a.key.cmp(&b.key));
        if entries.windows(2).any(|w| w[0].key == w[1].key) {
            return Err("duplicate map key".into());
        }
        Ok(ScVal::Map(Some(entries.try_into().map_err(err)?)))
    }

    fn eval_member(&mut self, base: &Expr, name: &str, args: Option<&[Expr]>) -> Result<ScVal> {
        use ScVal::*;
        if let ExprKind::Ident(ty) = &base.kind {
            let payload = args.unwrap_or(&[]);
            if let Some(syntax::Schema::Numeric(variants)) = self.schema.schemas.get(ty)
                && payload.is_empty()
                && let Some((_, n)) = variants.iter().find(|(tag, _)| tag == name)
            {
                return Ok(U32(*n));
            }
            let arity = match self.schema.schemas.get(ty) {
                Some(syntax::Schema::Union(cases)) => cases
                    .iter()
                    .find(|(tag, _)| tag == name)
                    .map(|(_, ts)| ts.len()),
                _ => self
                    .schema
                    .enums
                    .get(ty)
                    .filter(|tags| tags.iter().any(|tag| tag == name))
                    .map(|_| 0),
            };
            if let Some(n) = arity {
                if n != payload.len() {
                    return Err(format!("wrong payload for {name}"));
                }
                let mut values = vec![symbol(name)?];
                for value in payload {
                    values.push(self.eval(value, false)?);
                }
                return vector(values);
            }
        }
        let target = self.eval(base, false)?;
        if let Some(call_args) = args {
            let evaluated = self.eval_all(call_args)?;
            return match (name, target, evaluated.as_slice()) {
                ("append", Vec(Some(v)), [item]) => {
                    let mut items = v.to_vec();
                    items.push(item.clone());
                    vector(items)
                }
                ("with", Vec(Some(v)), [U32(i), item]) => {
                    let mut items = v.to_vec();
                    *items
                        .get_mut(*i as usize)
                        .ok_or("vector index out of bounds")? = item.clone();
                    vector(items)
                }
                ("with", Bytes(v), [U32(i), U32(item)]) => {
                    let mut items = v.to_vec();
                    *items
                        .get_mut(*i as usize)
                        .ok_or("byte index out of bounds")? = u8::try_from(*item).map_err(err)?;
                    Ok(Bytes(ScBytes(items.try_into().map_err(err)?)))
                }
                ("with", Map(Some(v)), [key, item]) => {
                    let mut entries = v.to_vec();
                    match entries.binary_search_by(|row| row.key.cmp(key)) {
                        Ok(i) => entries[i].val = item.clone(),
                        Err(i) => entries.insert(
                            i,
                            ScMapEntry {
                                key: key.clone(),
                                val: item.clone(),
                            },
                        ),
                    }
                    Ok(Map(Some(entries.try_into().map_err(err)?)))
                }
                _ => Err(format!("unknown test expression .{name}()")),
            };
        }
        match (name, &target) {
            ("length", Vec(Some(v))) => Ok(U32(v.len() as u32)),
            ("length", Map(Some(v))) => Ok(U32(v.len() as u32)),
            ("length", Bytes(v)) => Ok(U32(v.len() as u32)),
            (_, Map(Some(m))) => {
                let k = symbol(name)?;
                m.iter()
                    .find(|x| x.key == k)
                    .map(|x| x.val.clone())
                    .ok_or_else(|| format!("missing field .{name}"))
            }
            _ => Err(format!("unknown test expression .{name}")),
        }
    }

    fn eval_call(&mut self, name: &str, raw_args: &[Expr], catch: bool) -> Result<ScVal> {
        if let Some(event) = self.schema.events.get(name) {
            return self.eval_event(name, event, raw_args);
        }
        if let Some(fields) = self.schema.records.get(name) {
            return self.eval_record(name, fields, raw_args);
        }
        if let Some(syntax::Schema::Tuple(fields)) = self.schema.schemas.get(name) {
            if fields.len() != raw_args.len() {
                return Err(format!("wrong field count for {name}"));
            }
            return vector(self.eval_all(raw_args)?);
        }
        let args = self.eval_all(raw_args)?;
        let mode = if catch {
            CallMode::ExpectFail
        } else {
            CallMode::Normal
        };
        let id = self.current.clone();
        if !self.deployed {
            self.invoke(&id, None, &[], CallMode::Normal)?;
            self.deployed = true;
        }
        self.invoke(&id, Some(name), &args, mode)
    }

    fn eval_event(
        &mut self,
        name: &str,
        event: &syntax::Event,
        raw_args: &[Expr],
    ) -> Result<ScVal> {
        if event.fields.len() != raw_args.len() {
            return Err(format!("wrong field count for event {name}"));
        }
        let mut topics = event
            .prefix
            .iter()
            .map(|p| symbol(p))
            .collect::<Result<std::vec::Vec<_>>>()?;
        let mut data = std::vec::Vec::new();
        for (i, ((field, ty), arg)) in event.fields.iter().zip(raw_args).enumerate() {
            let value = self.eval(arg, false)?;
            if !matches_type(self.schema, &value, ty) {
                return Err(format!("expected {ty} for {name}.{field}"));
            }
            if i < event.topics {
                topics.push(value);
            } else {
                data.push(value);
            }
        }
        let data = match event.format {
            syntax::EventFormat::Single => data.pop().unwrap_or(ScVal::Void),
            syntax::EventFormat::Vec => vector(data)?,
            syntax::EventFormat::Map => {
                let mut entries = std::vec::Vec::new();
                for ((key, _), val) in event.fields[event.topics..].iter().zip(data) {
                    if val != ScVal::Void {
                        entries.push(ScMapEntry {
                            key: symbol(key)?,
                            val,
                        });
                    }
                }
                entries.sort_by(|x, y| x.key.cmp(&y.key));
                ScVal::Map(Some(entries.try_into().map_err(err)?))
            }
        };
        vector(vec![address(&self.current), vector(topics)?, data])
    }

    fn eval_record(
        &mut self,
        name: &str,
        fields: &[(String, Type)],
        raw_args: &[Expr],
    ) -> Result<ScVal> {
        if fields.len() != raw_args.len() {
            return Err(format!("wrong field count for {name}"));
        }
        let mut entries = std::vec::Vec::new();
        for ((field, _), arg) in fields.iter().zip(raw_args) {
            let ExprKind::FieldArg {
                name: arg_name,
                value,
            } = &arg.kind
            else {
                return Err(format!("expected field {field}"));
            };
            if arg_name != field {
                return Err(format!("expected field {field}"));
            }
            entries.push(ScMapEntry {
                key: symbol(field)?,
                val: self.eval(value, false)?,
            });
        }
        entries.sort_by(|a, b| a.key.cmp(&b.key));
        Ok(ScVal::Map(Some(entries.try_into().map_err(err)?)))
    }

    fn eval_storage_slot(
        &mut self,
        slot_name: &str,
        raw_indices: &[Expr],
        raw_value: Option<&Expr>,
        catch: bool,
    ) -> Result<ScVal> {
        let slot = self
            .schema
            .storage
            .get(slot_name)
            .ok_or_else(|| format!("unknown storage {slot_name}"))?;
        let indices = self.eval_all(raw_indices)?;
        let value = raw_value.map(|v| self.eval(v, false)).transpose()?;
        if indices.len() != slot.indices.len()
            || indices
                .iter()
                .zip(&slot.indices)
                .any(|(v, t)| !matches_type(self.schema, v, t))
        {
            return Err(format!("invalid indices for {slot_name}"));
        }
        let key = verification::observe::storage_key(slot, indices)?;
        if let Some(value) = value {
            if !matches_type(self.schema, &value, &slot.ty) {
                return Err(format!("expected {} for {slot_name}", slot.ty));
            }
            return self.storage_op(helper::store, slot.class, &key, Some(&value), catch);
        }
        self.storage_op(helper::read, slot.class, &key, None, catch)
    }

    fn eval_interface_call(
        &mut self,
        method: &str,
        target: &Expr,
        raw_args: &[Expr],
        raw_response: Option<&Expr>,
        at: usize,
        catch: bool,
    ) -> Result<ScVal> {
        let f = self
            .schema
            .interfaces
            .get(method)
            .ok_or_else(|| format!("unknown interface method {method}"))?;
        let id = self.eval(target, false)?;
        let args = self.eval_all(raw_args)?;
        let response = raw_response.map(|v| self.eval(v, false)).transpose()?;
        if args.len() != f.params.len()
            || args
                .iter()
                .zip(&f.params)
                .any(|(v, (_, t))| !matches_type(self.schema, v, t))
        {
            return Err(format!("invalid arguments for {method}"));
        }
        let unit = Type::Unit;
        let ty = if f.output == Type::Void {
            &unit
        } else {
            &f.output
        };
        if let Some(v) = response {
            if !matches_type(self.schema, &v, ty) {
                return Err(format!("expected {ty} from {method}"));
            }
            let id = contract_address("mock call", &id)?;
            self.register_mock(id, &f.name, args, v, at)?;
            Ok(ScVal::Void)
        } else {
            let id = contract_address("call", &id)?;
            let mode = if catch {
                CallMode::ExpectFail
            } else {
                CallMode::Normal
            };
            let v = self.invoke(id, Some(&f.name), &args, mode)?;
            if !catch && !matches_type(self.schema, &v, ty) {
                return Err(format!("expected {ty} from interface call"));
            }
            Ok(v)
        }
    }

    fn eval_env(&mut self, name: &str, raw_args: &[Expr], at: usize, catch: bool) -> Result<ScVal> {
        use ScVal::*;
        match name {
            helper::error => return self.eval_env_error(raw_args),
            helper::fails => return self.eval_env_fails(raw_args),
            helper::collect => return self.eval_env_collect(raw_args),
            _ => (),
        }
        let args = self.eval_all(raw_args)?;
        let h = &self.h;
        let mode = if catch {
            CallMode::ExpectFail
        } else {
            CallMode::Normal
        };
        match (name, args.as_slice()) {
            (helper::same_value, [a, b]) => Ok(Bool(a == b)),
            (helper::len, [Vec(Some(v))]) => Ok(U32(v.len() as u32)),
            (helper::len, [Map(Some(v))]) => Ok(U32(v.len() as u32)),
            (helper::len, [Bytes(v)]) => Ok(U32(v.len() as u32)),
            (helper::get, [Bytes(v), U32(i)]) => v
                .get(*i as usize)
                .map(|b| U32(*b as u32))
                .ok_or("byte index out of bounds".into()),
            (helper::get, [Map(Some(m)), key]) => Ok(m
                .iter()
                .find(|e| e.key == *key)
                .map_or(Void, |e| e.val.clone())),
            (helper::get, [Vec(Some(v)), U32(i)]) => v
                .get(*i as usize)
                .cloned()
                .ok_or_else(|| "index out of range".into()),
            (helper::unordered, [Vec(Some(v))]) => {
                let mut items = v.to_vec();
                items.sort();
                vector(items)
            }
            (helper::sample_i128, [U32(seed), U32(index)]) => {
                let mut bytes = [0; 32];
                let input = ((*seed as u64) << 32) | *index as u64;
                let hash = h
                    .compute_hash_sha256(h.bytes_new_from_slice(&input.to_be_bytes()).map_err(err)?)
                    .map_err(err)?;
                h.bytes_copy_to_slice(hash, 0.into(), &mut bytes)
                    .map_err(err)?;
                Ok(I128(Int128Parts {
                    hi: i64::from_be_bytes(bytes[..8].try_into().unwrap()),
                    lo: u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
                }))
            }
            (helper::entry_bytes, [key]) => {
                let key = LedgerKey::ContractData(LedgerKeyContractData {
                    contract: ScAddress::Contract(self.current.clone()),
                    key: key.clone(),
                    durability: ContractDataDurability::Persistent,
                });
                let (entry, _) = h
                    .get_ledger_entry(&Rc::new(key))
                    .map_err(err)?
                    .ok_or("missing persistent entry")?;
                Ok(U32(entry.to_xdr(XDR_LIMITS).map_err(err)?.len() as u32))
            }
            (helper::try_call, [Symbol(method), rest @ ..]) => {
                let id = self.current.clone();
                if !self.deployed {
                    self.invoke(&id, None, &[], CallMode::Normal)?;
                    self.deployed = true;
                }
                self.invoke(
                    &id,
                    Some(&method.to_utf8_string_lossy()),
                    rest,
                    CallMode::Try,
                )
            }
            (helper::event, [Address(_), Vec(Some(_)), _]) => vector(args),
            (
                helper::auth,
                [
                    who @ Address(_),
                    id @ Address(_),
                    method @ Symbol(_),
                    values @ Vec(Some(_)),
                    children @ ..,
                ],
            ) if matches!(children, [] | [Vec(Some(_))]) => {
                let sub = match children.first() {
                    Some(v) => v.clone(),
                    None => vector(vec![])?,
                };
                vector(vec![
                    who.clone(),
                    vector(vec![id.clone(), method.clone(), values.clone(), sub])?,
                ])
            }
            (helper::address, [U32(n)]) => {
                let mut id = [0; 32];
                id[28..].copy_from_slice(&n.to_be_bytes());
                Ok(address(&contract(id)))
            }
            (helper::address, [String(s)]) => parse_address_strkey(s, false, self.protocol),
            (helper::account, [U32(n)]) => {
                let mut key = [0; 32];
                key[28..].copy_from_slice(&n.to_be_bytes());
                Ok(account(key))
            }
            (helper::muxed_address, [String(s)]) => parse_address_strkey(s, true, self.protocol),
            (helper::muxed_address, [Address(base), U64(id)]) => {
                make_muxed_address(base, *id, self.protocol)
            }
            (helper::hex, [String(s)]) => Ok(Bytes(
                hex(&s.to_utf8_string_lossy())?.try_into().map_err(err)?,
            )),
            (helper::xdr, [String(s)]) => {
                ScVal::from_xdr(hex(&s.to_utf8_string_lossy())?, XDR_LIMITS).map_err(err)
            }
            (helper::to_xdr, [v]) => Ok(Bytes(
                v.to_xdr(XDR_LIMITS).map_err(err)?.try_into().map_err(err)?,
            )),
            (helper::logs, []) => {
                let topic = symbol("log")?;
                let mut logs = std::vec::Vec::new();
                for event in h.get_diagnostic_events().map_err(err)?.0 {
                    let ContractEventBody::V0(body) = event.event.body;
                    if body.topics.as_slice() == std::slice::from_ref(&topic) {
                        let emitter = event.event.contract_id.ok_or("missing log emitter")?;
                        logs.push(vector(vec![address(&emitter), body.data])?);
                    }
                }
                vector(logs)
            }
            (helper::debug, []) => {
                h.enable_debug().map_err(err)?;
                Ok(Void)
            }
            (helper::diagnostic, [String(needle)]) => {
                let needle = needle.to_utf8_string_lossy();
                Ok(Bool(
                    h.get_diagnostic_events()
                        .map_err(err)?
                        .0
                        .iter()
                        .any(|event| event.to_string().contains(&needle)),
                ))
            }
            (helper::ttl_limits, [U32(p), U32(t), U32(max)]) => {
                h.with_mut_ledger_info(|li| {
                    li.min_persistent_entry_ttl = *p;
                    li.min_temp_entry_ttl = *t;
                    li.max_entry_ttl = *max;
                })
                .map_err(err)?;
                Ok(Void)
            }
            (helper::ttl, []) => {
                let live = h
                    .get_contract_instance_live_until_ledger(object(h, &self.current)?)
                    .map_err(err)?;
                Ok(U32(live.saturating_sub(
                    h.get_ledger_sequence().map_err(err)?.into(),
                )))
            }
            (helper::observed, [Symbol(field)]) => self.calls[self.calls_at_reset..]
                .last()
                .ok_or("no recorded invocation")?
                .observed(&field.to_utf8_string_lossy()),
            (helper::resources, [Symbol(field)]) => {
                let r = self.resources.as_ref().ok_or("no metered invocation")?;
                Ok(U32(match field.to_utf8_string_lossy().as_str() {
                    "write_entries" => r.write_entries,
                    "write_bytes" => r.write_bytes,
                    "disk_read_bytes" => r.disk_read_bytes,
                    _ => return Err("unknown resource".into()),
                }))
            }
            (helper::reset, []) => self.reset_host(),
            (helper::unlimited, []) => {
                h.set_invocation_resource_limits(None).map_err(err)?;
                Ok(Void)
            }
            (helper::ledger, [U32(seq), U64(time)]) => {
                h.with_mut_ledger_info(|li| {
                    li.sequence_number = *seq;
                    li.timestamp = *time;
                })
                .map_err(err)?;
                Ok(Void)
            }
            (helper::adversary, [id, Symbol(mode)]) => {
                let id = contract_address("env::adversary", id)?;
                self.adversary(id, &mode.to_utf8_string_lossy())?;
                Ok(Void)
            }
            (helper::auth_entries, _) => {
                let entries = args
                    .iter()
                    .map(|v| match v {
                        Bytes(b) => SorobanAuthorizationEntry::from_xdr(b.as_slice(), XDR_LIMITS)
                            .map_err(err),
                        _ => Err("expected encoded authorization entry".into()),
                    })
                    .collect::<Result<_>>()?;
                self.enforce_auth(entries)?;
                Ok(Void)
            }
            (helper::store, [Symbol(kind), key, value]) => {
                self.storage_op(name, storage_class(kind)?, key, Some(value), catch)
            }
            (helper::erase | helper::read | helper::has | helper::ttl, [Symbol(kind), key]) => {
                self.storage_op(name, storage_class(kind)?, key, None, catch)
            }
            (helper::target, [id]) => {
                let id = contract_address("env::target", id)?;
                self.current = id.clone();
                self.deployed = self.has_instance(id)?;
                Ok(Void)
            }
            (helper::wasm_hash, [String(path)]) => {
                self.upload_dependency(&path.to_utf8_string_lossy())
            }
            (helper::mock, [id, Symbol(method), Vec(Some(v)), result]) => {
                let id = contract_address("env::mock", id)?;
                self.register_mock(
                    id,
                    &method.to_utf8_string_lossy(),
                    v.to_vec(),
                    result.clone(),
                    at,
                )?;
                Ok(Void)
            }
            (helper::asset, [Bytes(b), rest @ ..]) => self.eval_env_asset_xdr(b, rest),
            (helper::asset, [String(code), String(issuer), rest @ ..]) => {
                self.eval_env_asset_credit(code, issuer, rest)
            }
            (helper::deploy, [id, String(path), rest @ ..]) => {
                let id = contract_address("env::deploy", id)?;
                self.eval_env_deploy(id, path, rest, mode, catch)
            }
            (helper::init_at, [id, rest @ ..]) => {
                let id = contract_address("env::init_at", id)?;
                self.current = id.clone();
                let val = self.invoke(id, None, rest, mode)?;
                self.deployed = if catch { self.has_instance(id)? } else { true };
                Ok(val)
            }
            (helper::invoke_at, [id, Symbol(method), rest @ ..]) => {
                let id = contract_address("env::invoke_at", id)?;
                self.invoke(id, Some(&method.to_utf8_string_lossy()), rest, mode)
            }
            (helper::init, _) => {
                let v = self.invoke(&self.current.clone(), None, &args, mode)?;
                if !catch {
                    self.deployed = true;
                }
                Ok(v)
            }
            _ => Err(format!(
                "unknown helper or invalid arguments for @env::{name}"
            )),
        }
    }

    fn eval_env_error(&mut self, raw_args: &[Expr]) -> Result<ScVal> {
        if let [arg] = raw_args {
            let id = match &arg.kind {
                ExprKind::Ident(name) => Some(name.clone()),
                ExprKind::Member {
                    base,
                    name,
                    args: None,
                } if let ExprKind::Ident(group) = &base.kind => Some(format!("{group}.{name}")),
                _ => None,
            };
            if let Some(id) = id {
                if let Some((_, code)) = self.schema.errors.resolve(&id)? {
                    return Ok(ScVal::Error(ScError::Contract(*code)));
                }
                if let Some((group, _)) = id.split_once('.')
                    && (group == "Error" || self.schema.error_groups.contains_key(group))
                {
                    return Err(format!("unknown error `{id}`"));
                }
            }
        }
        let args = self.eval_all(raw_args)?;
        match args.as_slice() {
            [ScVal::U32(n)] => Ok(ScVal::Error(ScError::Contract(*n))),
            _ => Err(format!(
                "unknown helper or invalid arguments for @env::{}",
                helper::error
            )),
        }
    }

    fn eval_env_fails(&mut self, raw_args: &[Expr]) -> Result<ScVal> {
        let [call] = raw_args else {
            return Err("fails expects one invocation".into());
        };
        let catchable = match &call.kind {
            ExprKind::NamespacedCall {
                ns: Namespace::Env,
                name,
                ..
            } => matches!(
                name.as_str(),
                helper::init
                    | helper::init_at
                    | helper::invoke_at
                    | helper::deploy
                    | helper::store
                    | helper::erase
                    | helper::read
                    | helper::has
                    | helper::ttl
            ),
            ExprKind::InterfaceCall {
                try_call: false, ..
            } => true,
            // A misspelled helper or method must not pass as a failed
            // invocation just because the host reports a missing export.
            ExprKind::Call { name, .. } => self
                .schema
                .functions
                .iter()
                .any(|f| f.public && f.name == *name),
            _ => false,
        };
        if !catchable {
            return Err("fails expects a contract or storage invocation".into());
        }
        let result = self.eval(call, true)?;
        if !matches!(result, ScVal::Error(_)) {
            return self.failed(
                ExpectationFailure::Succeeded(expr_label(call)),
                "expected a failed host invocation",
            );
        }
        Ok(result)
    }

    fn eval_env_collect(&mut self, raw_args: &[Expr]) -> Result<ScVal> {
        let [count, index, body] = raw_args else {
            return Err(format!(
                "unknown helper or invalid arguments for @env::{}",
                helper::collect
            ));
        };
        let ExprKind::Ident(index_name) = &index.kind else {
            return Err("duplicate or invalid index".into());
        };
        if reserved_var(index_name)
            || self.schema.constants.contains_key(index_name)
            || self.vars.contains_key(index_name)
        {
            return Err("duplicate or invalid index".into());
        }
        let ScVal::U32(n @ 0..=10000) = self.eval(count, false)? else {
            return Err("invalid collection size".into());
        };
        let mut items = std::vec::Vec::new();
        for i in 0..n {
            self.vars.insert(index_name.clone(), ScVal::U32(i));
            items.push(self.eval(body, false)?);
        }
        self.vars.remove(index_name);
        vector(items)
    }

    fn reset_host(&mut self) -> Result<ScVal> {
        self.verify_mocks()?;
        self.tracker = Rc::default();
        self.h = Self::observed_host(&self.tracker)?;
        self.root_hash = None;
        self.current = default_contract_id(&self.h)?;
        self.deployed = false;
        self.events.clear();
        self.auth.clear();
        self.calls_at_reset = self.calls.len();
        self.mocks.clear();
        self.resources = None;
        Ok(ScVal::Void)
    }

    fn register_mock(
        &mut self,
        id: &ContractId,
        method: &str,
        args: Vec<ScVal>,
        result: ScVal,
        at: usize,
    ) -> Result<()> {
        if !self.mocks.contains_key(id) {
            let mock = Rc::new(Mock {
                registered_at: at,
                calls: Default::default(),
                failure: self.mock_failure.clone(),
            });
            self.h
                .register_test_contract(object(&self.h, id)?, mock.clone())
                .map_err(err)?;
            self.mocks.insert(id.clone(), mock);
        }
        self.mocks[id].calls.borrow_mut().push_back(Expected {
            at,
            method: method.into(),
            args,
            result,
        });
        Ok(())
    }

    fn eval_env_asset_xdr(&self, b: &ScBytes, rest: &[ScVal]) -> Result<ScVal> {
        let asset = Asset::from_xdr(b.as_slice(), XDR_LIMITS).map_err(err)?;
        self.register_asset(b.as_slice(), asset, rest)
    }

    fn eval_env_asset_credit(
        &self,
        code: &ScString,
        issuer: &ScString,
        rest: &[ScVal],
    ) -> Result<ScVal> {
        let asset = build_credit_asset(code, issuer)?;
        let bytes = asset.to_xdr(XDR_LIMITS).map_err(err)?;
        self.register_asset(&bytes, asset, rest)
    }

    fn register_asset(&self, bytes: &[u8], asset: Asset, rest: &[ScVal]) -> Result<ScVal> {
        let flags = match rest {
            [] => None,
            [ScVal::U32(f)] => Some(*f),
            _ => return Err("expected issuer flags".into()),
        };
        let issuer = match asset {
            Asset::CreditAlphanum4(asset) => Some(asset.issuer),
            Asset::CreditAlphanum12(asset) => Some(asset.issuer),
            Asset::Native => {
                if flags.is_some() {
                    return Err("native asset does not accept issuer flags".into());
                }
                None
            }
        };
        let h = &self.h;
        if let Some(account_id) = issuer {
            let key = LedgerKey::Account(LedgerKeyAccount {
                account_id: account_id.clone(),
            });
            let account = AccountEntry {
                account_id,
                balance: 0,
                flags: flags.unwrap_or(0),
                home_domain: Default::default(),
                inflation_dest: None,
                num_sub_entries: 0,
                seq_num: SequenceNumber(0),
                thresholds: Thresholds([1; 4]),
                signers: Default::default(),
                ext: AccountEntryExt::V0,
            };
            let entry = LedgerEntry {
                data: LedgerEntryData::Account(account),
                last_modified_ledger_seq: 0,
                ext: LedgerEntryExt::V0,
            };
            h.add_ledger_entry(&Rc::new(key), &Rc::new(entry), None)
                .map_err(err)?;
        }
        let a = h
            .create_asset_contract(h.bytes_new_from_slice(bytes).map_err(err)?)
            .map_err(err)?;
        ScVal::try_from_val(h, &a.to_val()).map_err(err)
    }

    fn eval_env_deploy(
        &mut self,
        id: &ContractId,
        path: &ScString,
        rest: &[ScVal],
        mode: CallMode,
        catch: bool,
    ) -> Result<ScVal> {
        #[cfg(feature = "meter-harness")]
        if let Some(children) = self.paired_children {
            let source = path.to_utf8_string_lossy();
            let primary = self.wasm;
            if source != "self" {
                self.wasm = children
                    .get(source.as_str())
                    .copied()
                    .ok_or_else(|| format!("unbound deployment {source}"))?;
            }
            let result = self.invoke(id, None, rest, mode);
            self.wasm = primary;
            if id == &self.current {
                self.deployed = self.has_instance(id)?;
            }
            return result;
        }
        #[cfg(feature = "meter-harness")]
        if self.paired_deployment == Some(path.to_utf8_string_lossy().as_str()) {
            if id != &self.current {
                return Err("package deployment is not the selected target".into());
            }
            let result = self.invoke(id, None, rest, mode)?;
            self.deployed = !catch;
            return Ok(result);
        }
        let wasm = if path.to_utf8_string_lossy() == "self" {
            self.wasm.to_vec()
        } else {
            self.dependency(&path.to_utf8_string_lossy())?
        };
        let result = if !self.paired_meter && wasm == self.wasm {
            self.invoke(id, None, rest, mode)?
        } else {
            self.deploy_dependency(id, &wasm, rest, mode)?
        };
        if *id == self.current && !catch {
            self.deployed = true;
        }
        Ok(result)
    }
}
