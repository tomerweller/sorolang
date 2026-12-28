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

fn parse_address_strkey(s: &ScString, muxed: bool) -> Result<ScVal> {
    let text = utf8_str(s, "address StrKey")?;
    let addr = text.parse::<ScAddress>().map_err(|_| {
        if muxed {
            "invalid Stellar muxed address StrKey; expected G..., C..., M... or W..."
        } else {
            "invalid Stellar address StrKey; expected a G... account or C... contract"
        }
    })?;
    test_address(addr, muxed)
}

fn contract_address<'a>(helper_name: &str, value: &'a ScVal) -> Result<&'a ContractId> {
    match value {
        ScVal::Address(ScAddress::Contract(id)) => Ok(id),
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
        ExprKind::Index { .. } => "index".into(),
        ExprKind::Inspect { slot, .. } => format!("@inspect:{slot}"),
        ExprKind::Setup { slot, .. } => format!("@setup:{slot}"),
        _ => "expression".into(),
    }
}

pub(super) fn eval_int(lit: &IntLit) -> Result<ScVal> {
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

// Test fixtures can mix integer tags. An exact tag anywhere in the collection
// makes a lookup meaningful, regardless of the order of its entries.
fn position<'a>(key: &ScVal, items: impl Iterator<Item = &'a ScVal>) -> Result<Option<usize>> {
    let mut compatible = false;
    let mut mismatch = None;
    for (i, item) in items.enumerate() {
        if item == key {
            return Ok(Some(i));
        }
        if !compatible {
            match compatible_tags(item, key) {
                Ok(found) => compatible = found,
                Err(error) => mismatch = Some(error),
            }
        }
    }
    if !compatible && let Some(error) = mismatch {
        return Err(error);
    }
    Ok(None)
}

// Records and maps can have identical XDR but distinct `.length` semantics.
// Test collections can mix both, so keep each element's declaration until
// the test passes its value to the host or compares it.
#[derive(Clone)]
pub(super) enum Binding {
    Wire(ScVal, Type),
    Sequence(Vec<Self>),
    Map {
        record: bool,
        entries: Vec<(ScVal, Self)>,
    },
}

impl From<ScVal> for Binding {
    fn from(value: ScVal) -> Self {
        Self::Wire(value, Type::Val)
    }
}

impl Binding {
    // `some` has no wrapper in XDR. Its payload keeps the declared wire type.
    fn wire_type(mut ty: &Type) -> &Type {
        while let Type::Optional(inner) = ty {
            ty = inner;
        }
        ty
    }

    // A declared key or element type applies even to an empty collection.
    fn check_member(&self, c: &crate::ir::Contract, value: &ScVal) -> Result<()> {
        if let Self::Wire(_, Type::Map(key, _) | Type::Vector(key)) = self {
            if matches_type(c, value, key) {
                return Ok(());
            }
            let tag = Self::wire_type(key);
            let tag = match tag.name().and_then(|n| c.schemas.get(n)) {
                Some(syntax::Schema::Numeric(_)) => &Type::U32,
                _ => tag,
            };
            check_integer_tag(tag, value)?;
            return Err(format!(
                "expected {key} for collection lookup, found {}",
                format_scval(value)
            ));
        }
        Ok(())
    }

    fn present(self) -> Option<Self> {
        (!matches!(self, Self::Wire(ScVal::Void, _))).then_some(self)
    }

    pub(super) fn typed(value: ScVal, ty: &Type) -> Self {
        Self::Wire(value, Self::wire_type(ty).clone())
    }

    // A collection update has the same type requirements as a typed let.
    // Raw fixtures can mix types and keep their individual bindings.
    pub(super) fn checked(self, c: &crate::ir::Contract, ty: Option<&Type>) -> Result<Self> {
        let Some(ty) = ty else { return Ok(self) };
        let v = self.value()?;
        if !ty.valid(c) || !matches_type(c, &v, ty) {
            return Err(format!("expected {ty}, found {}", format_scval(&v)));
        }
        Ok(Self::typed(v, ty))
    }

    pub(super) fn value(self) -> Result<ScVal> {
        match self {
            Self::Wire(v, _) => Ok(v),
            Self::Sequence(items) => {
                vector(items.into_iter().map(Self::value).collect::<Result<_>>()?)
            }
            Self::Map { entries, .. } => {
                let entries = entries
                    .into_iter()
                    .map(|(key, v)| {
                        Ok(ScMapEntry {
                            key,
                            val: v.value()?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                Ok(ScVal::Map(Some(entries.try_into().map_err(err)?)))
            }
        }
    }

    // Open just the outer collection. Preserve the order and keys of raw XDR.
    fn unpack(self, c: &crate::ir::Contract) -> Self {
        match self {
            Self::Wire(ScVal::Map(Some(m)), ty) => {
                let fields = ty.name().and_then(|n| c.records.get(n));
                let entries =
                    m.0.into_iter()
                        .map(|e| {
                            let t = ty
                                .entries()
                                .map(|(_, v)| v)
                                .or_else(|| named_field(fields?, &e.key));
                            (e.key, Self::typed(e.val, t.unwrap_or(&Type::Val)))
                        })
                        .collect();
                Self::Map {
                    record: fields.is_some(),
                    entries,
                }
            }
            Self::Wire(ScVal::Vec(Some(v)), ty) => {
                let (offset, fields) = sequence_fields(c, &ty, &v).unwrap_or_default();
                Self::Sequence(
                    v.0.into_iter()
                        .enumerate()
                        .map(|(i, item)| {
                            let t = ty.item().or_else(|| fields.get(i.checked_sub(offset)?));
                            Self::typed(item, t.unwrap_or(&Type::Val))
                        })
                        .collect(),
                )
            }
            v => v,
        }
    }
}

impl Test<'_> {
    fn storage_op(
        &mut self,
        op: &str,
        class: StorageClass,
        key: &ScVal,
        value: Option<&ScVal>,
        mode: CallMode,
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
        self.finish_invocation(&format!("@env::{op}"), result, mode)
    }

    pub fn eval(&mut self, e: &Expr) -> Result<ScVal> {
        self.binding(e)?.value()
    }

    pub(super) fn binding(&mut self, e: &Expr) -> Result<Binding> {
        self.eval_with_mode(e, CallMode::Normal)
    }

    fn collection(&mut self, e: &Expr) -> Result<(Binding, Option<Type>)> {
        let value = self.binding(e)?;
        let declared = match &value {
            Binding::Wire(_, ty @ (Type::Vector(_) | Type::Map(..))) => Some(ty.clone()),
            _ => None,
        };
        Ok((value.unpack(self.schema), declared))
    }

    fn eval_with_mode(&mut self, e: &Expr, mode: CallMode) -> Result<Binding> {
        // On failure retain the innermost expression. Successful evaluations
        // restore the caller's site, including the enclosing assertion.
        let caller = self.site;
        self.site = e.at;
        let result = self.eval_expr(e, mode);
        if result.is_ok() {
            self.site = caller;
        }
        result
    }

    fn eval_all(&mut self, exprs: &[Expr]) -> Result<Vec<ScVal>> {
        exprs.iter().map(|a| self.eval(a)).collect()
    }

    fn eval_expr(&mut self, e: &Expr, mode: CallMode) -> Result<Binding> {
        use ScVal::*;
        match &e.kind {
            ExprKind::Bool(b) => Ok(Bool(*b).into()),
            ExprKind::Int(lit) => eval_int(lit).map(Into::into),
            ExprKind::Str(s) => Ok(String(ScString(s.as_str().try_into().map_err(err)?)).into()),
            ExprKind::Symbol(s) => symbol(s).map(Into::into),
            ExprKind::Ident(name) => self.eval_ident(name),
            ExprKind::Unary { op, operand } => self.eval_unary(*op, operand).map(Into::into),
            ExprKind::Binary {
                op: BinaryOp::Concat,
                left,
                right,
            } => self.concat(left, right),
            ExprKind::Binary { op, left, right } => {
                self.eval_binary(*op, left, right).map(Into::into)
            }
            ExprKind::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let Bool(cond) = self.eval(cond)? else {
                    return Err("expected bool".into());
                };
                self.binding(if cond { then_expr } else { else_expr })
            }
            ExprKind::Default { value, fallback } => self
                .eval_optional(value)?
                .map_or_else(|| self.binding(fallback), Ok),
            ExprKind::Demand { value, error } => self
                .eval_optional(value)?
                .ok_or_else(|| format!("required value missing: {error}")),
            ExprKind::Tuple(items) | ExprKind::Vec { items, .. } => items
                .iter()
                .map(|e| self.binding(e))
                .collect::<Result<_>>()
                .map(Binding::Sequence),
            ExprKind::Map { entries, .. } => self.eval_map(entries),
            ExprKind::Index { base, indices } => Ok(self
                .eval_index(base, indices)?
                .unwrap_or_else(|| Void.into())),
            ExprKind::Member { base, name, args } => self.eval_member(base, name, args.as_deref()),
            ExprKind::Call { name, args, .. } => self.eval_call(name, args, mode),
            ExprKind::NamespacedCall {
                ns: Namespace::Env,
                name,
                args,
            } => self.eval_env(name, args, e.at, mode),
            ExprKind::Setup {
                slot,
                indices,
                value,
            } => self
                .eval_storage_slot(slot, indices, Some(value))
                .map(Into::into),
            ExprKind::Inspect { slot, indices } => {
                let value = self.eval_storage_slot(slot, indices, None)?;
                Ok(Binding::typed(value, &self.schema.storage[slot].ty))
            }
            ExprKind::InterfaceCall {
                try_call: false,
                method,
                target,
                args,
            } => {
                let value = self.eval_interface_call(method, target, args, None, e.at, mode)?;
                Ok(Binding::typed(
                    value,
                    &self.schema.interfaces[method].output,
                ))
            }
            ExprKind::MockCall {
                method,
                target,
                args,
                response,
            } => self
                .eval_interface_call(method, target, args, Some(response), e.at, mode)
                .map(Into::into),
            ExprKind::MockAuth => {
                self.mock_auth()?;
                Ok(Void.into())
            }
            ExprKind::DenyAuth => {
                self.enforce_auth(vec![])?;
                Ok(Void.into())
            }
            _ => Err(format!("unsupported in tests: {}", expr_label(e))),
        }
    }

    fn eval_ident(&self, name: &str) -> Result<Binding> {
        match name {
            "events" => vector(self.events.clone()),
            "auths" => auths(&self.auth),
            "unit" => Ok(ScVal::Void),
            "self" => Ok(address(&self.current)),
            _ => {
                if let Some(lit) = self.schema.constants.get(name) {
                    return eval_int(lit).map(Binding::from);
                }
                return self
                    .vars
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown test expression {name}"));
            }
        }
        .map(Binding::from)
    }

    fn eval_unary(&mut self, op: UnaryOp, operand: &Expr) -> Result<ScVal> {
        use ScVal::*;
        let value = self.eval(operand)?;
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
            let Bool(lhs) = self.eval(left)? else {
                return Err("expected bool".into());
            };
            if lhs == (op == BinaryOp::Or) {
                return Ok(Bool(lhs));
            }
            let Bool(rhs) = self.eval(right)? else {
                return Err("expected bool".into());
            };
            return Ok(Bool(rhs));
        }
        let a = self.eval(left)?;
        let b = self.binding(right)?;
        if op == BinaryOp::In {
            b.check_member(self.schema, &a)?;
        }
        let b = b.value()?;
        match op {
            BinaryOp::Eq => Ok(Bool(compare(&a, &b)?.is_eq())),
            BinaryOp::Ne => Ok(Bool(!compare(&a, &b)?.is_eq())),
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
                if a.discriminant() == b.discriminant() =>
            {
                let order = compare(&a, &b)?;
                Ok(Bool(match op {
                    BinaryOp::Gt => order.is_gt(),
                    BinaryOp::Lt => order.is_lt(),
                    BinaryOp::Ge => order.is_ge(),
                    _ => order.is_le(),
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
            BinaryOp::In => {
                let found = match &b {
                    Vec(Some(items)) => position(&a, items.iter())?,
                    Map(Some(items)) => position(&a, items.iter().map(|row| &row.key))?,
                    _ => return Err("unknown test expression in:".into()),
                };
                Ok(Bool(found.is_some()))
            }
            _ => Err(format!("unknown test expression {}", op.token())),
        }
    }

    fn concat(&mut self, left: &Expr, right: &Expr) -> Result<Binding> {
        use Binding::*;
        let (left, a) = self.collection(left)?;
        let (right, b) = self.collection(right)?;
        match (left, right) {
            (Sequence(mut x), Sequence(y)) => {
                if let (Some(a), Some(b)) = (&a, &b)
                    && a != b
                {
                    return Err(format!("cannot concatenate {a} and {b}"));
                }
                x.extend(y);
                Sequence(x).checked(self.schema, a.or(b).as_ref())
            }
            (Wire(ScVal::Bytes(x), _), Wire(ScVal::Bytes(y), _)) => Ok(ScVal::Bytes(ScBytes(
                [x.as_slice(), y.as_slice()]
                    .concat()
                    .try_into()
                    .map_err(err)?,
            ))
            .into()),
            _ => Err("unknown test expression ++".into()),
        }
    }

    fn eval_index(&mut self, base: &Expr, indices: &[Expr]) -> Result<Option<Binding>> {
        use Binding::*;
        let collection = self.binding(base)?;
        let [index] = indices else {
            return Err("expected one index".into());
        };
        let key = self.eval(index)?;
        if matches!(collection, Wire(ScVal::Map(_), _)) {
            collection.check_member(self.schema, &key)?;
        }
        Ok(match (collection.unpack(self.schema), key) {
            // A map can hold a void value. Its presence comes from the key.
            (Map { mut entries, .. }, key) => {
                position(&key, entries.iter().map(|(k, _)| k))?.map(|i| entries.swap_remove(i).1)
            }
            (Sequence(v), ScVal::U32(i)) => v
                .into_iter()
                .nth(i as usize)
                .ok_or("index out of range")?
                .present(),
            (Wire(ScVal::Bytes(v), _), ScVal::U32(i)) => {
                let byte = v.get(i as usize).ok_or("byte index out of bounds")?;
                Some(ScVal::U32(*byte as u32).into())
            }
            _ => return Err("invalid collection index".into()),
        })
    }

    fn eval_optional(&mut self, source: &Expr) -> Result<Option<Binding>> {
        if let ExprKind::Index { base, indices } = &source.kind {
            self.eval_index(base, indices)
        } else {
            Ok(self.binding(source)?.present())
        }
    }

    fn eval_map(&mut self, pairs: &[(Expr, Expr)]) -> Result<Binding> {
        let mut rows = BTreeMap::new();
        for (k, v) in pairs {
            rows.insert(self.eval(k)?, self.binding(v)?);
        }
        Ok(Binding::Map {
            record: false,
            entries: rows.into_iter().collect(),
        })
    }

    fn eval_member(&mut self, base: &Expr, name: &str, args: Option<&[Expr]>) -> Result<Binding> {
        use Binding::*;
        use ScVal::{Bytes, U32};
        if let ExprKind::Ident(ty) = &base.kind
            && !self.vars.contains_key(ty)
        {
            let payload = args.unwrap_or(&[]);
            if let Some(syntax::Schema::Numeric(variants)) = self.schema.schemas.get(ty)
                && payload.is_empty()
                && let Some((_, n)) = variants.iter().find(|(tag, _)| tag == name)
            {
                return Ok(U32(*n).into());
            }
            let fields = match self.schema.schemas.get(ty) {
                Some(syntax::Schema::Union(cases)) => cases
                    .iter()
                    .find(|(tag, _)| tag == name)
                    .map(|(_, ts)| ts.as_slice()),
                _ => self
                    .schema
                    .enums
                    .get(ty)
                    .filter(|tags| tags.iter().any(|tag| tag == name))
                    .map(|_| &[][..]),
            };
            if let Some(fields) = fields {
                let mut values =
                    self.eval_positional(format_args!("{ty}.{name}"), fields, payload)?;
                values.insert(0, symbol(name)?);
                return Ok(Binding::typed(vector(values)?, &Type::Named(ty.clone())));
            }
        }
        let (mut target, ty) = self.collection(base)?;
        match (name, &mut target, args) {
            ("append", Sequence(items), Some([item])) => items.push(self.binding(item)?),
            ("with", collection, Some([key, item])) => {
                let key = self.eval(key)?;
                let item = self.binding(item)?;
                match (collection, key) {
                    (Sequence(items), U32(i)) => {
                        *items
                            .get_mut(i as usize)
                            .ok_or("vector index out of bounds")? = item
                    }
                    (Wire(Bytes(bytes), _), U32(i)) => {
                        let U32(n) = item.value()? else {
                            return Err("expected byte".into());
                        };
                        let mut items = bytes.to_vec();
                        *items
                            .get_mut(i as usize)
                            .ok_or("byte index out of bounds")? = u8::try_from(n).map_err(err)?;
                        *bytes = ScBytes(items.try_into().map_err(err)?);
                    }
                    (Map { entries, .. }, key) => {
                        match entries.binary_search_by(|(k, _)| k.cmp(&key)) {
                            Ok(i) => entries[i].1 = item,
                            Err(i) => entries.insert(i, (key, item)),
                        }
                    }
                    _ => return Err("invalid collection index".into()),
                }
            }
            (_, _, Some(_)) => return Err(format!("unknown test expression .{name}()")),
            ("length", Sequence(items), _) => return Ok(U32(items.len() as u32).into()),
            (
                "length",
                Map {
                    record: false,
                    entries,
                },
                _,
            ) => return Ok(U32(entries.len() as u32).into()),
            ("length", Wire(Bytes(v), _), _) => return Ok(U32(v.len() as u32).into()),
            (_, Map { entries, .. }, _) => {
                let k = symbol(name)?;
                let i = entries
                    .iter()
                    .position(|(key, _)| *key == k)
                    .ok_or_else(|| format!("missing field .{name}"))?;
                return Ok(entries.swap_remove(i).1);
            }
            _ => return Err(format!("unknown test expression .{name}")),
        }
        target.checked(self.schema, ty.as_ref())
    }

    fn eval_call(&mut self, name: &str, raw_args: &[Expr], mode: CallMode) -> Result<Binding> {
        if let Some(event) = self.schema.events.get(name) {
            return self.eval_event(name, event, raw_args).map(Binding::from);
        }
        if let Some(fields) = self.schema.records.get(name) {
            let value = self.eval_record(name, fields, raw_args)?;
            return Ok(Binding::typed(value, &Type::Named(name.into())));
        }
        if let Some(syntax::Schema::Tuple(fields)) = self.schema.schemas.get(name) {
            let values = self.eval_positional(name, fields, raw_args)?;
            return Ok(Binding::typed(vector(values)?, &Type::Named(name.into())));
        }
        let args = self.eval_all(raw_args)?;
        self.call_current(name, &args, mode)
    }

    fn call_current(&mut self, name: &str, args: &[ScVal], mode: CallMode) -> Result<Binding> {
        let id = self.current.clone();
        if !self.deployed {
            self.invoke(&id, None, &[], CallMode::Normal)?;
            self.deployed = true;
        }
        self.call_at(&id, name, args, mode)
    }

    fn call_at(
        &mut self,
        id: &ContractId,
        name: &str,
        args: &[ScVal],
        mode: CallMode,
    ) -> Result<Binding> {
        // Look up the receiver before an upgrade. The meter may omit a fixture
        // call or observe its callback instead of the invoked contract.
        let output = self
            .schema
            .functions
            .iter()
            .find(|f| f.public && f.name == name)
            .map_or(&Type::Val, |f| Binding::wire_type(&f.output));
        let typed = matches!(
            output,
            Type::Named(_) | Type::Vector(_) | Type::Map(..) | Type::Tuple(_)
        ) && self.runs_root(id)?;
        let value = self.invoke(id, Some(name), args, mode)?;
        if typed && !matches!(value, ScVal::Error(_)) {
            Ok(Binding::typed(value, output))
        } else {
            Ok(value.into())
        }
    }

    fn runs_root(&self, id: &ContractId) -> Result<bool> {
        // Inspect stored entries directly: get_ledger_entry may restore expired state.
        let key = instance_key(id);
        let entries = self.h.get_stored_entries().map_err(err)?;
        let Some((_, Some((entry, _)))) = entries.into_iter().find(|(k, _)| *k == key) else {
            return Ok(false);
        };
        let LedgerEntryData::ContractData(ContractDataEntry {
            val: ScVal::ContractInstance(instance),
            ..
        }) = &entry.data
        else {
            return Ok(false);
        };
        let root = self
            .root_hash
            .clone()
            .unwrap_or_else(|| Hash(Sha256::digest(self.wasm).into()));
        Ok(instance.executable == ContractExecutable::Wasm(root))
    }

    fn eval_field(
        &mut self,
        field: impl std::fmt::Display,
        ty: &Type,
        arg: &Expr,
    ) -> Result<ScVal> {
        let value = self.eval(arg)?;
        if !matches_type(self.schema, &value, ty) {
            self.site = arg.at;
            return Err(format!(
                "expected {ty} for {field}, found {}",
                format_scval(&value)
            ));
        }
        Ok(value)
    }

    fn eval_positional(
        &mut self,
        name: impl std::fmt::Display,
        fields: &[Type],
        args: &[Expr],
    ) -> Result<Vec<ScVal>> {
        if fields.len() != args.len() {
            return Err(format!("wrong field count for {name}"));
        }
        fields
            .iter()
            .zip(args)
            .enumerate()
            .map(|(i, (ty, arg))| self.eval_field(format_args!("{name}.{i}"), ty, arg))
            .collect()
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
            let value = self.eval_field(format_args!("{name}.{field}"), ty, arg)?;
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
        for ((field, ty), arg) in fields.iter().zip(raw_args) {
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
                val: self.eval_field(format_args!("{name}.{field}"), ty, value)?,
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
    ) -> Result<ScVal> {
        let slot = self
            .schema
            .storage
            .get(slot_name)
            .ok_or_else(|| format!("unknown storage {slot_name}"))?;
        let indices = self.eval_all(raw_indices)?;
        let value = raw_value.map(|v| self.eval(v)).transpose()?;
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
            return self.storage_op(
                helper::store,
                slot.class,
                &key,
                Some(&value),
                CallMode::Normal,
            );
        }
        self.storage_op(helper::read, slot.class, &key, None, CallMode::Normal)
    }

    fn eval_interface_call(
        &mut self,
        method: &str,
        target: &Expr,
        raw_args: &[Expr],
        raw_response: Option<&Expr>,
        at: usize,
        mode: CallMode,
    ) -> Result<ScVal> {
        let f = self
            .schema
            .interfaces
            .get(method)
            .ok_or_else(|| format!("unknown interface method {method}"))?;
        let id = self.eval(target)?;
        let args = self.eval_all(raw_args)?;
        let response = raw_response.map(|v| self.eval(v)).transpose()?;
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
            let v = self.invoke(id, Some(&f.name), &args, mode)?;
            if mode == CallMode::Normal && !matches_type(self.schema, &v, ty) {
                return Err(format!("expected {ty} from interface call"));
            }
            Ok(v)
        }
    }

    fn eval_env(
        &mut self,
        name: &str,
        raw_args: &[Expr],
        at: usize,
        mode: CallMode,
    ) -> Result<Binding> {
        use ScVal::*;
        match name {
            helper::error => return self.eval_env_error(raw_args).map(Into::into),
            helper::fails => return self.eval_env_fails(raw_args).map(Into::into),
            helper::collect => return self.eval_env_collect(raw_args),
            helper::unordered if let [arg] = raw_args => {
                let (Binding::Sequence(items), ty) = self.collection(arg)? else {
                    return Err("expected vector for unordered".into());
                };
                let mut keyed = items
                    .into_iter()
                    .map(|v| Ok((v.clone().value()?, v)))
                    .collect::<Result<std::vec::Vec<_>>>()?;
                keyed.sort_by(|a, b| a.0.cmp(&b.0));
                return Binding::Sequence(keyed.into_iter().map(|(_, v)| v).collect())
                    .checked(self.schema, ty.as_ref());
            }
            _ => (),
        }
        let args = self.eval_all(raw_args)?;
        let h = &self.h;
        match (name, args.as_slice()) {
            (helper::same_value, [a, b]) => Ok(Bool(a == b)),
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
                return self.call_current(&method.to_utf8_string_lossy(), rest, CallMode::Try);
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
            (helper::address, [U32(n)]) => Ok(address(&fixture_contract(*n))),
            (helper::address, [String(s)]) => parse_address_strkey(s, false),
            (helper::account, [U32(n)]) => Ok(ScVal::Address(fixture_account(*n))),
            (helper::muxed_address, [String(s)]) => parse_address_strkey(s, true),
            (helper::muxed_address, [Address(base), U64(id)]) => make_muxed_address(base, *id),
            (helper::hex | helper::xdr, [String(s)]) => {
                let bytes = hex::decode(s.0.as_slice()).map_err(|_| "invalid hex")?;
                if name == helper::hex {
                    Ok(Bytes(bytes.try_into().map_err(err)?))
                } else {
                    ScVal::from_xdr(bytes, XDR_LIMITS).map_err(err)
                }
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
                let result = h
                    .get_contract_instance_live_until_ledger(object(h, &self.current)?)
                    .and_then(|live| {
                        Ok(live.saturating_sub(h.get_ledger_sequence()?.into()).into())
                    });
                self.finish_invocation("@env::ttl", result, mode)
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
                self.storage_op(name, storage_class(kind)?, key, Some(value), mode)
            }
            (helper::erase | helper::read | helper::has | helper::ttl, [Symbol(kind), key]) => {
                self.storage_op(name, storage_class(kind)?, key, None, mode)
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
                self.eval_env_deploy(id, path, rest, mode)
            }
            (helper::init_at, [id, rest @ ..]) => {
                let id = contract_address("env::init_at", id)?;
                self.current = id.clone();
                let val = self.invoke(id, None, rest, mode)?;
                self.deployed = mode == CallMode::Normal || self.has_instance(id)?;
                Ok(val)
            }
            (helper::invoke_at, [id, Symbol(method), rest @ ..]) => {
                let id = contract_address("env::invoke_at", id)?;
                return self.call_at(id, &method.to_utf8_string_lossy(), rest, mode);
            }
            (helper::init, _) => {
                let v = self.invoke(&self.current.clone(), None, &args, mode)?;
                if mode == CallMode::Normal {
                    self.deployed = true;
                }
                Ok(v)
            }
            _ => Err(format!(
                "unknown helper or invalid arguments for @env::{name}"
            )),
        }
        .map(Into::into)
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
        let result = self.eval_with_mode(call, CallMode::ExpectFail)?.value()?;
        if !matches!(result, ScVal::Error(_)) {
            return self.failed(
                ExpectationFailure::Succeeded(expr_label(call)),
                "expected a failed host invocation",
            );
        }
        Ok(result)
    }

    fn eval_env_collect(&mut self, raw_args: &[Expr]) -> Result<Binding> {
        let [count, index, body] = raw_args else {
            return Err(format!(
                "unknown helper or invalid arguments for @env::{}",
                helper::collect
            ));
        };
        let ExprKind::Ident(index_name) = &index.kind else {
            return Err("duplicate or invalid index".into());
        };
        if syntax::TestCase::reserved(index_name)
            || self.schema.constants.contains_key(index_name)
            || self.vars.contains_key(index_name)
        {
            return Err("duplicate or invalid index".into());
        }
        let ScVal::U32(n @ 0..=10000) = self.eval(count)? else {
            return Err("invalid collection size".into());
        };
        let mut items = std::vec::Vec::new();
        for i in 0..n {
            self.vars.insert(index_name.clone(), ScVal::U32(i).into());
            items.push(self.binding(body)?);
        }
        self.vars.remove(index_name);
        Ok(Binding::Sequence(items))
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
    ) -> Result<ScVal> {
        let source = path.to_utf8_string_lossy();
        #[cfg(feature = "meter-harness")]
        if self.paired_deployment == Some(source.as_str()) {
            if id != &self.current {
                return Err("package deployment is not the selected target".into());
            }
            let result = self.invoke(id, None, rest, mode)?;
            self.deployed = mode == CallMode::Normal || self.has_instance(id)?;
            return Ok(result);
        }
        let dependency = (source != "self")
            .then(|| self.dependency(&source))
            .transpose()?;
        let wasm = dependency.as_deref().unwrap_or(self.wasm);
        let result = if !self.paired_meter && wasm == self.wasm {
            self.invoke(id, None, rest, mode)?
        } else {
            self.deploy_dependency(id, wasm, rest, mode)?
        };
        if *id == self.current {
            self.deployed = mode == CallMode::Normal || self.has_instance(id)?;
        }
        Ok(result)
    }
}
