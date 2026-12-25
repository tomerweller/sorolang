use super::*;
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
            "+" => x.checked_add(y),
            "-" => x.checked_sub(y),
            "*" => x.checked_mul(y),
            "%" if y != 0 => Some(x.wrapping_rem(y)),
            "%" => None,
            _ => x.checked_div(y),
        }
        .ok_or("overflow or division by zero")
    }};
}
impl Test<'_> {
    fn storage_result(
        &mut self,
        op: &str,
        catch: bool,
        result: std::result::Result<Val, HostError>,
    ) -> Result<ScVal> {
        let value = match result {
            Err(e) if catch => e.error.into(),
            Ok(_) if catch => {
                return self.failed(
                    ExpectationFailure::Succeeded(op.into()),
                    "storage operation succeeded",
                );
            }
            Err(e) => return self.failed(ExpectationFailure::Rejected(op.into(), e.error), err(e)),
            Ok(v) => v,
        };
        ScVal::try_from_val(&self.h, &value).map_err(err)
    }

    pub(super) fn eval(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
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

    fn eval_expr(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
        use ScVal::*;
        let op = match e.op.as_str() {
            "events" | "auths" => e.op.as_str(),
            _ => self.schema.constants.get(&e.op).unwrap_or(&e.op).as_str(),
        };
        if op == helper::error
            && let [name] = e.args.as_slice()
        {
            let id = match name.args.as_slice() {
                [] => Some(name.op.clone()),
                [base] if base.args.is_empty() && name.op.starts_with('.') => {
                    Some(format!("{}{}", base.op, name.op))
                }
                _ => None,
            };
            if let Some(id) = id {
                if let Some((_, code)) = self.schema.errors.resolve(&id)? {
                    return Ok(Error(ScError::Contract(*code)));
                }
                if let Some((group, _)) = id.split_once('.')
                    && (group == "Error" || self.schema.error_groups.contains_key(group))
                {
                    return Err(format!("unknown error `{id}`"));
                }
            }
        }
        if let Some(name) = op.strip_prefix('@') {
            if let Some(event) = self.schema.events.get(name) {
                if event.fields.len() != e.args.len() {
                    return Err(format!("wrong field count for event {name}"));
                }
                let mut topics = event
                    .prefix
                    .iter()
                    .map(|p| symbol(p))
                    .collect::<Result<std::vec::Vec<_>>>()?;
                let mut data = std::vec::Vec::new();
                for (i, ((field, ty), arg)) in event.fields.iter().zip(&e.args).enumerate() {
                    let value = self.eval(arg, false)?;
                    if !matches_type(self.schema, &value, &ty.as_str().into()) {
                        return Err(format!(
                            "expected {} for {name}.{field}",
                            crate::ir::source_name(ty)
                        ));
                    }
                    if i < event.topics {
                        topics.push(value)
                    } else {
                        data.push(value)
                    }
                }
                let data = match event.format {
                    syntax::EventFormat::Single => data.pop().unwrap_or(Void),
                    syntax::EventFormat::Vec => vector(data)?,
                    syntax::EventFormat::Map => {
                        let mut entries = std::vec::Vec::new();
                        for ((key, _), val) in event.fields[event.topics..].iter().zip(data) {
                            if val != Void {
                                entries.push(ScMapEntry {
                                    key: symbol(key)?,
                                    val,
                                })
                            }
                        }
                        entries.sort_by(|x, y| x.key.cmp(&y.key));
                        Map(Some(entries.try_into().map_err(err)?))
                    }
                };
                return vector(vec![address(&self.current), vector(topics)?, data]);
            }
            if let Some(fields) = self.schema.records.get(name) {
                if fields.len() != e.args.len() {
                    return Err(format!("wrong field count for {name}"));
                }
                let mut entries = std::vec::Vec::new();
                for ((field, _), arg) in fields.iter().zip(&e.args) {
                    if arg.op.strip_prefix(':') != Some(field) {
                        return Err(format!("expected field {field}"));
                    }
                    entries.push(ScMapEntry {
                        key: symbol(field)?,
                        val: self.eval(&arg.args[0], false)?,
                    });
                }
                entries.sort_by(|a, b| a.key.cmp(&b.key));
                return Ok(Map(Some(entries.try_into().map_err(err)?)));
            }
            if let Some(syntax::Schema::Tuple(fields)) = self.schema.schemas.get(name) {
                if fields.len() != e.args.len() {
                    return Err(format!("wrong field count for {name}"));
                }
                let values = e
                    .args
                    .iter()
                    .map(|arg| self.eval(arg, false))
                    .collect::<Result<std::vec::Vec<_>>>()?;
                return vector(values);
            }
        }
        if let Some(case) = op.strip_prefix('.')
            && let Some((base, payload)) = e.args.split_first()
        {
            let case = case.trim_end_matches("()");
            let ty = &base.op;
            if let Some(syntax::Schema::Numeric(variants)) = self.schema.schemas.get(ty)
                && payload.is_empty()
                && let Some((_, n)) = variants.iter().find(|(tag, _)| tag == case)
            {
                return Ok(U32(*n));
            }
            let arity = match self.schema.schemas.get(ty) {
                Some(syntax::Schema::Union(cases)) => cases
                    .iter()
                    .find(|(tag, _)| tag == case)
                    .map(|(_, ts)| ts.len()),
                _ => self
                    .schema
                    .enums
                    .get(ty)
                    .filter(|tags| tags.iter().any(|tag| tag == case))
                    .map(|_| 0),
            };
            if let Some(n) = arity {
                if n != payload.len() {
                    return Err(format!("wrong payload for {case}"));
                }
                let mut values = vec![symbol(case)?];
                for value in payload {
                    values.push(self.eval(value, false)?);
                }
                return vector(values);
            }
        }
        if op == "if:" {
            let Bool(cond) = self.eval(&e.args[0], false)? else {
                return Err("expected bool".into());
            };
            return self.eval(&e.args[if cond { 1 } else { 2 }], false);
        }
        if op == helper::fails {
            let [call] = &e.args[..] else {
                return Err("fails expects one invocation".into());
            };
            let target = call.op.as_str();
            let catchable = match target {
                helper::init
                | helper::init_at
                | helper::invoke_at
                | helper::deploy
                | helper::store
                | helper::erase
                | helper::read
                | helper::has
                | helper::ttl => true,
                _ if target.starts_with("call:") => true,
                // A misspelled helper or method must not pass as a failed
                // invocation just because the host reports a missing export.
                _ if let Some(name) = target.strip_prefix('@') => self
                    .schema
                    .functions
                    .iter()
                    .any(|f| f.public && f.name == name),
                _ => false,
            };
            if !catchable {
                return Err("fails expects a contract or storage invocation".into());
            }
            let result = self.eval(call, true)?;
            if !matches!(result, Error(_)) {
                return self.failed(
                    ExpectationFailure::Succeeded(target.into()),
                    "expected a failed host invocation",
                );
            }
            return Ok(result);
        }
        if op == helper::collect
            && let [count, index, body] = &e.args[..]
        {
            if !index.args.is_empty()
                || reserved_var(&index.op)
                || self.schema.constants.contains_key(&index.op)
                || self.vars.contains_key(&index.op)
            {
                return Err("duplicate or invalid index".into());
            }
            let U32(n @ 0..=10000) = self.eval(count, false)? else {
                return Err("invalid collection size".into());
            };
            let mut items = std::vec::Vec::new();
            for i in 0..n {
                self.vars.insert(index.op.clone(), U32(i));
                items.push(self.eval(body, false)?);
            }
            self.vars.remove(&index.op);
            return vector(items);
        }
        if matches!(op, "&&" | "||") {
            let Bool(left) = self.eval(&e.args[0], false)? else {
                return Err("expected bool".into());
            };
            if left == (op == "||") {
                return Ok(Bool(left));
            }
            let Bool(right) = self.eval(&e.args[1], false)? else {
                return Err("expected bool".into());
            };
            return Ok(Bool(right));
        }
        if op == "default:" || op.starts_with("demand:") {
            let source = &e.args[0];
            let found = if source.op == helper::get && source.args.len() == 2 {
                let collection = self.eval(&source.args[0], false)?;
                let key = self.eval(&source.args[1], false)?;
                match (collection, key) {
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
                }
            } else {
                let value = self.eval(source, false)?;
                (value != Void).then_some(value)
            };
            return match found {
                Some(value) => Ok(value),
                None if op == "default:" => self.eval(&e.args[1], false),
                None => Err(format!("required value missing: {}", &op[7..])),
            };
        }
        let mut args = e
            .args
            .iter()
            .map(|a| self.eval(a, false))
            .collect::<Result<std::vec::Vec<_>>>()?;
        let mut op = op;
        if let Some(name) = op
            .strip_prefix("@setup:")
            .or_else(|| op.strip_prefix("@inspect:"))
        {
            let slot = self
                .schema
                .storage
                .get(name)
                .ok_or_else(|| format!("unknown storage {name}"))?;
            let value = if op.starts_with("@setup:") {
                args.pop()
            } else {
                None
            };
            if args.len() != slot.indices.len()
                || args
                    .iter()
                    .zip(&slot.indices)
                    .any(|(v, t)| !matches_type(self.schema, v, &t.as_str().into()))
            {
                return Err(format!("invalid indices for {name}"));
            }
            let key = verification::observe::storage_key(slot, args)?;
            args = vec![
                symbol(["Temporary", "Persistent", "Instance"][slot.class as usize])?,
                key,
            ];
            op = helper::read;
            if let Some(value) = value {
                if !matches_type(self.schema, &value, &slot.ty.as_str().into()) {
                    return Err(format!(
                        "expected {} for {name}",
                        crate::ir::source_name(&slot.ty)
                    ));
                }
                args.push(value);
                op = helper::store;
            }
        }
        let mut result_type = None;
        if let Some(name) = op
            .strip_prefix("@mock:call:")
            .or_else(|| op.strip_prefix("call:"))
        {
            let f = self
                .schema
                .interfaces
                .get(name)
                .ok_or_else(|| format!("unknown interface method {name}"))?;
            let id = args.remove(0);
            let response = if op.starts_with("@mock:") {
                args.pop()
            } else {
                None
            };
            if args.len() != f.params.len()
                || args
                    .iter()
                    .zip(&f.params)
                    .any(|(v, (_, t))| !matches_type(self.schema, v, &t.as_str().into()))
            {
                return Err(format!("invalid arguments for {name}"));
            }
            let ty = if f.output == "void" {
                "Unit"
            } else {
                &f.output
            };
            if let Some(v) = response {
                if !matches_type(self.schema, &v, &ty.into()) {
                    return Err(format!(
                        "expected {} from {name}",
                        crate::ir::source_name(ty)
                    ));
                }
                args = vec![id, symbol(&f.name)?, vector(args)?, v];
                op = helper::mock;
            } else {
                args.splice(..0, [id, symbol(&f.name)?]);
                op = helper::invoke_at;
                result_type = Some(ty);
            }
        }
        let h = &self.h;
        let mode = if catch {
            CallMode::ExpectFail
        } else {
            CallMode::Normal
        };
        match (op, args.as_slice()) {
            ("in:", [item, Vec(Some(items))]) => Ok(Bool(items.iter().any(|x| x == item))),
            ("in:", [key, Map(Some(items))]) => Ok(Bool(items.iter().any(|row| row.key == *key))),
            ("++", [Vec(Some(a)), Vec(Some(b))]) => {
                vector(a.iter().chain(b.iter()).cloned().collect())
            }
            ("++", [Bytes(a), Bytes(b)]) => Ok(Bytes(ScBytes(
                [a.as_slice(), b.as_slice()]
                    .concat()
                    .try_into()
                    .map_err(err)?,
            ))),
            (".append()", [Vec(Some(v)), item]) => {
                let mut items = v.to_vec();
                items.push(item.clone());
                vector(items)
            }
            (".with()", [Vec(Some(v)), U32(i), item]) => {
                let mut items = v.to_vec();
                *items
                    .get_mut(*i as usize)
                    .ok_or("vector index out of bounds")? = item.clone();
                vector(items)
            }
            (".with()", [Bytes(v), U32(i), U32(item)]) => {
                let mut items = v.to_vec();
                *items
                    .get_mut(*i as usize)
                    .ok_or("byte index out of bounds")? = u8::try_from(*item).map_err(err)?;
                Ok(Bytes(ScBytes(items.try_into().map_err(err)?)))
            }
            (".with()", [Map(Some(v)), key, item]) => {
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
            ("==", [a, b]) => Ok(Bool(equal(a, b)?)),
            ("!=", [a, b]) => Ok(Bool(!equal(a, b)?)),
            (helper::same_value, [a, b]) => Ok(Bool(a == b)),
            (">" | "<" | ">=" | "<=", [a, b]) if a.discriminant() == b.discriminant() => {
                Ok(Bool(match op {
                    ">" => a > b,
                    "<" => a < b,
                    ">=" => a >= b,
                    _ => a <= b,
                }))
            }
            ("neg:", [I32(x)]) => Ok(I32(x.checked_neg().ok_or("overflow")?)),
            ("neg:", [I64(x)]) => Ok(I64(x.checked_neg().ok_or("overflow")?)),
            ("neg:", [I256(x)]) => Ok(signed256(int256(x).checked_neg().ok_or("overflow")?)),
            ("neg:", [I128(x)]) => Ok(I128(signed(number(x).checked_neg().ok_or("overflow")?))),
            ("+" | "-" | "*" | "/" | "%", [a, b]) => match (a, b) {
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
            },
            (field, [Map(Some(m))]) if field.starts_with('.') => {
                let k = symbol(&field[1..])?;
                m.iter()
                    .find(|x| x.key == k)
                    .map(|x| x.val.clone())
                    .ok_or_else(|| format!("missing field {field}"))
            }
            (helper::len | ".length", [Vec(Some(v))]) => Ok(U32(v.len() as u32)),
            (helper::len | ".length", [Map(Some(v))]) => Ok(U32(v.len() as u32)),
            (helper::len | ".length", [Bytes(v)]) => Ok(U32(v.len() as u32)),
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
            ("!", [Bool(b)]) => Ok(Bool(!b)),
            ("true", []) => Ok(Bool(true)),
            ("false", []) => Ok(Bool(false)),
            ("unit", []) => Ok(Void),
            ("self", []) => Ok(address(&self.current)),
            ("vec:" | "tuple:", _) => vector(args),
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
            ("test-map:", _) => {
                let (pairs, []) = args.as_chunks::<2>() else {
                    return Err("map expects alternating keys and values".into());
                };
                let mut entries = pairs
                    .iter()
                    .map(|[key, val]| ScMapEntry {
                        key: key.clone(),
                        val: val.clone(),
                    })
                    .collect::<std::vec::Vec<_>>();
                entries.sort_by(|a, b| a.key.cmp(&b.key));
                if entries.windows(2).any(|w| w[0].key == w[1].key) {
                    return Err("duplicate map key".into());
                }
                Ok(Map(Some(entries.try_into().map_err(err)?)))
            }
            (helper::address, [U32(n)]) => {
                let mut id = [0; 32];
                id[28..].copy_from_slice(&n.to_be_bytes());
                Ok(address(&contract(id)))
            }
            (helper::address, [String(s)]) => Ok(address(&contract(
                hex(&s.to_utf8_string_lossy())?.try_into().map_err(err)?,
            ))),
            (helper::hex, [String(s)]) => Ok(Bytes(
                hex(&s.to_utf8_string_lossy())?.try_into().map_err(err)?,
            )),
            (helper::xdr, [String(s)]) => {
                ScVal::from_xdr(hex(&s.to_utf8_string_lossy())?, XDR_LIMITS).map_err(err)
            }
            (helper::to_xdr, [v]) => Ok(Bytes(
                v.to_xdr(XDR_LIMITS).map_err(err)?.try_into().map_err(err)?,
            )),
            (helper::error, [U32(n)]) => Ok(Error(ScError::Contract(*n))),
            ("events", []) => vector(self.events.clone()),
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
            ("auths", []) => vector(
                self.auth
                    .iter()
                    .map(|(a, i)| vector(vec![Address(a.clone()), auth_tree(i)?]))
                    .collect::<Result<_>>()?,
            ),
            (helper::ttl_limits, [U32(p), U32(t), U32(max)]) => {
                h.with_mut_ledger_info(|li| {
                    li.min_persistent_entry_ttl = *p;
                    li.min_temp_entry_ttl = *t;
                    li.max_entry_ttl = *max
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
            (helper::resources, [Symbol(field)]) => {
                let r = self.resources.as_ref().ok_or("no metered invocation")?;
                Ok(U32(match field.to_utf8_string_lossy().as_str() {
                    "write_entries" => r.write_entries,
                    "write_bytes" => r.write_bytes,
                    "disk_read_bytes" => r.disk_read_bytes,
                    _ => return Err("unknown resource".into()),
                }))
            }
            (helper::reset, []) => {
                self.verify_mocks()?;
                self.h = Self::observed_host(&self.frame_finished)?;
                self.root_hash = None;
                self.current = default_contract_id(&self.h)?;
                self.deployed = false;
                self.events.clear();
                self.auth.clear();
                self.mocks.clear();
                self.resources = None;
                Ok(Void)
            }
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
            ("mock auth", []) => {
                h.switch_to_recording_auth(false).map_err(err)?;
                Ok(Void)
            }
            ("deny auth", []) => {
                h.set_authorization_entries(vec![]).map_err(err)?;
                Ok(Void)
            }
            (helper::adversary, [Address(ScAddress::Contract(id)), Symbol(mode)]) => {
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
                h.set_authorization_entries(entries).map_err(err)?;
                Ok(Void)
            }
            (helper::store, [Symbol(kind), key, value]) => {
                let ty = match kind.to_utf8_string_lossy().as_str() {
                    "Instance" => soroban_env_host::StorageType::Instance,
                    "Persistent" => soroban_env_host::StorageType::Persistent,
                    "Temporary" => soroban_env_host::StorageType::Temporary,
                    _ => return Err("unknown storage kind".into()),
                };
                let key = Val::try_from_val(h, key).map_err(err)?;
                let value = Val::try_from_val(h, value).map_err(err)?;
                let result = h.with_test_contract_frame(
                    self.current.clone(),
                    soroban_env_host::Symbol::try_from_val(h, &"fixture").map_err(err)?,
                    || h.put_contract_data(key, value, ty).map(Into::into),
                );
                self.storage_result(op, catch, result)
            }
            (helper::erase | helper::read | helper::has | helper::ttl, [Symbol(kind), key]) => {
                let ty = match kind.to_utf8_string_lossy().as_str() {
                    "Instance" => soroban_env_host::StorageType::Instance,
                    "Persistent" => soroban_env_host::StorageType::Persistent,
                    "Temporary" => soroban_env_host::StorageType::Temporary,
                    _ => return Err("unknown storage kind".into()),
                };
                let key = Val::try_from_val(h, key).map_err(err)?;
                let result = h.with_test_contract_frame(
                    self.current.clone(),
                    soroban_env_host::Symbol::try_from_val(h, &"fixture").map_err(err)?,
                    || match op {
                        helper::erase => h.del_contract_data(key, ty).map(Into::into),
                        helper::has => h.has_contract_data(key, ty).map(Into::into),
                        helper::ttl => Ok(h
                            .get_contract_data_live_until_ledger(key, ty)?
                            .saturating_sub(h.get_ledger_sequence()?.into())
                            .into()),
                        helper::read if h.has_contract_data(key, ty)?.into() => {
                            h.get_contract_data(key, ty)
                        }
                        helper::read => Ok(Val::VOID.into()),
                        _ => unreachable!(),
                    },
                );
                self.storage_result(op, catch, result)
            }
            (helper::target, [Address(ScAddress::Contract(id))]) => {
                self.current = id.clone();
                self.deployed = self.has_instance(id)?;
                Ok(Void)
            }
            (helper::wasm_hash, [String(path)]) => {
                self.upload_dependency(&path.to_utf8_string_lossy())
            }
            (
                helper::mock,
                [
                    Address(ScAddress::Contract(id)),
                    Symbol(method),
                    Vec(Some(v)),
                    result,
                ],
            ) => {
                if !self.mocks.contains_key(id) {
                    let mock = Rc::new(Mock {
                        registered_at: e.at,
                        ..Default::default()
                    });
                    h.register_test_contract(object(h, id)?, mock.clone())
                        .map_err(err)?;
                    self.mocks.insert(id.clone(), mock);
                }
                self.mocks[id].calls.borrow_mut().push_back(Expected {
                    at: e.at,
                    method: method.to_utf8_string_lossy(),
                    args: v.to_vec(),
                    result: result.clone(),
                });
                Ok(Void)
            }
            (helper::asset, [Bytes(b), rest @ ..]) => {
                let flags = match rest {
                    [] => None,
                    [U32(f)] => Some(*f),
                    _ => return Err("expected issuer flags".into()),
                };
                let issuer = match Asset::from_xdr(b.as_slice(), XDR_LIMITS).map_err(err)? {
                    Asset::CreditAlphanum4(asset) => Some(asset.issuer),
                    Asset::CreditAlphanum12(asset) => Some(asset.issuer),
                    Asset::Native => {
                        if flags.is_some() {
                            return Err("native asset does not accept issuer flags".into());
                        }
                        None
                    }
                };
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
                    .create_asset_contract(h.bytes_new_from_slice(b.as_slice()).map_err(err)?)
                    .map_err(err)?;
                ScVal::try_from_val(h, &a.to_val()).map_err(err)
            }
            (helper::deploy, [Address(ScAddress::Contract(id)), String(path), rest @ ..]) => {
                #[cfg(test)]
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
                #[cfg(test)]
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
                if !self.paired_meter && wasm == self.wasm {
                    let result = self.invoke(id, None, rest, mode)?;
                    if *id == self.current && !catch {
                        self.deployed = true;
                    }
                    return Ok(result);
                }
                let code = self.upload(&wasm)?;
                let result = self.install(id, code, rest)?;
                #[cfg(test)]
                self.check_observation_budget("deploy", result.as_ref().err())?;
                match result {
                    Err(e) if catch => {
                        ScVal::try_from_val(&self.h, &Val::from(e.error)).map_err(err)
                    }
                    Err(e) => self.failed(ExpectationFailure::Rejected(op.into(), e.error), err(e)),
                    Ok(()) if catch => self.failed(
                        ExpectationFailure::Succeeded(op.into()),
                        "deploy succeeded, expected failure",
                    ),
                    Ok(()) => {
                        if *id == self.current {
                            self.deployed = true;
                        }
                        Ok(Void)
                    }
                }
            }
            (helper::init_at, [Address(ScAddress::Contract(id)), rest @ ..]) => {
                self.current = id.clone();
                let val = self.invoke(id, None, rest, mode)?;
                self.deployed = if catch { self.has_instance(id)? } else { true };
                Ok(val)
            }
            (helper::invoke_at, [Address(ScAddress::Contract(id)), Symbol(method), rest @ ..]) => {
                let v = self.invoke(id, Some(&method.to_utf8_string_lossy()), rest, mode)?;
                if !catch
                    && let Some(ty) = result_type
                    && !matches_type(self.schema, &v, &ty.into())
                {
                    return Err(format!(
                        "expected {} from interface call",
                        crate::ir::source_name(ty)
                    ));
                }
                Ok(v)
            }
            (helper::init, _) => {
                let v = self.invoke(&self.current.clone(), None, &args, mode)?;
                if !catch {
                    self.deployed = true;
                }
                Ok(v)
            }
            _ if op.starts_with("@env::") => {
                Err(format!("unknown helper or invalid arguments for {op}"))
            }
            _ if op.starts_with('@') => {
                let id = self.current.clone();
                if !self.deployed {
                    self.invoke(&id, None, &[], CallMode::Normal)?;
                    self.deployed = true;
                }
                self.invoke(&id, Some(&op[1..]), &args, mode)
            }
            _ if op.starts_with('"') => Ok(String(ScString(
                op[1..op.len() - 1].try_into().map_err(err)?,
            ))),
            _ if op.starts_with('\'') => symbol(op.trim_matches('\'')),
            _ if op.starts_with(|c: char| c.is_ascii_digit())
                || op.starts_with('-') && args.is_empty() =>
            {
                if let Some(n) = op.strip_suffix("i256") {
                    return Ok(signed256(n.parse().map_err(err)?));
                }
                if let Some(n) = op.strip_suffix("u256") {
                    return Ok(unsigned256(n.parse().map_err(err)?));
                }
                if let Some(n) = op.strip_suffix("i128") {
                    return Ok(I128(signed(n.parse::<i128>().map_err(err)?)));
                }
                if let Some(n) = op.strip_suffix("u128") {
                    return Ok(U128(unsigned_parts(n.parse::<u128>().map_err(err)?)));
                }
                if let Some(n) = op.strip_suffix("i64") {
                    return Ok(I64(n.parse().map_err(err)?));
                }
                if let Some(n) = op.strip_suffix("u64") {
                    return Ok(U64(n.parse().map_err(err)?));
                }
                if let Some(n) = op.strip_suffix("i32") {
                    return Ok(I32(n.parse().map_err(err)?));
                }
                Ok(U32(op
                    .strip_suffix("u32")
                    .unwrap_or(op)
                    .parse()
                    .map_err(err)?))
            }
            _ => self
                .vars
                .get(op)
                .cloned()
                .ok_or_else(|| format!("unknown test expression {op}")),
        }
    }
}
