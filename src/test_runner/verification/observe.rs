//! Interpret pure guarantee terms on XDR snapshots. Never call a
//! getter here: a getter may renew TTL or fail for reasons unrelated to a read.
use super::*;
use crate::guarantees::Observation;
use crate::spec::Term;
use meter::{Call, Storage};
use num_bigint::BigInt;

#[derive(Debug, PartialEq)]
enum Value {
    Int(BigInt),
    Bool(bool),
    Address(Option<ScAddress>),
}
impl Value {
    fn from(v: &ScVal) -> Result<Self> {
        Ok(match v {
            ScVal::Bool(x) => Self::Bool(*x),
            ScVal::Address(x) => Self::Address(Some(x.clone())),
            ScVal::I32(_) | ScVal::I64(_) | ScVal::I128(_) | ScVal::I256(_) => Self::Int(
                BigInt::from_signed_bytes_be(&v.to_xdr(Limits::none()).map_err(err)?[4..]),
            ),
            ScVal::U32(_) | ScVal::U64(_) | ScVal::U128(_) | ScVal::U256(_) => {
                Self::Int(BigInt::from_bytes_be(
                    num_bigint::Sign::Plus,
                    &v.to_xdr(Limits::none()).map_err(err)?[4..],
                ))
            }
            _ => return Err(format!("unsupported observation {v:?}")),
        })
    }
    fn wire(self, ty: &str) -> Result<ScVal> {
        match self {
            Self::Int(n) => {
                let v = values::number(ty, &n)?;
                if Self::from(&v)? != Self::Int(n) {
                    return Err("key outside wire range".into());
                }
                Ok(v)
            }
            Self::Bool(b) => Ok(ScVal::Bool(b)),
            Self::Address(Some(a)) => Ok(ScVal::Address(a)),
            _ => Err("absent address key".into()),
        }
    }
}
pub(in crate::test_runner) fn storage_key(
    s: &syntax::Storage,
    mut indices: Vec<ScVal>,
) -> Result<ScVal> {
    let key = &s.key;
    if key.starts_with('!') {
        return indices.pop().ok_or("missing raw key".into());
    }
    if key == "@" {
        return vector(indices);
    }
    if let Some(text) = key.strip_prefix('"') {
        return Ok(ScVal::String(ScString(text.try_into().map_err(err)?)));
    }
    if let Some(n) = key.strip_prefix(':') {
        return Ok(ScVal::U32(n.parse().map_err(err)?));
    }
    let tag = symbol(key.trim_start_matches('#'))?;
    if !key.starts_with('#') && indices.is_empty() {
        return Ok(tag);
    }
    indices.insert(0, tag);
    vector(indices)
}
fn read<'a>(
    storage: &'a Storage,
    id: &ContractId,
    st: &syntax::Storage,
    keys: Vec<ScVal>,
) -> Result<Option<&'a ScVal>> {
    let key = storage_key(st, keys)?;
    if st.class == 2 {
        let Some((ScVal::ContractInstance(x), _)) = storage.get(instance_key(id).as_ref()) else {
            return Ok(None);
        };
        return Ok(x
            .storage
            .as_ref()
            .and_then(|m| m.iter().find(|e| e.key == key))
            .map(|e| &e.val));
    }
    let k = LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(id.clone()),
        key,
        durability: if st.class == 0 {
            ContractDataDurability::Temporary
        } else {
            ContractDataDurability::Persistent
        },
    });
    Ok(storage.get(&k).map(|(v, _)| v))
}
struct Frame<'a> {
    call: &'a Call,
    c: &'a syntax::Contract,
    method: Option<&'a syntax::Func>,
}
fn record(fields: &[(&str, &ScVal)]) -> Result<ScVal> {
    let mut entries = vec![];
    for (key, val) in fields {
        entries.push(ScMapEntry {
            key: symbol(key)?,
            val: (*val).clone(),
        });
    }
    Ok(ScVal::Map(Some(entries.try_into().map_err(err)?)))
}
impl Frame<'_> {
    fn test(&self, check: &Observation) -> Result<Option<bool>> {
        let call = self.call;
        Ok(Some(match check {
            Observation::Upgrade => {
                let Some(hash) = &call.upgrade else {
                    return Ok(None);
                };
                matches!(call.args.first(),Some(ScVal::Bytes(bytes)) if bytes.as_slice()==hash.0)
            }
            Observation::TokenEvent(start, i, payload) => {
                let action = call.name.trim_end_matches("_from");
                let mut topics = vec![symbol(action)?];
                let mut mux = None;
                for arg in &call.args[*start..*i] {
                    if let ScVal::Address(ScAddress::MuxedAccount(x)) = arg {
                        mux = Some(ScVal::U64(x.id));
                        topics.push(ScVal::Address(ScAddress::Account(AccountId(
                            PublicKey::PublicKeyTypeEd25519(x.ed25519.clone()),
                        ))));
                    } else {
                        topics.push(arg.clone())
                    }
                }
                let amount = &call.args[*i];
                let data = match action {
                    "approve" => {
                        record(&[("amount", amount), ("live_until_ledger", &call.args[3])])?
                    }
                    "mint" | "burn" => record(&[("amount", amount)])?,
                    _ if let Some(id) = mux => record(&[("amount", amount), ("to_muxed_id", &id)])?,
                    _ => amount.clone(),
                };
                let topics = vector(topics)?;
                let own = call
                    .events
                    .iter()
                    .filter_map(|v| match v {
                        ScVal::Vec(Some(xs)) if xs.first() == Some(&address(&call.id)) => Some(xs),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                matches!(own.as_slice(),[event] if event[1]==topics && (!payload||event[2]==data))
            }
            Observation::Allowance(name) => {
                let st = &self.c.storage[name];
                let key = record(&[("owner", &call.args[1]), ("spender", &call.args[0])])?;
                let before = read(&call.before, &call.id, st, vec![key.clone()])?;
                let after = read(&call.storage, &call.id, st, vec![key])?;
                let Value::Int(n) = Value::from(call.args.last().unwrap())? else {
                    return Ok(Some(false));
                };
                if n == BigInt::from(0) {
                    before == after
                } else {
                    let Some(ScVal::Map(Some(m))) = before else {
                        return Ok(Some(false));
                    };
                    let [amount, expiry] = m.as_slice() else {
                        return Ok(Some(false));
                    };
                    let Value::Int(available) = Value::from(&amount.val)? else {
                        return Ok(Some(false));
                    };
                    matches!(expiry.val,ScVal::U32(end) if end>=call.ledger)
                        && n <= available
                        && after
                            == Some(&record(&[
                                ("amount", &values::number("i128", &(available - n))?),
                                ("live_until_ledger", &expiry.val),
                            ])?)
                }
            }
            Observation::Predicate(t) => self.eval(t)? == Value::Bool(true),
            Observation::Fits(ty, t) => {
                let Value::Int(n) = self.eval(t)? else {
                    return Err("expected integer".into());
                };
                let width: usize = ty[1..].parse().map_err(err)?;
                let max = BigInt::from(1) << (width - usize::from(ty.starts_with('i')));
                n < max
                    && if ty.starts_with('i') {
                        n >= -max
                    } else {
                        n >= 0.into()
                    }
            }
            Observation::Present(t) => matches!(self.eval(t)?, Value::Address(Some(_))),
            Observation::Store(name, keys, t) => {
                let st = &self.c.storage[name];
                let indices = keys
                    .iter()
                    .zip(&st.indices)
                    .map(|(k, ty)| self.eval(k)?.wire(ty))
                    .collect::<Result<_>>()?;
                let value = read(&call.storage, &call.id, st, indices)?;
                value == Some(&self.eval(t)?.wire(&st.ty)?)
            }
            Observation::Events(n) => call
                .events
                .iter()
                .filter(
                    |v| matches!(v,ScVal::Vec(Some(xs)) if xs.first()==Some(&address(&call.id))),
                )
                .count()
                == *n,
            Observation::Auth(who, scope) => {
                let signer = self.eval(who)?;
                let params = match scope {
                    Some(args) => args
                        .iter()
                        .map(|(ty, t)| self.eval(t)?.wire(ty))
                        .collect::<Result<Vec<_>>>()?,
                    None => call.args.clone(),
                };
                // The host records authorized arguments but does not distinguish
                // a full invocation from an identical custom argument tuple.
                call.auth.iter().any(|(a,inv)|signer==Value::Address(Some(a.clone()))&&matches!(&inv.function,SorobanAuthorizedFunction::ContractFn(f) if f.function_name.to_utf8_string_lossy()==call.name && f.contract_address==ScAddress::Contract(call.id.clone()) && f.args.as_slice()==params))
            }
            Observation::Unchanged(name, except) => {
                let st = &self.c.storage[name];
                if st.indices.is_empty() {
                    read(&call.before, &call.id, st, vec![])?
                        == read(&call.storage, &call.id, st, vec![])?
                } else {
                    if st.class == 2 || matches!(st.key.as_str(), "@") || st.key.starts_with('!') {
                        return Ok(None);
                    }
                    let exception = except
                        .as_ref()
                        .map(|k| storage_key(st, vec![self.eval(k)?.wire(&st.indices[0])?]))
                        .transpose()?;
                    let tag = symbol(st.key.trim_start_matches('#'))?;
                    call.before.keys().chain(call.storage.keys()).all(|k| {
                        let LedgerKey::ContractData(key) = k else {
                            return true;
                        };
                        if key.contract != ScAddress::Contract(call.id.clone())
                            || Some(&key.key) == exception.as_ref()
                            || (key.durability == ContractDataDurability::Temporary)
                                != (st.class == 0)
                        {
                            return true;
                        }
                        if !matches!(&key.key,ScVal::Vec(Some(v)) if v.first()==Some(&tag)) {
                            return true;
                        }
                        call.before.get(k).map(|x| &x.0) == call.storage.get(k).map(|x| &x.0)
                    })
                }
            }
        }))
    }
    fn eval(&self, t: &Term) -> Result<Value> {
        use self::Value::*;
        let call = self.call;
        Ok(match t {
            Term::Literal(n) => match n.as_str() {
                "true" => Bool(true),
                "false" => Bool(false),
                _ => Int(n.parse().map_err(err)?),
            },
            Term::Param(n) => {
                let i = self
                    .method
                    .and_then(|m| m.params.iter().position(|(p, _)| p == n))
                    .ok_or("missing parameter")?;
                Value::from(call.args.get(i).ok_or("missing argument")?)?
            }
            Term::Result => Value::from(&call.outcome)?,
            Term::If(c, a, b) => match self.eval(c)? {
                Bool(true) => self.eval(a)?,
                Bool(false) => self.eval(b)?,
                _ => return Err("expected Boolean condition".into()),
            },
            Term::OldAddressField { storage, field } | Term::AddressField { storage, field } => {
                let key = symbol(field)?;
                let state = if matches!(t, Term::OldAddressField { .. }) {
                    &call.before
                } else {
                    &call.storage
                };
                match read(state, &call.id, &self.c.storage[storage], vec![])? {
                    Some(ScVal::Map(Some(map))) => {
                        let entry = map
                            .iter()
                            .find(|e| e.key == key)
                            .ok_or("missing address field")?;
                        Value::from(&entry.val)?
                    }
                    None => Address(None),
                    _ => return Err("expected a stored record".into()),
                }
            }
            Term::Present { old, name, keys }
            | Term::Read {
                old, name, keys, ..
            } => {
                let s = &self.c.storage[name];
                let keys = keys
                    .iter()
                    .zip(&s.indices)
                    .map(|(k, ty)| self.eval(k)?.wire(ty))
                    .collect::<Result<_>>()?;
                match read(
                    if *old { &call.before } else { &call.storage },
                    &call.id,
                    s,
                    keys,
                )? {
                    value if matches!(t, Term::Present { .. }) => Bool(value.is_some()),
                    Some(v) => Value::from(v)?,
                    None => match t {
                        Term::Read {
                            default: Some(d), ..
                        } => self.eval(d)?,
                        _ => Address(None),
                    },
                }
            }
            Term::Authorized(who, _) => {
                let principal = self.eval(who)?;
                Bool(call.auth.iter().any(|(a,i)|principal==Address(Some(a.clone()))&&matches!(&i.function,SorobanAuthorizedFunction::ContractFn(f) if f.contract_address==ScAddress::Contract(call.id.clone()) && f.function_name.to_utf8_string_lossy()==call.name)))
            }
            Term::Unary(op, x) => match self.eval(x)? {
                Bool(v) if op == "!" => Bool(!v),
                Int(n) => Int(-n),
                _ => return Err("invalid unary term".into()),
            },
            Term::Binary(op, x, y) => match (op.as_str(), self.eval(x)?, self.eval(y)?) {
                ("==", a, b) => Bool(a == b),
                ("!=", a, b) => Bool(a != b),
                ("+", Int(a), Int(b)) => Int(a + b),
                ("-", Int(a), Int(b)) => Int(a - b),
                ("*", Int(a), Int(b)) => Int(a * b),
                ("<", Int(a), Int(b)) => Bool(a < b),
                ("<=", Int(a), Int(b)) => Bool(a <= b),
                (">", Int(a), Int(b)) => Bool(a > b),
                (">=", Int(a), Int(b)) => Bool(a >= b),
                ("&&", Bool(a), Bool(b)) => Bool(a && b),
                ("||", Bool(a), Bool(b)) => Bool(a || b),
                _ => return Err("invalid binary term".into()),
            },
        })
    }
}
pub(super) fn observe(program: &Program, calls: &[Call], e: &mut Evidence) -> Result<()> {
    for call in calls {
        if !call.deployment && call.implementation.as_ref().is_none_or(|h| h.0 != e.hash) {
            e.foreign += 1;
            continue;
        }
        if !call.deployment && call.name == "__constructor" {
            // A rejected reserved call is not a constructor attempt.
            if call.success {
                return Err("host allowed direct constructor invocation".into());
            }
            e.hit("*", "on_failure rollback");
            continue;
        }
        let name = &call.name;
        let count = e.coverage.entry(name.clone()).or_default();
        count.cpu = count.cpu.max(call.cpu);
        count.memory = count.memory.max(call.memory);
        count.ledger = count.ledger.max(call.ledger);
        if !call.success {
            *count
                .failures
                .entry(format!("{:?}", call.outcome))
                .or_default() += 1;
            e.hit("*", "on_failure rollback");
            continue;
        }
        count.success += 1;
        let method = program.schema.functions.iter().find(|m| m.name == *name);
        let frame = Frame {
            call,
            c: &program.schema,
            method,
        };
        // A single successful invocation is one witness even when several
        // observers or repeated clauses establish the same obligation.
        let mut witnessed = std::collections::BTreeSet::new();
        let mut hit = |target: &str, claim: &str| {
            if witnessed.insert((target.to_owned(), claim.to_owned())) {
                e.hit(target, claim);
            }
        };
        for (label, check) in program.observations.get(name).into_iter().flatten() {
            match frame.test(check)? {
                Some(false) => return Err(e.violation(name, label)),
                Some(true) => hit(name, label),
                None => (),
            }
        }
        for (target, terms, kind) in [
            ("*", Some(&program.spec.invariants), "invariant"),
            (name.as_str(), program.spec.methods.get(name), "ensures"),
        ] {
            for t in terms.into_iter().flatten() {
                let text = format!("{kind} {}", crate::guarantees::requirement(t, false));
                if frame.eval(t)? != Value::Bool(true) {
                    return Err(e.violation(target, &text));
                }
                hit(target, &text);
            }
        }
        // Reading archived entries can restore TTL even for a pure view.
        if let Some(f) = method
            && f.view
            && (call
                .before
                .iter()
                .map(|(k, (v, _))| (k, v))
                .ne(call.storage.iter().map(|(k, (v, _))| (k, v)))
                || !call.auth.is_empty()
                || !call.events.is_empty())
        {
            return Err(format!("{name}: view had observable effects"));
        }
    }
    Ok(())
}
