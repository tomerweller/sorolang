//! Interpret pure guarantee terms on XDR snapshots. Never call a
//! getter here: a getter may renew TTL or fail for reasons unrelated to a read.
use super::*;
use crate::guarantees::{Claim, ClaimFacet, ClaimKind, Guarantees};
use crate::spec::Term;
use crate::syntax::{BinaryOp, StorageClass, StorageKey, UnaryOp};
use num_bigint::BigInt;
use trace::{Call, Storage};

#[derive(Clone)]
struct Check {
    id: ClaimId,
    kind: ClaimKind,
}

#[derive(Default)]
pub(in crate::test_runner) struct Checks {
    derived: BTreeMap<String, Vec<Check>>,
    invariants: Vec<Check>,
    postconditions: BTreeMap<String, Vec<Check>>,
}

impl Checks {
    pub(in crate::test_runner) fn new(g: &Guarantees, spec: &crate::spec::Checked) -> Self {
        let mut checks = Self::default();
        // Preserve first-failure order. Requests before an upgrade cannot be
        // reconstructed from the final authorization tree alone.
        for (method, group) in &g.methods {
            for claim in &group.claims {
                if matches!(claim.facet, ClaimFacet::Native | ClaimFacet::BeforeUpgrade) {
                    continue;
                }
                checks
                    .derived
                    .entry(method.clone())
                    .or_default()
                    .push(Check {
                        id: claim.id(method),
                        kind: claim.kind.clone(),
                    });
            }
        }
        // Retain every native clause, including duplicates. Only observation
        // counts are deduplicated, never the checks themselves.
        for (_, term) in &spec.invariants {
            checks.invariants.push(Check {
                id: ClaimId::invariant(term, &[]),
                kind: ClaimKind::Predicate(term.clone()),
            });
        }
        for (method, terms) in &spec.methods {
            checks.postconditions.insert(
                method.clone(),
                terms
                    .iter()
                    .map(|(origin, term)| {
                        let claim = Claim::predicate(term.clone(), *origin, ClaimFacet::Native);
                        Check {
                            id: claim.id(method),
                            kind: claim.kind,
                        }
                    })
                    .collect(),
            );
        }
        checks
    }

    fn applicable(&self, method: &str) -> impl Iterator<Item = &Check> {
        self.derived
            .get(method)
            .into_iter()
            .flatten()
            .chain(&self.invariants)
            .chain(self.postconditions.get(method).into_iter().flatten())
    }

    pub(super) fn native_only(&self) -> Self {
        Self {
            invariants: self.invariants.clone(),
            postconditions: self.postconditions.clone(),
            ..Default::default()
        }
    }

    pub(super) fn derived_only(&self) -> Self {
        Self {
            derived: self.derived.clone(),
            ..Default::default()
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.derived.is_empty() && self.invariants.is_empty() && self.postconditions.is_empty()
    }
}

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
            _ => return Err(format!("unsupported observation {}", format_scval(v))),
        })
    }
    fn wire(self, ty: &Type) -> Result<ScVal> {
        match self {
            Self::Int(n) => {
                values::number(ty, &n).map_err(|_| format!("key outside wire range for {ty}: {n}"))
            }
            Self::Bool(b) => Ok(ScVal::Bool(b)),
            Self::Address(Some(a)) => Ok(ScVal::Address(a)),
            _ => Err("absent address key".into()),
        }
    }
}

#[test]
fn wire_keys_reject_truncation_at_every_integer_width() {
    for ty in [
        Type::I32,
        Type::U32,
        Type::I64,
        Type::U64,
        Type::I128,
        Type::U128,
        Type::I256,
        Type::U256,
    ] {
        let limit = BigInt::from(1) << (ty.integer_bits().unwrap() - usize::from(ty.is_signed()));
        let min = if ty.is_signed() { -&limit } else { 0.into() };
        for n in [min.clone(), &limit - 1] {
            let wire = Value::Int(n.clone()).wire(&ty).unwrap();
            assert_eq!(Value::from(&wire).unwrap(), Value::Int(n), "{ty}");
        }
        for n in [min - 1, limit] {
            let error = Value::Int(n).wire(&ty).unwrap_err();
            assert!(error.contains("key outside wire range"), "{ty}: {error}");
        }
    }
}

pub(in crate::test_runner) fn storage_key(
    s: &syntax::Storage,
    mut indices: Vec<ScVal>,
) -> Result<ScVal> {
    match &s.key {
        StorageKey::Bare(_) => indices.pop().ok_or("missing raw key".into()),
        StorageKey::WrappedAddress => vector(indices),
        StorageKey::String(text) => Ok(ScVal::String(ScString(
            text.as_str().try_into().map_err(err)?,
        ))),
        StorageKey::U32(n) => Ok(ScVal::U32(*n)),
        StorageKey::ImplicitSymbol(s) | StorageKey::Symbol(s) => symbol(s),
        StorageKey::Singleton(tag) | StorageKey::Tagged(tag) => {
            indices.insert(0, symbol(tag)?);
            vector(indices)
        }
    }
}
fn read<'a>(
    storage: &'a Storage,
    id: &ContractId,
    st: &syntax::Storage,
    keys: Vec<ScVal>,
) -> Result<Option<&'a ScVal>> {
    let key = storage_key(st, keys)?;
    if st.class == StorageClass::Instance {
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
        durability: st.class.try_into().map_err(err)?,
    });
    Ok(storage.get(&k).map(|(v, _)| v))
}
struct Frame<'a> {
    call: &'a Call,
    c: &'a crate::ir::Contract,
    method: Option<&'a crate::ir::Func>,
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
    fn test(&self, check: &ClaimKind) -> Result<Option<bool>> {
        let call = self.call;
        Ok(Some(match check {
            ClaimKind::AuthCount(_) | ClaimKind::ExternalCallsZero => {
                return Ok(None);
            }
            ClaimKind::SingleEventTopics(labels) => {
                let topics = vector(
                    labels
                        .iter()
                        .map(|label| symbol(label.trim_matches('\'')))
                        .collect::<Result<Vec<_>>>()?,
                )?;
                let mut own = call.events.iter().filter_map(|event| match event {
                    ScVal::Vec(Some(xs)) if xs.first() == Some(&address(&call.id)) => Some(xs),
                    _ => None,
                });
                own.next()
                    .is_some_and(|event| event.get(1) == Some(&topics))
                    && own.next().is_none()
            }
            ClaimKind::Upgrade(index) => {
                // A successful reinstall can leave the executable unchanged.
                let Some(hash) = call.upgrade.as_ref().or(call.implementation.as_ref()) else {
                    return Ok(None);
                };
                matches!(call.args.get(*index), Some(ScVal::Bytes(bytes)) if bytes.as_slice() == hash.0)
            }
            ClaimKind::TokenEvent {
                start,
                amount_index: i,
                payload,
            } => {
                let action = call.name.trim_end_matches("_from");
                let mut topics = vec![symbol(action)?];
                let mut mux = None;
                for arg in &call.args[*start..*i] {
                    match arg {
                        ScVal::Address(ScAddress::MuxedAccount(x)) => {
                            mux = Some(ScVal::U64(x.id));
                            topics.push(ScVal::Address(ScAddress::Account(AccountId(
                                PublicKey::PublicKeyTypeEd25519(x.ed25519.clone()),
                            ))));
                        }
                        ScVal::Address(ScAddress::MuxedContract(x)) => {
                            mux = Some(ScVal::U64(x.id));
                            topics.push(ScVal::Address(ScAddress::Contract(x.contract_id.clone())));
                        }
                        _ => topics.push(arg.clone()),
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
            ClaimKind::Allowance(name) => {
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
                                ("amount", &values::number(&Type::I128, &(available - n))?),
                                ("live_until_ledger", &expiry.val),
                            ])?)
                }
            }
            ClaimKind::Predicate(t) => self.boolean(t)?,
            ClaimKind::Fits { ty, expr: t } => {
                let Value::Int(n) = self.eval(t)? else {
                    return Err("expected integer".into());
                };
                let width = ty.integer_bits().ok_or("expected integer type")?;
                let max = BigInt::from(1) << (width - usize::from(ty.is_signed()));
                n < max
                    && if ty.is_signed() {
                        n >= -max
                    } else {
                        n >= 0.into()
                    }
            }
            ClaimKind::Store {
                field: name,
                keys,
                value: t,
            } => {
                let st = &self.c.storage[name];
                let indices = keys
                    .iter()
                    .zip(&st.indices)
                    .map(|(k, ty)| self.eval(k)?.wire(ty))
                    .collect::<Result<_>>()?;
                let value = read(&call.storage, &call.id, st, indices)?;
                value == Some(&self.eval(t)?.wire(&st.ty)?)
            }
            ClaimKind::EventCount(n) => call
                .events
                .iter()
                .filter(
                    |v| matches!(v,ScVal::Vec(Some(xs)) if xs.first()==Some(&address(&call.id))),
                )
                .count()
                == *n,
            ClaimKind::Authorized {
                principal: who,
                scoped: scope,
            } => {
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
            ClaimKind::Unchanged {
                field: name,
                except,
            } => {
                let st = &self.c.storage[name];
                if st.indices.is_empty() {
                    read(&call.before, &call.id, st, vec![])?
                        == read(&call.storage, &call.id, st, vec![])?
                } else {
                    let StorageKey::Tagged(tag) = &st.key else {
                        return Ok(None);
                    };
                    let Ok(durability) = ContractDataDurability::try_from(st.class) else {
                        return Ok(None);
                    };
                    let exception = except
                        .as_ref()
                        .map(|k| storage_key(st, vec![self.eval(k)?.wire(&st.indices[0])?]))
                        .transpose()?;
                    let tag = symbol(tag)?;
                    call.before.keys().chain(call.storage.keys()).all(|k| {
                        let LedgerKey::ContractData(key) = k else {
                            return true;
                        };
                        if key.contract != ScAddress::Contract(call.id.clone())
                            || Some(&key.key) == exception.as_ref()
                            || key.durability != durability
                        {
                            return true;
                        }
                        // A singleton ['K'] can coexist with ['K', index].
                        if !matches!(&key.key, ScVal::Vec(Some(v))
                            if v.len() == st.indices.len() + 1 && v.first() == Some(&tag))
                        {
                            return true;
                        }
                        call.before.get(k).map(|x| &x.0) == call.storage.get(k).map(|x| &x.0)
                    })
                }
            }
        }))
    }
    fn boolean(&self, t: &Term) -> Result<bool> {
        match self.eval(t)? {
            Value::Bool(b) => Ok(b),
            _ => Err("expected Boolean condition".into()),
        }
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
            Term::If(c, a, b) => self.eval(if self.boolean(c)? { a } else { b })?,
            Term::AddressField {
                old,
                storage,
                field,
            } => {
                let key = symbol(field)?;
                let state = if *old { &call.before } else { &call.storage };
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
                Bool(v) if *op == UnaryOp::Not => Bool(!v),
                Int(n) if *op == UnaryOp::Neg => Int(-n),
                _ => return Err("invalid unary term".into()),
            },
            Term::Binary(BinaryOp::And, x, y) => Bool(self.boolean(x)? && self.boolean(y)?),
            Term::Binary(BinaryOp::Or, x, y) => Bool(self.boolean(x)? || self.boolean(y)?),
            Term::Binary(op, x, y) => match (op, self.eval(x)?, self.eval(y)?) {
                (BinaryOp::Eq, a, b) => Bool(a == b),
                (BinaryOp::Ne, a, b) => Bool(a != b),
                (BinaryOp::Add, Int(a), Int(b)) => Int(a + b),
                (BinaryOp::Sub, Int(a), Int(b)) => Int(a - b),
                (BinaryOp::Mul, Int(a), Int(b)) => Int(a * b),
                (BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge, a, b) => {
                    // Inference also observes executable comparisons on bool
                    // and Address. The host compares addresses by ScAddress::Ord.
                    let order = match (a, b) {
                        (Int(a), Int(b)) => a.cmp(&b),
                        (Bool(a), Bool(b)) => a.cmp(&b),
                        (Address(Some(a)), Address(Some(b))) => a.cmp(&b),
                        _ => return Err("invalid ordering operands".into()),
                    };
                    Bool(match op {
                        BinaryOp::Lt => order.is_lt(),
                        BinaryOp::Le => order.is_le(),
                        BinaryOp::Gt => order.is_gt(),
                        _ => order.is_ge(),
                    })
                }
                _ => return Err("invalid binary term".into()),
            },
        })
    }
}
pub(super) fn observe(program: &Program, calls: &[Call], e: &mut Evidence) -> CheckResult<()> {
    for call in calls {
        if !e.local(call) {
            e.foreign += 1;
            continue;
        }
        if !call.deployment && call.name == "__constructor" {
            // A rejected reserved call is not a constructor attempt.
            if call.success {
                return Err("host allowed direct constructor invocation"
                    .to_owned()
                    .into());
            }
            e.hit(ClaimId::rollback());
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
            e.hit(ClaimId::rollback());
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
        for check in program.checks.applicable(name) {
            let id = &check.id;
            match frame
                .test(&check.kind)
                .map_err(|error| format!("{name}: cannot evaluate {}: {error}", id.statement()))?
            {
                Some(false) => {
                    e.refuted = Some(id.clone());
                    return Err(Failure::new(
                        FailureId::Claim(name.clone(), id.clone()),
                        format!("{}: violated {}", id.method, id.statement()),
                    ));
                }
                Some(true) if witnessed.insert(id) => e.hit(id.clone()),
                _ => (),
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
            return Err(Failure::new(
                FailureId::ViewEffects(name.clone()),
                format!("{name}: view had observable effects"),
            ));
        }
    }
    Ok(())
}
