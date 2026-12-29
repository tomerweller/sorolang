//! Interpret pure guarantee terms on XDR snapshots. Never call a
//! getter here: a getter may renew TTL or fail for reasons unrelated to a read.
use super::*;
use crate::guarantees::{ClaimFacet, ClaimKind, ClaimOrigin, Guarantees};
use crate::spec::Term;
use crate::syntax::{BinaryOp, StorageClass, StorageKey, UnaryOp};
use num_bigint::BigInt;
use trace::{Call, Storage};

#[derive(Default)]
struct Group {
    methods: BTreeMap<String, Vec<ClaimId>>,
    invariants: Vec<ClaimId>,
}

#[derive(Default)]
pub(in crate::test_runner) struct Checks {
    native: Group,
    derived: Group,
}

impl Checks {
    // Use the same deduplicated predicates and identities as the proof inventory.
    pub(in crate::test_runner) fn new(g: &Guarantees) -> Self {
        let mut native = Group::default();
        let mut derived = Group::default();
        for (method, group) in &g.methods {
            if let Some(id) = group.denial(method) {
                derived.methods.entry(method.clone()).or_default().push(id);
            }
            for claim in &group.claims {
                let target = match claim.facet {
                    // A final authorization tree cannot establish ordering.
                    ClaimFacet::BeforeUpgrade => continue,
                    ClaimFacet::Native => &mut native,
                    _ => &mut derived,
                };
                target
                    .methods
                    .entry(method.clone())
                    .or_default()
                    .push(claim.id(method));
            }
        }
        for inv in &g.invariants {
            if !inv.binders.is_empty() {
                continue;
            }
            let target = if inv.origin == ClaimOrigin::Inferred {
                &mut derived
            } else {
                &mut native
            };
            target.invariants.push(inv.id());
        }
        Self { native, derived }
    }

    pub(super) fn has_native(&self) -> bool {
        !self.native.methods.is_empty() || !self.native.invariants.is_empty()
    }

    fn applicable(&self, method: &str) -> impl Iterator<Item = (&ClaimId, bool)> {
        let derived = self
            .derived
            .methods
            .get(method)
            .into_iter()
            .flatten()
            .chain(&self.derived.invariants);
        let native = self
            .native
            .invariants
            .iter()
            .chain(self.native.methods.get(method).into_iter().flatten());
        derived
            .map(|id| (id, true))
            .chain(native.map(|id| (id, false)))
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
fn instance_entries<'a>(storage: &'a Storage, id: &ContractId) -> &'a [ScMapEntry] {
    match storage.get(instance_key(id).as_ref()) {
        Some((ScVal::ContractInstance(x), _)) => x.storage.as_deref().map_or(&[], |m| m.as_slice()),
        _ => &[],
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
        return Ok(instance_entries(storage, id)
            .iter()
            .find(|e| e.key == key)
            .map(|e| &e.val));
    }
    let k = LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(id.clone()),
        key,
        durability: st.class.try_into().map_err(err)?,
    });
    Ok(storage.get(&k).map(|(v, _)| v))
}

// Compare the ordered key/value pairs for one declaration. A change in
// expiry alone does not change a value. Both insertions and deletions count.
fn unchanged<'a>(call: &'a Call, st: &syntax::Storage, except: Option<ScVal>) -> Result<bool> {
    if st.indices.is_empty() {
        return Ok(
            read(&call.before, &call.id, st, vec![])? == read(&call.storage, &call.id, st, vec![])?
        );
    }
    let include = |key: &ScVal| {
        except.as_ref() != Some(key)
            && match (&st.key, key) {
                (StorageKey::Bare(_), v) => scalar_type(v).as_ref() == st.indices.first(),
                (StorageKey::WrappedAddress, ScVal::Vec(Some(v))) => {
                    matches!(v.as_slice(), [a] if scalar_type(a) == Some(Type::Address))
                }
                // A singleton ['K'] can coexist with ['K', index].
                (StorageKey::Tagged(tag), ScVal::Vec(Some(v))) => {
                    matches!(v.as_slice(), [ScVal::Symbol(t), rest @ ..]
                    if t.0.as_slice() == tag.as_bytes() && rest.len() == st.indices.len())
                }
                _ => false,
            }
    };
    if st.class == StorageClass::Instance {
        let entries = |s: &'a Storage| {
            instance_entries(s, &call.id)
                .iter()
                .filter(|e| include(&e.key))
        };
        return Ok(entries(&call.before).eq(entries(&call.storage)));
    }
    let durability = ContractDataDurability::try_from(st.class).map_err(err)?;
    let contract = ScAddress::Contract(call.id.clone());
    let entries = |s: &'a Storage| {
        s.iter().filter_map(|(k, (v, _))| match k {
            LedgerKey::ContractData(k)
                if k.contract == contract && k.durability == durability && include(&k.key) =>
            {
                Some((&k.key, v))
            }
            _ => None,
        })
    };
    Ok(entries(&call.before).eq(entries(&call.storage)))
}

#[test]
fn creation_authority_cannot_replace_constructor_authority() {
    let root = Path::new(".");
    let src = "contract C { init(who: Address, other: Address) { auth who for (7u32) } }";
    let p = compile_contract(syntax::parse(src, root).unwrap()).unwrap();
    let args = [
        ScVal::Address(ScAddress::Account(default_deployer())),
        address(&fixture_contract(1)),
    ];
    for body in [
        "",
        "auth other for (7u32)",
        "auth who",
        "auth who for (8u32)",
    ] {
        let wasm = crate::compile(&src.replace("auth who for (7u32)", body)).unwrap();
        let mut t = Test::new(&wasm, &p.schema, root).unwrap();
        t.mock_auth().unwrap();
        t.invoke(&t.current.clone(), None, &args, CallMode::Normal)
            .unwrap();
        let mut e = Evidence {
            hash: digest(&wasm),
            ..Default::default()
        };
        let failure = observe(&p, &t.calls, &mut e).unwrap_err();
        assert!(
            failure.message.contains("violated ensures authorized(who)"),
            "{body}: {}",
            failure.message
        );
    }
}

#[test]
fn an_unexpected_success_or_wrong_error_refutes_denial() {
    let root = Path::new(".");
    let src = "contract C { pub fn use_it(who: Address) { auth who } }";
    let p = compile_contract(syntax::parse(src, root).unwrap()).unwrap();
    for body in ["", "check false else trap", "auth who"] {
        let wasm = crate::compile(&src.replace("auth who", body)).unwrap();
        let mut t = Test::new(&wasm, &p.schema, root).unwrap();
        let id = t.current.clone();
        t.invoke(&id, None, &[], CallMode::Normal).unwrap();
        assert!(!t.calls[0].deny_auth);
        t.invoke(
            &id,
            Some("use_it"),
            &[address(&fixture_contract(1))],
            CallMode::Try,
        )
        .unwrap();
        assert!(t.calls[1].deny_auth);
        let mut e = Evidence {
            hash: digest(&wasm),
            ..Default::default()
        };
        let result = observe(&p, &t.calls, &mut e);
        if body == "auth who" {
            assert!(result.is_ok());
            assert_eq!(e.hits.keys().filter(|id| id.is_denial()).count(), 1);
        } else {
            assert!(result.unwrap_err().message.contains("rejects Unauthorized"));
            assert!(e.refuted.unwrap().is_denial());
        }
    }
}

#[test]
fn indexed_frames_check_every_other_key_on_insert_update_and_delete() {
    let root = Path::new(".");
    for class in ["instance", "persistent", "temporary"] {
        for (key, ty) in [
            ("a", Type::Address),
            ("[a]", Type::Address),
            ("['K', a]", Type::Address),
            ("a", Type::U64),
            ("a", Type::U128),
        ] {
            let [index, other] = [1, 2].map(|n| match ty {
                Type::Address => address(&fixture_contract(n)),
                _ => values::number(&ty, &n.into()).unwrap(),
            });
            let src = format!(
                "contract Frames {{
                {class} items[a: {ty}]: u32 key {key}
                pub fn put(a: {ty}, n: u32) {{ write items[a] = n }}
                pub fn remove(a: {ty}) {{ delete items[a] }}
            }}"
            );
            let p = compile_contract(syntax::parse(&src, root).unwrap()).unwrap();
            let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
            let id = t.current.clone();
            t.invoke(&id, None, &[], CallMode::Normal).unwrap();
            let st = &p.schema.storage["items"];
            for n in [Some(1), Some(2), None] {
                let mut args = vec![index.clone()];
                args.extend(n.map(ScVal::U32));
                let action = if n.is_some() { "put" } else { "remove" };
                t.invoke(&id, Some(action), &args, CallMode::Normal)
                    .unwrap();
                let call = t.calls.last().unwrap();
                let except = |v: &ScVal| Some(storage_key(st, vec![v.clone()]).unwrap());
                assert!(unchanged(call, st, except(&index)).unwrap());
                assert!(!unchanged(call, st, except(&other)).unwrap());
                assert!(!unchanged(call, st, None).unwrap());
            }
        }
    }
}

struct Frame<'a> {
    call: &'a Call,
    state: &'a Storage,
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
    fn authorized(&self, signer: Value, args: Option<&[ScVal]>) -> bool {
        let Value::Address(Some(principal)) = signer else {
            return false;
        };
        let call = self.call;
        let target = ScAddress::Contract(call.id.clone());
        let matches_call = |inv: &SorobanAuthorizedInvocation| {
            matches!(&inv.function, SorobanAuthorizedFunction::ContractFn(f)
                if f.contract_address == target
                && f.function_name.0.as_slice() == call.name.as_bytes()
                && args.is_none_or(|expected| f.args.as_slice() == expected))
        };
        call.auth.iter().any(|(address, root)| {
            if *address != principal {
                return false;
            }
            // The source account already authorized deployment. Its own
            // constructor request is a direct child of that creation, while
            // other signers' requests are roots. Never search arbitrary callees.
            if call.deployment
                && let SorobanAuthorizedFunction::CreateContractV2HostFn(create) = &root.function
                && create.contract_id_preimage == default_preimage()
                && create.constructor_args.as_slice() == call.args
            {
                root.sub_invocations.iter().any(matches_call)
            } else {
                matches_call(root)
            }
        })
    }

    fn test(&self, id: &ClaimId, derived: bool) -> Result<Option<bool>> {
        let call = self.call;
        if id.is_denial() {
            if !call.deny_auth
                || !self
                    .method
                    .is_some_and(|m| valid_args(self.c, &call.args, &m.params))
            {
                return Ok(None);
            }
            return Ok(Some(
                !call.success
                    && call.outcome == ScVal::Error(ScError::Auth(ScErrorCode::InvalidAction)),
            ));
        }
        if !call.success {
            return Ok(None);
        }
        if let Some(term) = id.unquantified() {
            // Inference only establishes preservation from a pre-state where
            // the predicate holds. An upgrade can even change a key's type.
            let prior = Frame {
                state: &call.before,
                ..*self
            };
            if derived && !matches!(prior.boolean(term), Ok(true)) {
                return Ok(None);
            }
            return self.boolean(term).map(Some);
        }
        let check = id
            .postcondition()
            .ok_or("expected an observable condition")?;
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
                ..
            } => {
                let signer = self.eval(who)?;
                let custom = scope
                    .as_ref()
                    .map(|args| {
                        args.iter()
                            .map(|(ty, t)| self.eval(t)?.wire(ty))
                            .collect::<Result<Vec<_>>>()
                    })
                    .transpose()?;
                // The host records authorized arguments but does not distinguish
                // a full invocation from an identical custom argument tuple.
                self.authorized(signer, Some(custom.as_deref().unwrap_or(&call.args)))
            }
            ClaimKind::Unchanged {
                field: name,
                except,
            } => {
                let st = &self.c.storage[name];
                let exception = except
                    .as_ref()
                    .map(|k| storage_key(st, vec![self.eval(k)?.wire(&st.indices[0])?]))
                    .transpose()?;
                unchanged(call, st, exception)?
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
                let state = if *old { &call.before } else { self.state };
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
                    if *old { &call.before } else { self.state },
                    &call.id,
                    s,
                    keys,
                )? {
                    value if matches!(t, Term::Present { .. }) => Bool(value.is_some()),
                    Some(v) if !matches_type(self.c, v, &s.ty) => {
                        return Err(format!(
                            "expected {} in {name}, found {}",
                            s.ty,
                            format_scval(v)
                        ));
                    }
                    Some(v) => Value::from(v)?,
                    None => match t {
                        Term::Read {
                            default: Some(d), ..
                        } => self.eval(d)?,
                        _ => Address(None),
                    },
                }
            }
            Term::Authorized(who) => Bool(self.authorized(self.eval(who)?, None)),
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
        if call.success {
            count.success += 1;
        } else {
            *count
                .failures
                .entry(format!("{:?}", call.outcome))
                .or_default() += 1;
            e.hit(ClaimId::rollback());
        }
        let method = program.schema.functions.iter().find(|m| m.name == *name);
        let frame = Frame {
            call,
            state: &call.storage,
            c: &program.schema,
            method,
        };
        for (id, derived) in program.checks.applicable(name) {
            if derived && e.inferred_failure().is_some() {
                continue;
            }
            let failure = match frame.test(id, derived) {
                Ok(None) => continue,
                Ok(Some(true)) => {
                    e.hit(id.clone());
                    continue;
                }
                Ok(Some(false)) => Failure::new(
                    FailureId::Claim(name.clone(), id.clone()),
                    format!("{}: violated {}", id.method, id.statement()),
                ),
                Err(error) => format!("{name}: cannot evaluate {}: {error}", id.statement()).into(),
            };
            // Keep looking for authored detections on this call and throughout
            // the mutant's remaining examples and generated histories.
            if derived && let Some(mutation) = &mut e.mutation {
                mutation.inferred = Some(failure);
                continue;
            }
            if failure.id.is_some() {
                e.refuted = Some(id.clone());
            }
            return Err(failure);
        }
        // Reading archived entries can restore TTL even for a pure view.
        if call.success
            && let Some(f) = method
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
