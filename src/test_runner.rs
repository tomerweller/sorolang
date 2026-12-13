//! Test expressions run on the host, never in the deployed contract.
//! Compare XDR values, not object handles (even two equal strings can have
//! different handles). Each test has a separate ledger and mock registry.
use crate::{
    compile_for_protocol,
    syntax::{self, Expr},
};
use soroban_env_host::{
    AddressObject, ContractFunctionSet, Env, EnvBase, Host, HostError, Symbol, TryFromVal, Val,
    xdr::*,
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, VecDeque},
    path::Path,
    rc::Rc,
};

type Result<T> = std::result::Result<T, String>;
fn err(e: impl std::fmt::Debug) -> String {
    format!("{e:?}")
}
fn hex(text: &str) -> Result<Vec<u8>> {
    if !text.is_ascii() || !text.len().is_multiple_of(2) {
        return Err("invalid hex".into());
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).map_err(err))
        .collect()
}
fn address(id: &ContractId) -> ScVal {
    ScVal::Address(ScAddress::Contract(id.clone()))
}
fn contract(bytes: [u8; 32]) -> ContractId {
    ContractId(Hash(bytes))
}
fn vector(v: Vec<ScVal>) -> Result<ScVal> {
    Ok(ScVal::Vec(Some(v.try_into().map_err(err)?)))
}
fn symbol(s: &str) -> Result<ScVal> {
    Ok(ScVal::Symbol(ScSymbol(s.try_into().map_err(err)?)))
}
fn object(h: &Host, id: &ContractId) -> Result<AddressObject> {
    let val = Val::try_from_val(h, &address(id)).map_err(err)?;
    AddressObject::try_from(val).map_err(err)
}
fn values(h: &Host, args: &[ScVal]) -> Result<soroban_env_host::VecObject> {
    let vals = args
        .iter()
        .map(|arg| Val::try_from_val(h, arg).map_err(err))
        .collect::<Result<Vec<_>>>()?;
    h.vec_new_from_slice(&vals).map_err(err)
}
fn fresh() -> Result<Host> {
    let h = Host::test_host_with_recording_footprint();
    h.set_authorization_entries(vec![]).map_err(err)?;
    h.enable_invocation_metering();
    Ok(h)
}
fn auth_tree(inv: &SorobanAuthorizedInvocation) -> Result<ScVal> {
    let SorobanAuthorizedFunction::ContractFn(call) = &inv.function else {
        return Ok(ScVal::Bytes(
            inv.to_xdr(Limits::none())
                .map_err(err)?
                .try_into()
                .map_err(err)?,
        ));
    };
    vector(vec![
        ScVal::Address(call.contract_address.clone()),
        ScVal::Symbol(call.function_name.clone()),
        vector(call.args.to_vec())?,
        vector(
            inv.sub_invocations
                .iter()
                .map(auth_tree)
                .collect::<Result<_>>()?,
        )?,
    ])
}

struct Expected {
    method: String,
    args: Vec<ScVal>,
    result: ScVal,
}
#[derive(Default)]
struct Mock {
    calls: RefCell<VecDeque<Expected>>,
    failure: RefCell<Option<String>>,
}
impl ContractFunctionSet for Mock {
    fn call(&self, func: &Symbol, h: &Host, args: &[Val]) -> Option<Val> {
        let method = ScVal::try_from_val(h, &func.to_val()).ok()?;
        if method == symbol("__constructor").ok()? {
            return Some(Val::VOID.into());
        }
        let got = args
            .iter()
            .map(|arg| ScVal::try_from_val(h, arg))
            .collect::<std::result::Result<Vec<_>, _>>()
            .ok()?;
        if let Some(next) = self.calls.borrow_mut().pop_front()
            && method == symbol(&next.method).ok()?
            && got == next.args
        {
            if next.result == ScVal::Error(ScError::WasmVm(ScErrorCode::InvalidAction)) {
                panic!("mock contract panicked")
            }
            return Val::try_from_val(h, &next.result).ok();
        }
        *self.failure.borrow_mut() = Some(format!("unexpected mock call {method:?} {got:?}"));
        None
    }
}

struct Test<'a> {
    h: Host,
    protocol: u32,
    root: &'a Path,
    wasm: &'a [u8],
    vars: BTreeMap<String, ScVal>,
    mocks: BTreeMap<ContractId, Rc<Mock>>,
    current: ContractId,
    deployed: bool,
    events: Vec<ScVal>,
}
impl Test<'_> {
    fn install(
        &self,
        id: &ContractId,
        wasm: &[u8],
        args: &[ScVal],
    ) -> Result<std::result::Result<(), HostError>> {
        let h = &self.h;
        let hash = h
            .upload_wasm(h.bytes_new_from_slice(wasm).map_err(err)?)
            .map_err(err)?;
        let mut bytes = [0; 32];
        h.bytes_copy_to_slice(hash, 0.into(), &mut bytes)
            .map_err(err)?;
        let key = LedgerKeyContractData {
            contract: ScAddress::Contract(id.clone()),
            key: ScVal::LedgerKeyContractInstance,
            durability: ContractDataDurability::Persistent,
        };
        let entry = LedgerEntry {
            ext: LedgerEntryExt::V0,
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::ContractData(ContractDataEntry {
                ext: ExtensionPoint::V0,
                contract: key.contract.clone(),
                key: key.key.clone(),
                durability: key.durability,
                val: ScVal::ContractInstance(ScContractInstance {
                    executable: ContractExecutable::Wasm(Hash(bytes)),
                    storage: None,
                }),
            }),
        };
        let key = Rc::new(LedgerKey::ContractData(key));
        let old = h.get_ledger_entry(&key).map_err(err)?;
        let args = values(h, args)?;
        let ttl = h
            .with_ledger_info(|li| {
                Ok(li
                    .sequence_number
                    .saturating_add(li.min_persistent_entry_ttl.saturating_sub(1)))
            })
            .map_err(err)?;
        h.add_ledger_entry(&key, &Rc::new(entry), Some(ttl))
            .map_err(err)?;
        let result = h.call_constructor_for_stored_contract_unsafe(id, args);
        if result.is_err() {
            h.setup_storage_entry(key, old, soroban_env_host::storage::AccessType::ReadWrite)
                .map_err(err)?;
        }
        Ok(result)
    }
    fn dependency(&self, name: &str) -> Result<Vec<u8>> {
        let path = self.root.join(name);
        let src = std::fs::read_to_string(path).map_err(err)?;
        compile_for_protocol(&src, self.protocol)
    }
    fn invoke(
        &mut self,
        id: &ContractId,
        name: &str,
        args: &[ScVal],
        catch: bool,
    ) -> Result<ScVal> {
        let h = &self.h;
        let result = if name == "__constructor" {
            self.install(id, self.wasm, args)?.map(|_| Val::VOID.into())
        } else {
            let target = object(h, id)?;
            let args = values(h, args)?;
            if name == "__check_auth" {
                h.call_account_contract_check_auth(target, args)
            } else {
                h.call(target, Symbol::try_from_val(h, &name).map_err(err)?, args)
            }
        };
        self.events.clear();
        for e in h.get_contract_events().map_err(err)?.0 {
            if e.failed_call || e.event.type_ != ContractEventType::Contract {
                continue;
            }
            let ContractEventBody::V0(body) = e.event.body;
            let emitter = e.event.contract_id.ok_or("missing contract id")?;
            self.events.push(vector(vec![
                address(&emitter),
                vector(body.topics.to_vec())?,
                body.data,
            ])?);
        }
        match result {
            Err(e) if catch => ScVal::try_from_val(h, &Val::from(e.error)).map_err(err),
            Err(e) => Err(format!("{name}: {:?}", e.error)),
            Ok(_) if catch => Err(format!("{name} succeeded, expected failure")),
            Ok(v) => ScVal::try_from_val(h, &v).map_err(err),
        }
    }
    fn eval(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
        use ScVal::*;
        let op = e.op.as_str();
        if op == "@fails" {
            let [call] = &e.args[..] else {
                return Err("fails expects one invocation".into());
            };
            if !call.op.starts_with('@') || call.op == "@fails" {
                return Err("fails expects a contract invocation".into());
            }
            let result = self.eval(call, true)?;
            if !matches!(result, Error(_))
                || matches!(call.op.as_str(), "@error" | "@xdr" | "@try_call")
            {
                return Err("expected a failed host invocation".into());
            }
            return Ok(result);
        }
        if op == "@collect"
            && let [count, index, body] = &e.args[..]
        {
            let U32(n @ 0..=10000) = self.eval(count, false)? else {
                return Err("invalid collection size".into());
            };
            if self.vars.contains_key(&index.op) {
                return Err("duplicate index".into());
            }
            let mut items = std::vec::Vec::new();
            for i in 0..n {
                self.vars.insert(index.op.clone(), U32(i));
                items.push(self.eval(body, false)?);
            }
            self.vars.remove(&index.op);
            return vector(items);
        }
        if op == "||" && self.eval(&e.args[0], false)? == Bool(true) {
            return Ok(Bool(true));
        }
        if op == "||" {
            return self.eval(&e.args[1], false);
        }
        let args = e
            .args
            .iter()
            .map(|a| self.eval(a, false))
            .collect::<Result<std::vec::Vec<_>>>()?;
        let h = &self.h;
        match (op, args.as_slice()) {
            ("==", [a, b]) => Ok(Bool(a == b)),
            ("!=", [a, b]) => Ok(Bool(a != b)),
            (">" | "<" | ">=" | "<=", [a, b]) if a.discriminant() == b.discriminant() => {
                Ok(Bool(match op {
                    ">" => a > b,
                    "<" => a < b,
                    ">=" => a >= b,
                    _ => a <= b,
                }))
            }
            ("+", [U32(a), U32(b)]) => Ok(U32(a.checked_add(*b).ok_or("overflow")?)),
            (field, [Map(Some(m))]) if field.starts_with('.') => {
                let k = symbol(&field[1..])?;
                m.iter()
                    .find(|x| x.key == k)
                    .map(|x| x.val.clone())
                    .ok_or_else(|| format!("missing field {field}"))
            }
            ("@len", [Vec(Some(v))]) => Ok(U32(v.len() as u32)),
            ("@get", [Vec(Some(v)), U32(i)]) => v
                .get(*i as usize)
                .cloned()
                .ok_or_else(|| "index out of range".into()),
            ("@unordered", [Vec(Some(v))]) => {
                let mut items = v.to_vec();
                items.sort();
                vector(items)
            }
            ("@sample_i128", [U32(seed), U32(index)]) => {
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
            ("@entry_bytes", [key]) => {
                let key = LedgerKey::ContractData(LedgerKeyContractData {
                    contract: ScAddress::Contract(self.current.clone()),
                    key: key.clone(),
                    durability: ContractDataDurability::Persistent,
                });
                let (entry, _) = h
                    .get_ledger_entry(&Rc::new(key))
                    .map_err(err)?
                    .ok_or("missing persistent entry")?;
                Ok(U32(entry.to_xdr(Limits::none()).map_err(err)?.len() as u32))
            }
            ("@try_call", [Symbol(method), rest @ ..]) => {
                let result = h
                    .try_call(
                        object(h, &self.current)?,
                        soroban_env_host::Symbol::try_from_val(
                            h,
                            &method.to_utf8_string_lossy().as_str(),
                        )
                        .map_err(err)?,
                        values(h, rest)?,
                    )
                    .map_err(err)?;
                ScVal::try_from_val(h, &result).map_err(err)
            }
            ("!", [Bool(b)]) => Ok(Bool(!b)),
            ("true", []) => Ok(Bool(true)),
            ("false", []) => Ok(Bool(false)),
            ("unit", []) => Ok(Void),
            ("self", []) => Ok(address(&self.current)),
            ("@vec" | "@tuple", _) => vector(args),
            ("@map", _) => {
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
            ("@address", [U32(n)]) => {
                let mut id = [0; 32];
                id[28..].copy_from_slice(&n.to_be_bytes());
                Ok(address(&contract(id)))
            }
            ("@address", [String(s)]) => Ok(address(&contract(
                hex(&s.to_utf8_string_lossy())?.try_into().map_err(err)?,
            ))),
            ("@hex", [String(s)]) => Ok(Bytes(
                hex(&s.to_utf8_string_lossy())?.try_into().map_err(err)?,
            )),
            ("@xdr", [String(s)]) => {
                ScVal::from_xdr(hex(&s.to_utf8_string_lossy())?, Limits::none()).map_err(err)
            }
            ("@to_xdr", [v]) => Ok(Bytes(
                v.to_xdr(Limits::none())
                    .map_err(err)?
                    .try_into()
                    .map_err(err)?,
            )),
            ("@error", [U32(n)]) => Ok(Error(ScError::Contract(*n))),
            ("@events", []) => vector(self.events.clone()),
            ("@logs", []) => {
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
            ("@debug", []) => {
                h.enable_debug().map_err(err)?;
                Ok(Void)
            }
            ("@diagnostic", [String(needle)]) => {
                let needle = needle.to_utf8_string_lossy();
                Ok(Bool(
                    h.get_diagnostic_events()
                        .map_err(err)?
                        .0
                        .iter()
                        .any(|event| event.to_string().contains(&needle)),
                ))
            }
            ("@auths", []) => vector(
                h.get_authenticated_authorizations()
                    .map_err(err)?
                    .into_iter()
                    .map(|(a, i)| vector(vec![Address(a), auth_tree(&i)?]))
                    .collect::<Result<_>>()?,
            ),
            ("@ttl_limits", [U32(p), U32(t), U32(max)]) => {
                h.with_mut_ledger_info(|li| {
                    li.min_persistent_entry_ttl = *p;
                    li.min_temp_entry_ttl = *t;
                    li.max_entry_ttl = *max
                })
                .map_err(err)?;
                Ok(Void)
            }
            ("@ttl", []) => {
                let live = h
                    .get_contract_instance_live_until_ledger(object(h, &self.current)?)
                    .map_err(err)?;
                Ok(U32(live.saturating_sub(
                    h.get_ledger_sequence().map_err(err)?.into(),
                )))
            }
            ("@resources", [Symbol(field)]) => {
                let r = h
                    .get_last_invocation_resources()
                    .ok_or("no metered invocation")?;
                Ok(U32(match field.to_utf8_string_lossy().as_str() {
                    "write_entries" => r.write_entries,
                    "write_bytes" => r.write_bytes,
                    "disk_read_bytes" => r.disk_read_bytes,
                    _ => return Err("unknown resource".into()),
                }))
            }
            ("@reset", []) => {
                self.verify_mocks()?;
                self.h = fresh()?;
                self.deployed = false;
                self.events.clear();
                self.mocks.clear();
                Ok(Void)
            }
            ("@unlimited", []) => {
                h.set_invocation_resource_limits(None).map_err(err)?;
                Ok(Void)
            }
            ("@ledger", [U32(seq), U64(time)]) => {
                h.with_mut_ledger_info(|li| {
                    li.sequence_number = *seq;
                    li.timestamp = *time;
                })
                .map_err(err)?;
                Ok(Void)
            }
            ("@mock_auth", []) => {
                h.switch_to_recording_auth(false).map_err(err)?;
                Ok(Void)
            }
            ("@no_auth", []) => {
                h.set_authorization_entries(vec![]).map_err(err)?;
                Ok(Void)
            }
            ("@auth_entries", _) => {
                let entries = args
                    .iter()
                    .map(|v| match v {
                        Bytes(b) => {
                            SorobanAuthorizationEntry::from_xdr(b.as_slice(), Limits::none())
                                .map_err(err)
                        }
                        _ => Err("expected encoded authorization entry".into()),
                    })
                    .collect::<Result<_>>()?;
                h.set_authorization_entries(entries).map_err(err)?;
                Ok(Void)
            }
            ("@store" | "@erase" | "@read" | "@has" | "@ttl", [Symbol(kind), key, tail @ ..]) => {
                let ty = match kind.to_utf8_string_lossy().as_str() {
                    "Instance" => soroban_env_host::StorageType::Instance,
                    "Persistent" => soroban_env_host::StorageType::Persistent,
                    "Temporary" => soroban_env_host::StorageType::Temporary,
                    _ => return Err("unknown storage kind".into()),
                };
                let key = Val::try_from_val(h, key).map_err(err)?;
                let value = tail
                    .first()
                    .map(|v| Val::try_from_val(h, v))
                    .transpose()
                    .map_err(err)?;
                let result = h.with_test_contract_frame(
                    self.current.clone(),
                    soroban_env_host::Symbol::try_from_val(h, &"fixture").map_err(err)?,
                    || match (op, value) {
                        ("@store", Some(v)) => h.put_contract_data(key, v, ty).map(Into::into),
                        ("@erase", None) => h.del_contract_data(key, ty).map(Into::into),
                        ("@has", None) => h.has_contract_data(key, ty).map(Into::into),
                        ("@ttl", None) => Ok(h
                            .get_contract_data_live_until_ledger(key, ty)?
                            .saturating_sub(h.get_ledger_sequence()?.into())
                            .into()),
                        ("@read", None) if h.has_contract_data(key, ty)?.into() => {
                            h.get_contract_data(key, ty)
                        }
                        ("@read", None) => Ok(Val::VOID.into()),
                        _ => Err(soroban_env_host::Error::from_contract_error(0).into()),
                    },
                );
                let v = match result {
                    Err(e) if catch => e.error.into(),
                    Ok(_) if catch => return Err("storage operation succeeded".into()),
                    other => other.map_err(err)?,
                };
                ScVal::try_from_val(h, &v).map_err(err)
            }
            ("@target", [Address(ScAddress::Contract(id))]) => {
                self.current = id.clone();
                let key = LedgerKey::ContractData(LedgerKeyContractData {
                    contract: ScAddress::Contract(id.clone()),
                    key: ScVal::LedgerKeyContractInstance,
                    durability: ContractDataDurability::Persistent,
                });
                self.deployed = h.get_ledger_entry(&Rc::new(key)).map_err(err)?.is_some();
                Ok(Void)
            }
            ("@wasm_hash", [String(path)]) => {
                let wasm = self.dependency(&path.to_utf8_string_lossy())?;
                let hash = h
                    .upload_wasm(h.bytes_new_from_slice(&wasm).map_err(err)?)
                    .map_err(err)?;
                ScVal::try_from_val(h, &hash.to_val()).map_err(err)
            }
            (
                "@mock",
                [
                    Address(ScAddress::Contract(id)),
                    Symbol(method),
                    Vec(Some(v)),
                    result,
                ],
            ) => {
                if !self.mocks.contains_key(id) {
                    let mock = Rc::new(Mock::default());
                    h.register_test_contract(object(h, id)?, mock.clone())
                        .map_err(err)?;
                    self.mocks.insert(id.clone(), mock);
                }
                self.mocks[id].calls.borrow_mut().push_back(Expected {
                    method: method.to_utf8_string_lossy(),
                    args: v.to_vec(),
                    result: result.clone(),
                });
                Ok(Void)
            }
            ("@asset", [Bytes(b), rest @ ..]) => {
                let flags = match rest {
                    [] => 0,
                    [U32(f)] => *f,
                    _ => return Err("expected issuer flags".into()),
                };
                if let Asset::CreditAlphanum4(asset) =
                    Asset::from_xdr(b.as_slice(), Limits::none()).map_err(err)?
                {
                    let key = LedgerKey::Account(LedgerKeyAccount {
                        account_id: asset.issuer.clone(),
                    });
                    let account = AccountEntry {
                        account_id: asset.issuer,
                        balance: 0,
                        flags,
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
            ("@deploy", [Address(ScAddress::Contract(id)), String(path), rest @ ..]) => {
                let wasm = if path.to_utf8_string_lossy() == "self" {
                    self.wasm.to_vec()
                } else {
                    self.dependency(&path.to_utf8_string_lossy())?
                };
                self.install(id, &wasm, rest)?.map_err(err)?;
                if *id == self.current {
                    self.deployed = true
                }
                Ok(Void)
            }
            ("@init_at", [Address(ScAddress::Contract(id)), rest @ ..]) => {
                self.current = id.clone();
                let val = self.invoke(id, "__constructor", rest, catch)?;
                self.deployed = !catch;
                Ok(val)
            }
            ("@invoke_at", [Address(ScAddress::Contract(id)), Symbol(method), rest @ ..]) => {
                self.invoke(id, &method.to_utf8_string_lossy(), rest, catch)
            }
            ("@init", _) => {
                let v = self.invoke(&self.current.clone(), "__constructor", &args, catch)?;
                self.deployed = !catch;
                Ok(v)
            }
            _ if op.starts_with('@') => {
                let id = self.current.clone();
                if !self.deployed {
                    self.invoke(&id, "__constructor", &[], false)?;
                    self.deployed = true;
                }
                self.invoke(&id, &op[1..], &args, catch)
            }
            _ if op.starts_with('"') => Ok(String(ScString(
                op.trim_matches('"').try_into().map_err(err)?,
            ))),
            _ if op.starts_with('\'') => symbol(op.trim_matches('\'')),
            _ if op.starts_with(|c: char| c.is_ascii_digit()) => {
                let n = op.replace('_', "");
                if let Some(n) = n.strip_suffix("i128") {
                    let n = n.parse::<i128>().map_err(err)?;
                    return Ok(I128(Int128Parts {
                        hi: (n >> 64) as i64,
                        lo: n as u64,
                    }));
                }
                if let Some(n) = n.strip_suffix("u64") {
                    return Ok(U64(n.parse().map_err(err)?));
                }
                if let Some(n) = n.strip_suffix("i32") {
                    return Ok(I32(n.parse().map_err(err)?));
                }
                Ok(U32(n.trim_end_matches("u32").parse().map_err(err)?))
            }
            _ => self
                .vars
                .get(op)
                .cloned()
                .ok_or_else(|| format!("unknown test expression {op}")),
        }
    }
    fn step(&mut self, s: &Expr) -> Result<()> {
        let e = &s.args[0];
        if let Some(index) = s.op.strip_prefix("for:") {
            let ScVal::U32(n @ 1..=10000) = self.eval(e, false)? else {
                return Err("test loop count must be 1..10000".into());
            };
            let outer = self.vars.clone();
            for i in 0..n {
                self.vars = outer.clone();
                self.vars.insert(index.to_owned(), ScVal::U32(i));
                for step in &s.args[1..] {
                    self.step(step).map_err(|e| format!("{index}={i}: {e}"))?
                }
            }
            self.vars = outer;
            return Ok(());
        }
        if s.op == "assert" && e.op == "==" {
            let actual = self.eval(&e.args[0], false)?;
            let expected = self.eval(&e.args[1], false)?;
            if actual != expected {
                return Err(format!(
                    "{} returned {actual:?}, expected {expected:?}",
                    e.args[0].op
                ));
            }
            return Ok(());
        }
        let v = self.eval(e, false)?;
        if let Some(name) = s.op.strip_prefix("let:") {
            if self.vars.insert(name.into(), v).is_some() {
                return Err(format!("duplicate binding {name}"));
            }
        } else if s.op == "assert" && v != ScVal::Bool(true) {
            return Err(format!("assertion failed: {v:?}"));
        }
        Ok(())
    }
    fn verify_mocks(&self) -> Result<()> {
        for m in self.mocks.values() {
            if let Some(failure) = m.failure.borrow().as_ref() {
                return Err(failure.clone());
            }
            if !m.calls.borrow().is_empty() {
                return Err("unused mock expectations".into());
            }
        }
        Ok(())
    }
}
/// Execute inline tests on fresh local hosts using protocol 30.
/// Dependency paths are relative to the working directory. Returns the number
/// of tests on success, or an error if none were supplied or any failed.
pub fn run_tests(src: &str) -> Result<usize> {
    run(src, Path::new("."), 30).map(|tests| tests.len())
}
/// Run a contract's tests as `soro test` does and return the passing count.
/// Pass the contract path, not its optional `.test.soro` companion. See
/// [`run_named_tests`] for file discovery and protocol selection.
pub fn run_test_file(path: &Path) -> Result<usize> {
    run_named_tests(path).map(|tests| tests.len())
}
/// Run inline tests followed by tests in the sibling `name.test.soro` file.
/// A first line of `protocol 28` in the companion selects that target for
/// the suite; otherwise the target is 30. Dependencies resolve relative to
/// the contract file. Returns test names in execution order on success.
/// Missing tests, compilation errors and failed cases return an error.
pub fn run_named_tests(path: &Path) -> Result<Vec<String>> {
    let mut src = std::fs::read_to_string(path).map_err(err)?;
    let tests = path.with_extension("test.soro");
    let mut protocol = 30;
    if tests.try_exists().map_err(err)? {
        let sidecar = std::fs::read_to_string(tests).map_err(err)?;
        let sidecar = if let Some(body) = sidecar.strip_prefix("protocol 28\n") {
            protocol = 28;
            body
        } else {
            &sidecar
        };
        src.push('\n');
        src.push_str(sidecar);
    }
    run(&src, path.parent().unwrap_or(Path::new(".")), protocol)
}
fn run(src: &str, root: &Path, protocol: u32) -> Result<Vec<String>> {
    let mut profiles = BTreeMap::new();
    let tokens = syntax::lex(src).map_err(err)?;
    let mut bounds = vec![];
    let mut depth = 0i32;
    for (tok, pos) in tokens {
        match tok {
            "{" => depth += 1,
            "}" => depth -= 1,
            "fixture" if depth == 0 => bounds.push(pos),
            _ => {}
        }
    }
    bounds.push(src.len());
    let full = src;
    let src = &full[..bounds[0]];
    for pair in bounds.windows(2) {
        let part = &full[pair[0] + "fixture".len()..pair[1]];
        let mut base = syntax::parse(src).map_err(err)?;
        let mut body = String::new();
        for line in part.lines() {
            if let Some(name) = line.trim().strip_prefix("expose ") {
                let f = base
                    .functions
                    .iter_mut()
                    .find(|f| f.name == name)
                    .ok_or_else(|| format!("unknown test export {name}"))?;
                f.public = true;
            } else {
                body.push_str(line);
                body.push('\n')
            }
        }
        let fixture = syntax::parse(&format!("contract {body}")).map_err(err)?;
        for f in fixture.functions {
            base.functions.retain(|old| old.name != f.name);
            base.functions.push(f);
        }
        base.storage.extend(fixture.storage);
        base.errors.extend(fixture.errors);
        base.records.extend(fixture.records);
        base.enums.extend(fixture.enums);
        base.schemas.extend(fixture.schemas);
        let ir = crate::modules::expand(base)
            .and_then(crate::ir::check)
            .map_err(err)?;
        if profiles
            .insert(
                fixture.name,
                crate::backend::emit(&ir, protocol).map_err(err)?,
            )
            .is_some()
        {
            return Err("duplicate fixture".into());
        }
    }
    let wasm = compile_for_protocol(src, protocol)?;
    let c = syntax::parse(src).map_err(err)?;
    let count = c.tests.len();
    if count == 0 {
        return Err("no test blocks found".into());
    }
    let mut errors = vec![];
    let mut names = vec![];
    for (name, mut checks) in c.tests {
        names.push(name.trim_matches('"').to_owned());
        let mut wasm = &wasm;
        if checks[0].op == "do" && checks[0].args[0].op == "@profile" {
            let profile = checks.remove(0);
            let [key] = profile.args[0].args.as_slice() else {
                return Err("expected fixture name".into());
            };
            wasm = profiles
                .get(key.op.trim_matches('"'))
                .ok_or_else(|| format!("unknown fixture {}", key.op))?;
        }
        let h = fresh()?;
        let mut t = Test {
            h,
            protocol,
            root,
            wasm,
            current: contract([0xff; 32]),
            vars: BTreeMap::new(),
            mocks: BTreeMap::new(),
            deployed: false,
            events: vec![],
        };
        let result = checks.iter().try_for_each(|s| {
            t.step(s)
                .map_err(|e| format!("{name} line {}: {e}", src[..s.at].lines().count()))
        });
        if let Err(e) = result {
            errors.push(e);
            continue;
        }
        if let Err(e) = t.verify_mocks() {
            errors.push(format!("{name}: {e}"))
        }
    }
    if errors.is_empty() {
        Ok(names)
    } else {
        Err(errors.join("\n"))
    }
}
