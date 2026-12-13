use super::*;
impl Test<'_> {
    pub(super) fn eval(&mut self, e: &Expr, catch: bool) -> Result<ScVal> {
        use ScVal::*;
        let op = e.op.as_str();
        if op == helper::fails {
            let [call] = &e.args[..] else {
                return Err("fails expects one invocation".into());
            };
            if !call.op.starts_with('@') || call.op == helper::fails {
                return Err("fails expects a contract invocation".into());
            }
            let result = self.eval(call, true)?;
            if !matches!(result, Error(_))
                || matches!(
                    call.op.as_str(),
                    helper::error | helper::xdr | helper::try_call
                )
            {
                return Err("expected a failed host invocation".into());
            }
            return Ok(result);
        }
        if op == helper::collect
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
            (helper::len, [Vec(Some(v))]) => Ok(U32(v.len() as u32)),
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
                Ok(U32(entry.to_xdr(Limits::none()).map_err(err)?.len() as u32))
            }
            (helper::try_call, [Symbol(method), rest @ ..]) => {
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
            (helper::vec | helper::tuple, _) => vector(args),
            (helper::map, _) => {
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
                ScVal::from_xdr(hex(&s.to_utf8_string_lossy())?, Limits::none()).map_err(err)
            }
            (helper::to_xdr, [v]) => Ok(Bytes(
                v.to_xdr(Limits::none())
                    .map_err(err)?
                    .try_into()
                    .map_err(err)?,
            )),
            (helper::error, [U32(n)]) => Ok(Error(ScError::Contract(*n))),
            (helper::events, []) => vector(self.events.clone()),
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
            (helper::auths, []) => vector(
                h.get_authenticated_authorizations()
                    .map_err(err)?
                    .into_iter()
                    .map(|(a, i)| vector(vec![Address(a), auth_tree(&i)?]))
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
            (helper::reset, []) => {
                self.verify_mocks()?;
                self.h = fresh()?;
                self.deployed = false;
                self.events.clear();
                self.mocks.clear();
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
            (helper::mock_auth, []) => {
                h.switch_to_recording_auth(false).map_err(err)?;
                Ok(Void)
            }
            (helper::no_auth, []) => {
                h.set_authorization_entries(vec![]).map_err(err)?;
                Ok(Void)
            }
            (helper::auth_entries, _) => {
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
            (
                helper::store | helper::erase | helper::read | helper::has | helper::ttl,
                [Symbol(kind), key, tail @ ..],
            ) => {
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
                        (helper::store, Some(v)) => h.put_contract_data(key, v, ty).map(Into::into),
                        (helper::erase, None) => h.del_contract_data(key, ty).map(Into::into),
                        (helper::has, None) => h.has_contract_data(key, ty).map(Into::into),
                        (helper::ttl, None) => Ok(h
                            .get_contract_data_live_until_ledger(key, ty)?
                            .saturating_sub(h.get_ledger_sequence()?.into())
                            .into()),
                        (helper::read, None) if h.has_contract_data(key, ty)?.into() => {
                            h.get_contract_data(key, ty)
                        }
                        (helper::read, None) => Ok(Val::VOID.into()),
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
            (helper::target, [Address(ScAddress::Contract(id))]) => {
                self.current = id.clone();
                let key = LedgerKey::ContractData(LedgerKeyContractData {
                    contract: ScAddress::Contract(id.clone()),
                    key: ScVal::LedgerKeyContractInstance,
                    durability: ContractDataDurability::Persistent,
                });
                self.deployed = h.get_ledger_entry(&Rc::new(key)).map_err(err)?.is_some();
                Ok(Void)
            }
            (helper::wasm_hash, [String(path)]) => {
                let wasm = self.dependency(&path.to_utf8_string_lossy())?;
                let hash = h
                    .upload_wasm(h.bytes_new_from_slice(&wasm).map_err(err)?)
                    .map_err(err)?;
                ScVal::try_from_val(h, &hash.to_val()).map_err(err)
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
            (helper::asset, [Bytes(b), rest @ ..]) => {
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
            (helper::deploy, [Address(ScAddress::Contract(id)), String(path), rest @ ..]) => {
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
            (helper::init_at, [Address(ScAddress::Contract(id)), rest @ ..]) => {
                self.current = id.clone();
                let val = self.invoke(id, "__constructor", rest, catch)?;
                self.deployed = !catch;
                Ok(val)
            }
            (helper::invoke_at, [Address(ScAddress::Contract(id)), Symbol(method), rest @ ..]) => {
                self.invoke(id, &method.to_utf8_string_lossy(), rest, catch)
            }
            (helper::init, _) => {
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
}
