//! Host instrumentation exposed to `soro-conformance` under `meter-harness`.
#![allow(missing_docs)]

use super::resources::costs;
use super::*;
use serde::Serialize;
use std::sync::Arc;

pub use super::resources::costs as invocation_costs;
pub use super::trace::{Call, Code, Snapshot, Storage, snapshot};
pub use super::{
    CallMode, InvocationTracker, Program, Test, XDR_LIMITS, address, compile_contract, contract,
    default_contract_id, default_deployer, default_preimage, err, format_scval, format_scvals,
    fresh, instance_key, object, read_suite, symbol, values, vector,
};

// Optional evidence at the same two snapshot boundaries as the paired meter.
// Keep owned values, not extra references to host objects across a call.
pub type RawLedger = Vec<(LedgerKey, Option<(LedgerEntry, Option<u32>)>)>;

#[derive(Default)]
pub struct RawInvocation {
    pub before: RawLedger,
    pub after: RawLedger,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    pub exceeded: Option<[bool; 4]>,
    pub diagnostics: Vec<(ContractEvent, bool)>,
}

impl Call {
    /// Render a mismatching observation only after comparing the original typed data.
    pub fn describe(&self, field: &str) -> String {
        let value = match field {
            "auth" => auths(&self.auth, None).and_then(Binding::value),
            "events" => return format_scvals(&self.events),
            _ => self.observed(field),
        };
        value.map(|v| format_scval(&v)).unwrap_or_else(|e| e)
    }
}

pub fn xdr(value: &impl WriteXdr) -> String {
    value.to_xdr_base64(Limits::none()).unwrap()
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Inputs {
    // The evidence schema stores the 32-byte contract ID as hex.
    #[serde(serialize_with = "serialize_target")]
    pub target: ContractId,
    pub ledger: u32,
    pub timestamp: u64,
    pub protocol: u32,
    /// Minimum persistent, minimum temporary and maximum TTL, in ledgers.
    pub ttl_limits: [u32; 3],
    pub limits: Option<[u64; 2]>,
    pub args: String,
    pub mocks: Vec<String>,
    pub auth_mode: &'static str,
    pub auth_entries: Vec<String>,
}

fn serialize_target<S: serde::Serializer>(
    id: &ContractId,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error> {
    serializer.collect_str(&id.0)
}

impl Inputs {
    // Preserve the arguments before any executable-role normalization,
    // including each side's own upgrade hash and queued mock responses.
    pub fn capture(test: &Test, id: &ContractId, args: &[ScVal]) -> Self {
        let info = test.h.with_ledger_info(|info| Ok(info.clone())).unwrap();
        let mut mocks = Vec::new();
        if test.paired_meter {
            for (target, mock) in &test.mocks {
                for call in mock.calls.borrow().iter() {
                    mocks.push(xdr(&vector(vec![
                        address(target),
                        symbol(&call.method).unwrap(),
                        vector(call.args.clone()).unwrap(),
                        call.result.clone(),
                    ])
                    .unwrap()));
                }
            }
        }
        Self {
            target: id.clone(),
            ledger: info.sequence_number,
            timestamp: info.timestamp,
            protocol: info.protocol_version,
            ttl_limits: [
                info.min_persistent_entry_ttl,
                info.min_temp_entry_ttl,
                info.max_entry_ttl,
            ],
            limits: None,
            args: xdr(&vector(args.to_vec()).unwrap()),
            mocks,
            auth_mode: if test.tracker.recording.get() {
                "recording"
            } else {
                "enforcing"
            },
            auth_entries: test.tracker.entries.borrow().clone(),
        }
    }

    // CreateContractV2 temporarily records source-account authorization.
    // Enforcing callers allow only root auth; mock auth also records children.
    pub fn source_deployment(&mut self) {
        if self.auth_mode == "enforcing" {
            self.auth_mode = "recording_root";
            self.auth_entries.clear();
        }
    }

    // Immediately after reset(), consumption is zero and limits are unchanged.
    pub fn with_limits(mut self, h: &Host) -> Self {
        let b = h.budget_cloned();
        let limits = [
            b.get_cpu_insns_remaining().unwrap(),
            b.get_mem_bytes_remaining().unwrap(),
        ];
        self.limits = (limits != [u64::MAX; 2]).then_some(limits);
        self
    }
}

pub type Entry = (String, String, Option<u32>);

// Long traces retain both hosts until comparison. Keep only the last typed
// snapshot per host and share unchanged XDR entries across boundaries.
#[derive(Default)]
pub struct Entries(BTreeMap<LedgerKey, (ScVal, Option<u32>, Arc<Entry>)>);

impl Entries {
    pub fn capture(&mut self, state: &mut Stored) {
        let storage = std::mem::take(&mut **state);
        let mut entries = Vec::with_capacity(storage.len());
        self.0 = storage
            .into_iter()
            .map(|(k, (v, ttl))| {
                let entry = match self.0.get(&k) {
                    Some((old, end, entry)) if *old == v && *end == ttl => entry.clone(),
                    _ => Arc::new((xdr(&k), xdr(&v), ttl)),
                };
                entries.push(entry.clone());
                (k, (v, ttl, entry))
            })
            .collect();
        *state = Stored::Packed(entries, Default::default());
    }
}

// Specialized checks (e.g. factory child TTLs) also need typed ledger
// access. Materialize on demand and invalidate the encoding on mutation.
#[derive(Debug, Clone)]
pub enum Stored {
    Raw(Storage),
    Packed(Vec<Arc<Entry>>, std::sync::OnceLock<Storage>),
}

impl PartialEq for Stored {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Packed(a, _), Self::Packed(b, _)) => a == b,
            _ => **self == **other,
        }
    }
}

impl std::ops::Deref for Stored {
    type Target = Storage;
    fn deref(&self) -> &Storage {
        match self {
            Self::Raw(map) => map,
            Self::Packed(entries, map) => map.get_or_init(|| {
                entries
                    .iter()
                    .map(|entry| {
                        let (k, v, ttl) = entry.as_ref();
                        (
                            LedgerKey::from_xdr_base64(k, Limits::none()).unwrap(),
                            (ScVal::from_xdr_base64(v, Limits::none()).unwrap(), *ttl),
                        )
                    })
                    .collect()
            }),
        }
    }
}

impl std::ops::DerefMut for Stored {
    fn deref_mut(&mut self) -> &mut Storage {
        if let Self::Packed(..) = self {
            *self = Self::Raw((**self).clone());
        }
        let Self::Raw(map) = self else { unreachable!() };
        map
    }
}

impl Stored {
    pub fn raw_entries(&self) -> Vec<Arc<Entry>> {
        match self {
            Self::Packed(entries, _) => entries.clone(),
            Self::Raw(storage) => storage
                .iter()
                .map(|(k, (v, ttl))| Arc::new((xdr(k), xdr(v), *ttl)))
                .collect(),
        }
    }
}

pub struct Nested {
    pub depth: usize,
    pub identity: (ContractId, ScSymbol),
    pub caller: Option<ContractId>,
    pub data: ScVal,
    pub outcome: ScVal,
    // The host records fn_call in the caller's frame. A caught error
    // can have rolled_back=false; a successful child can be rolled back.
    pub rolled_back: bool,
    pub counters: [i64; 16],
}

impl Nested {
    pub fn invocation(&self) -> impl std::fmt::Debug + PartialEq + '_ {
        (
            &self.identity,
            self.depth,
            &self.caller,
            &self.data,
            &self.outcome,
            self.rolled_back,
        )
    }

    // Host 30.0.1 emits fn_return after a normal return. For a rejection
    // it reports the error at the call boundary in the caller instead.
    // Ignore internal diagnostics, e.g. a trap while evaluating the callee.
    fn finish(&mut self, event: ContractEvent, rolled_back: bool) -> Result<bool> {
        let ContractEventBody::V0(body) = event.body;
        let [ScVal::Symbol(tag), detail] = body.topics.as_slice() else {
            return Ok(false);
        };
        let (target, method) = &self.identity;
        let outcome = match (tag.0.as_slice(), detail, body.data) {
            (b"fn_return", ScVal::Symbol(name), value) => {
                if event.contract_id.as_ref() != Some(target) || name != method {
                    return Err("fn_return disagrees with nested call".into());
                }
                value
            }
            (b"error", ScVal::Error(error), ScVal::Vec(Some(data))) => {
                let error = match data.as_slice() {
                    [
                        ScVal::String(message),
                        ScVal::Symbol(name),
                        ScVal::Vec(Some(args)),
                    ] if matches!(
                        message.0.as_slice(),
                        b"contract call failed" | b"contract try_call failed"
                    ) =>
                    {
                        let delivered = match args.as_slice() {
                            [] => &ScVal::Void,
                            [one] => one,
                            _ => &data[2],
                        };
                        if name != method || delivered != &self.data {
                            return Err("error disagrees with nested call".into());
                        }
                        error
                    }
                    [ScVal::String(message), ScVal::Error(original)]
                        if message.0.as_slice()
                            == b"constructor invocation has failed with error"
                            && method.0.as_slice() == b"__constructor" =>
                    {
                        original
                    }
                    _ => return Ok(false),
                };
                if event.contract_id != self.caller {
                    return Err("wrong caller for nested error".into());
                }
                ScVal::Error(error.clone())
            }
            _ => return Ok(false),
        };
        if self.rolled_back != rolled_back {
            return Err("inconsistent rollback for nested call".into());
        }
        self.outcome = outcome;
        Ok(true)
    }
}

pub fn frame_identity(topics: &[ScVal]) -> Result<(ContractId, ScSymbol)> {
    let [_, ScVal::Bytes(bytes), ScVal::Symbol(method)] = topics else {
        return Err("malformed fn_call identity".into());
    };
    if method.0.is_empty() {
        return Err("missing fn_call method".into());
    }
    let hash = bytes.0.as_slice().try_into().map_err(err)?;
    Ok((ContractId(Hash(hash)), method.clone()))
}

pub fn nested(host: &Host) -> Result<Vec<Nested>> {
    nested_observed(host, |_, _| {})
}

pub fn nested_observed(
    host: &Host,
    mut observe: impl FnMut(&ContractEvent, bool),
) -> Result<Vec<Nested>> {
    let tree = host
        .get_detailed_last_invocation_resources()
        .ok_or("missing graph meter")?;
    // Like the account probe, obtain the private meter enum on an isolated
    // empty ledger. Neither diagnostic text nor method names identify a role.
    let expected = |(id, method): &(ContractId, ScSymbol)| {
        let h = fresh()?;
        h.enable_debug().map_err(err)?;
        let name = method.to_utf8_string_lossy();
        let _ = h.call(
            object(&h, id)?,
            Symbol::try_from_val(&h, &name.as_str()).map_err(err)?,
            values(&h, &[])?,
        );
        h.get_detailed_last_invocation_resources()
            .ok_or_else(|| String::from("missing meter identity"))
    };
    let mut pending: Vec<_> = tree
        .sub_call_resources
        .iter()
        .rev()
        .map(|c| (1, c))
        .collect();
    let mut result: Vec<Nested> = vec![];
    let mut active: Vec<usize> = vec![];
    let mut root = None;
    let tag = symbol("fn_call")?;
    for e in host.get_diagnostic_events().map_err(err)?.0 {
        observe(&e.event, e.failed_call);
        let ContractEventBody::V0(body) = &e.event.body;
        if body.topics.first() != Some(&tag) {
            if let Some(&index) = active.last()
                && result[index].finish(e.event, e.failed_call)?
            {
                active.pop();
            }
            continue;
        }
        let identity = frame_identity(body.topics.as_slice())?;
        let meter = expected(&identity)?;
        // A direct invocation has a root fn_call. A host deployment
        // starts with the constructor child instead.
        if result.is_empty() && root.is_none() && meter.invocation == tree.invocation {
            root = Some(identity.0);
            continue;
        }
        let (depth, node) = pending.pop().ok_or("unmetered nested fn_call")?;
        pending.extend(
            node.sub_call_resources
                .iter()
                .rev()
                .map(|child| (depth + 1, child)),
        );
        let r = &node.resources;
        let index = result.len();
        let caller = e.event.contract_id;
        let ContractEventBody::V0(body) = e.event.body;
        let target = || format!("{}:{}", identity.0, identity.1.to_utf8_string_lossy());
        if r.instructions <= 0 {
            return Err(format!("incomplete nested meter #{index}: {}", target()));
        }
        // The fee estimate uses the host's conversion. Retain signed raw
        // deltas (a subcall can shrink an earlier write) for the cost gates.
        let mut counters = costs(&r.clone().into());
        counters[2..8].copy_from_slice(&[
            r.disk_read_entries.into(),
            r.memory_read_entries.into(),
            r.write_entries.into(),
            r.disk_read_bytes.into(),
            r.write_bytes.into(),
            r.contract_events_size_bytes.into(),
        ]);
        counters[9] = r.persistent_entry_rent_bumps.into();
        counters[11] = r.temporary_entry_rent_bumps.into();
        let parent = active
            .last()
            .map(|&i| &result[i].identity.0)
            .or(root.as_ref());
        if depth != active.len() + 1 || caller.as_ref() != parent {
            return Err(format!(
                "wrong or missing caller for nested #{index}: {}",
                target()
            ));
        }
        if meter.invocation != node.invocation {
            return Err(format!(
                "fn_call and meter disagree for nested #{index}: {}",
                target()
            ));
        }
        active.push(index);
        result.push(Nested {
            depth,
            identity,
            caller,
            data: body.data,
            outcome: ScVal::Void, // Replaced by finish before the frame can be popped.
            rolled_back: e.failed_call,
            counters,
        });
    }
    if !pending.is_empty() || !active.is_empty() {
        return Err("incomplete nested call or return diagnostics".into());
    }
    Ok(result)
}

pub fn callback_resources(
    h: &Host,
    account: &ContractId,
    probe: &ContractId,
    args: &[ScVal],
) -> Result<soroban_env_host::InvocationResources> {
    if args != [address(account)] || account == probe {
        return Err("wrong probe account".into());
    }
    let tree = h
        .get_detailed_last_invocation_resources()
        .ok_or("missing probe meter")?;
    // The SDK exposes the invocation field but not its enum. Obtain the
    // expected typed identities on an isolated empty host; the attempted
    // invocations fail there and cannot affect either measured ledger.
    let oracle = fresh()?;
    oracle.enable_debug().map_err(err)?;
    let _ = oracle.call(
        object(&oracle, probe)?,
        Symbol::try_from_val(&oracle, &"protected").map_err(err)?,
        values(&oracle, args)?,
    );
    let envelope = oracle
        .get_detailed_last_invocation_resources()
        .ok_or("missing probe identity")?;
    let _ =
        oracle.call_account_contract_check_auth(object(&oracle, account)?, values(&oracle, &[])?);
    let expected = oracle
        .get_detailed_last_invocation_resources()
        .ok_or("missing callback identity")?;
    let [child] = tree.sub_call_resources.as_slice() else {
        return Err("expected exactly one account callback".into());
    };
    if tree.invocation != envelope.invocation || child.invocation != expected.invocation {
        return Err("wrong probe or callback identity".into());
    }
    let r = &child.resources;
    // InvocationResources conversion clamps signed subcall deltas. Reject
    // negative deltas instead of reporting a cheaper or identical operation.
    if [
        r.disk_read_entries,
        r.memory_read_entries,
        r.write_entries,
        r.disk_read_bytes,
        r.write_bytes,
        r.contract_events_size_bytes,
        r.persistent_entry_rent_bumps,
        r.temporary_entry_rent_bumps,
    ]
    .into_iter()
    .any(|v| v < 0)
        || r.instructions <= 0
        || r.mem_bytes <= 0
        || r.instructions >= tree.resources.instructions
        || r.mem_bytes >= tree.resources.mem_bytes
    {
        return Err("invalid callback meter".into());
    }
    Ok(r.clone().into())
}
