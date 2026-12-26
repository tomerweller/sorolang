//! Invocation snapshots and call records shared by the test runner and verifier.
use super::*;

pub type Storage = BTreeMap<LedgerKey, (ScVal, Option<u32>)>;
#[cfg(feature = "meter-harness")]
pub use super::harness::Stored;
#[cfg(not(feature = "meter-harness"))]
pub type Stored = Storage;
pub type Code = BTreeMap<Option<Hash>, Option<u32>>;

pub struct Snapshot {
    pub implementation: Option<Hash>,
    pub storage: Stored,
    pub code: Code,
}

pub struct Call {
    #[cfg(feature = "meter-harness")]
    pub expectation: (usize, String),
    #[cfg(feature = "meter-harness")]
    pub inputs: super::harness::Inputs,
    #[cfg(feature = "meter-harness")]
    pub exceeded: [bool; 4],
    #[cfg(feature = "meter-harness")]
    pub nested: Vec<super::harness::Nested>,
    #[cfg(feature = "meter-harness")]
    pub callback: Option<soroban_env_host::InvocationResources>,
    #[cfg(feature = "meter-harness")]
    pub resources: Option<soroban_env_host::InvocationResources>,
    pub id: ContractId,
    pub deployment: bool,
    pub before: Stored,
    pub before_code: Code,
    pub code: Code,
    pub success: bool,
    pub ledger: u32,
    pub memory: i64,
    pub upgrade: Option<Hash>,
    pub implementation: Option<Hash>,
    pub name: String,
    pub args: Vec<ScVal>,
    pub events: Vec<ScVal>,
    pub storage: Stored,
    pub auth: Vec<(ScAddress, SorobanAuthorizedInvocation)>,
    pub outcome: ScVal,
    pub cpu: i64,
}

impl Call {
    // Project the same normalized snapshots for both sides of a replay assertion.
    // A fresh host read could restore an expired entry or lose a child contract.
    pub fn observed(&self, field: &str) -> Result<ScVal> {
        let expiry = |end: Option<u32>| end.map_or(ScVal::Void, ScVal::U32);
        let hash = |h: &Option<Hash>| match h {
            Some(h) => Ok(ScVal::Bytes(h.0.to_vec().try_into().map_err(err)?)),
            None => Ok(ScVal::Void),
        };
        let code = |entries: &Code| {
            let mut rows = Vec::new();
            for (key, end) in entries {
                rows.push(vector(vec![hash(key)?, expiry(*end)])?);
            }
            vector(rows)
        };
        let storage = |entries: &Storage| {
            let mut rows = Vec::new();
            for (key, (value, end)) in entries {
                let LedgerKey::ContractData(k) = key else {
                    return Err("expected a contract data key".into());
                };
                let durability = match k.durability {
                    ContractDataDurability::Persistent => "Persistent",
                    ContractDataDurability::Temporary => "Temporary",
                };
                rows.push(vector(vec![
                    ScVal::Address(k.contract.clone()),
                    symbol(durability)?,
                    k.key.clone(),
                    value.clone(),
                    expiry(*end),
                ])?);
            }
            vector(rows)
        };
        match field {
            "deployment" => Ok(ScVal::Bool(self.deployment)),
            "success" => Ok(ScVal::Bool(self.success)),
            "before" => storage(&self.before),
            "before_code" => code(&self.before_code),
            "code" => code(&self.code),
            "storage" => storage(&self.storage),
            "upgrade" => hash(&self.upgrade),
            _ => Err(format!("unknown observation {field}")),
        }
    }
}

// Inspect the snapshot, not get_ledger_entry: a ledger read could restore
// expired state. Include child contracts and keep upgraded code hashes intact.
pub fn snapshot(
    h: &Host,
    id: &ContractId,
    root: Option<&Hash>,
    #[cfg(feature = "meter-harness")] raw: Option<&mut super::harness::RawLedger>,
) -> Result<Snapshot> {
    let mut data = BTreeMap::new();
    let mut code = Code::new();
    let mut implementation = None;
    let sequence: u32 = h.get_ledger_sequence().map_err(err)?.into();
    let entries = h.get_stored_entries().map_err(err)?;
    #[cfg(feature = "meter-harness")]
    if let Some(raw) = raw {
        *raw = entries
            .iter()
            .map(|(key, entry)| {
                (
                    (**key).clone(),
                    entry.as_ref().map(|(e, ttl)| ((**e).clone(), *ttl)),
                )
            })
            .collect();
    }
    for (key, entry) in entries {
        let Some((entry, ttl)) = entry else { continue };
        if let LedgerEntryData::ContractCode(c) = &entry.data {
            code.insert((Some(&c.hash) != root).then(|| c.hash.clone()), ttl);
            continue;
        }
        let LedgerEntryData::ContractData(d) = &entry.data else {
            continue;
        };
        if d.durability == ContractDataDurability::Temporary
            && ttl.is_some_and(|end| end < sequence)
        {
            continue;
        }
        let mut value = d.val.clone();
        if d.contract == ScAddress::Contract(id.clone())
            && let ScVal::ContractInstance(instance) = &mut value
            && let ContractExecutable::Wasm(hash) = &instance.executable
        {
            implementation = Some(hash.clone());
            instance.executable = ContractExecutable::Wasm([0; 32].into());
        }
        data.insert((*key).clone(), (value, ttl));
    }
    // A fixed child fixture can use the same bytes as the Soro root. The
    // host deduplicates uploads; compare both logical roles and their TTLs
    // even when they share one physical entry on just one side.
    if let Some(root) = root
        && let Some(&ttl) = code.get(&None) && data.values().any(|(val, _)| {
        matches!(
            val,
            ScVal::ContractInstance(instance)
                if matches!(&instance.executable, ContractExecutable::Wasm(hash) if hash == root)
        )
    }) {
        code.insert(Some(root.clone()), ttl);
    }
    #[cfg(feature = "meter-harness")]
    let data = Stored::Raw(data);
    Ok(Snapshot {
        implementation,
        storage: data,
        code,
    })
}
