//! Invocation snapshots and call records shared by the test runner and verifier.
use super::*;

pub type Storage = BTreeMap<LedgerKey, (ScVal, Option<u32>)>;
#[cfg(feature = "meter-harness")]
pub use super::harness::Stored;
#[cfg(not(feature = "meter-harness"))]
pub type Stored = Storage;
pub type Code = BTreeMap<Option<Hash>, Option<u32>>;

#[derive(PartialEq)]
pub struct Snapshot {
    pub implementation: Option<Hash>,
    pub storage: Stored,
    pub code: Code,
}

impl Snapshot {
    // The recording host loads the instance and code before entering the call
    // frame. Its meter also reads the footprint after rollback. Both can restore
    // archived entries to the ledger minimum. Keep the actual TTLs in the trace.
    pub(super) fn only_restored(
        &self,
        after: &Self,
        ledger: &soroban_env_host::LedgerInfo,
        root: Option<&Hash>,
        mut disk_reads: u32,
    ) -> bool {
        if self.implementation != after.implementation
            || self.code.len() != after.code.len()
            || self.storage.len() != after.storage.len()
        {
            return false;
        }
        let Some(end) = ledger.min_live_until_ledger_checked(ContractDataDurability::Persistent)
        else {
            return false;
        };
        let mut restored = |old: Option<u32>, new: Option<u32>| {
            if disk_reads == 0
                || old.is_none_or(|t| t >= ledger.sequence_number)
                || new != Some(end)
            {
                return false;
            }
            disk_reads -= 1;
            true
        };
        for ((a, old), (b, new)) in self.code.iter().zip(&after.code) {
            // A shared WASM has two logical roles but only one disk read.
            let alias = a.is_some()
                && a.as_ref() == root
                && self.code.get(&None) == Some(old)
                && after.code.get(&None) == Some(new);
            if a != b || (old != new && !alias && !restored(*old, *new)) {
                return false;
            }
        }
        self.storage
            .iter()
            .zip(after.storage.iter())
            .all(|((a, (v, old)), (b, (w, new)))| {
                let persistent = matches!(a, LedgerKey::ContractData(d)
                    if d.durability == ContractDataDurability::Persistent);
                a == b && v == w && (old == new || (persistent && restored(*old, *new)))
            })
    }
}

#[test]
fn restoration_cannot_hide_changes_to_dependencies_or_live_entries() {
    let ledger = soroban_env_host::LedgerInfo {
        sequence_number: 10,
        min_persistent_entry_ttl: 5,
        ..Default::default()
    };
    let child = Hash([1; 32]);
    let key = (*instance_key(&contract([2; 32]))).clone();
    let state = |ttl| {
        let storage = Storage::from([(key.clone(), (ScVal::U32(7), Some(ttl)))]);
        #[cfg(feature = "meter-harness")]
        let storage = Stored::Raw(storage);
        Snapshot {
            implementation: Some(Hash([3; 32])),
            storage,
            code: Code::from([(Some(child.clone()), Some(ttl))]),
        }
    };
    let before = state(9);
    let mut after = state(14);
    assert!(before.only_restored(&after, &ledger, None, 2));
    assert!(!before.only_restored(&after, &ledger, None, 1));
    assert!(!state(10).only_restored(&after, &ledger, None, 2));
    assert!(!before.only_restored(&state(15), &ledger, None, 2));
    after.code.insert(Some(child.clone()), Some(15));
    assert!(!before.only_restored(&after, &ledger, None, 2));
    after.code.insert(Some(child), Some(14));
    after.storage.get_mut(&key).unwrap().0 = ScVal::U32(8);
    assert!(!before.only_restored(&after, &ledger, None, 2));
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
    pub deny_auth: bool,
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
