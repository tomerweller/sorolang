//! Compiled only into the host-side replay of the upstream test suite.
extern crate std;
use super::*;
use sha2::{Digest, Sha256};
use soroban_sdk::{xdr::*, TryFromVal, Val};
use std::{
    fmt::Debug,
    fs::File,
    io::Write,
    sync::{LazyLock, Mutex},
    thread,
};

// Tests run in parallel. Serialize a whole observation under one lock and
// preserve the invocation order within each upstream test.
static CALLS: LazyLock<Mutex<File>> = LazyLock::new(|| {
    Mutex::new(File::create_new(std::env::var_os("PAGEBOOK_CALLS").unwrap()).unwrap())
});
std::thread_local!(static ORDINAL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) });

static WASM: LazyLock<std::vec::Vec<u8>> =
    LazyLock::new(|| std::fs::read(std::env::var("PAGEBOOK").unwrap()).unwrap());
static CODE: LazyLock<Hash> = LazyLock::new(|| Hash(Sha256::digest(&*WASM).into()));

pub struct Client<'a>(PageBookClient<'a>);
impl<'a> Client<'a> {
    pub fn new(env: &Env, id: &Address) -> Self {
        Self(PageBookClient::new(env, id))
    }
}

type Attempt<T> = Result<
    Result<T, <T as TryFromVal<Env, Val>>::Error>,
    Result<soroban_sdk::Error, soroban_sdk::InvokeError>,
>;

pub fn register(env: &Env, args: (&Address, &Address)) -> Address {
    let before = state(env);
    let id = env.register(WASM.as_slice(), args);
    observe(env, "__constructor", before, args, &id, false);
    id
}

pub fn record_keys(env: &Env, id: &Address) {
    let id = ScAddress::from(id);
    let mut seen = false;
    for key in env.host().recorded_keys().unwrap() {
        if let LedgerKey::ContractData(d) = key.as_ref() {
            if d.contract != id {
                continue;
            }
            let key = if d.key == ScVal::LedgerKeyContractInstance {
                DataKey::Config
            } else {
                DataKey::try_from_val(env, &Val::try_from_val(env, &d.key).unwrap()).unwrap()
            };
            crate::store::trace::record(&key);
            seen = true;
        }
    }
    assert!(seen);
}

fn state(env: &Env) -> [u8; 32] {
    let mut hash = Sha256::new();
    let mut code_ttl = None;
    for (_, row) in env.host().get_stored_entries().unwrap() {
        let Some((entry, ttl)) = row else { continue };
        // This key sorts differently relative to mock account code on
        // each side. Compare the deployed program's TTL separately.
        if let LedgerEntryData::ContractCode(c) = &entry.data {
            if c.hash == *CODE {
                code_ttl = Some(ttl.unwrap());
                continue;
            }
        }
        hash.update(ttl.unwrap_or_default().to_be_bytes());
        match &entry.data {
            LedgerEntryData::ContractData(d) if matches!(d.val, ScVal::ContractInstance(_)) => {
                let mut data = d.clone();
                if let ScVal::ContractInstance(i) = &mut data.val {
                    if let ContractExecutable::Wasm(h) = &mut i.executable {
                        if h == &*CODE {
                            *h = Hash([0; 32]);
                        }
                    }
                }
                hash.update(data.to_xdr(Limits::none()).unwrap());
            }
            _ => hash.update(entry.to_xdr(Limits::none()).unwrap()),
        }
    }
    hash.update(WriteXdr::to_xdr(&code_ttl, Limits::none()).unwrap());
    hash.finalize().into()
}

fn observe(
    env: &Env,
    name: &str,
    before: [u8; 32],
    args: impl Debug,
    result: impl Debug,
    failed: bool,
) {
    let host = env.host();
    let r = env.cost_estimate().resources();
    let fee = env.cost_estimate().fee();
    let after = state(env);
    if failed {
        assert_eq!(before, after, "{name}: rollback");
    }
    let mut hash = Sha256::new();
    hash.update(before);
    hash.update(after);
    hash.update(std::format!("{args:?} {result:?}"));
    for mut item in host.get_authenticated_authorizations().unwrap() {
        if let SorobanAuthorizedFunction::CreateContractV2HostFn(create) = &mut item.1.function {
            assert_eq!(name, "__constructor");
            if let ContractExecutable::Wasm(h) = &mut create.executable {
                assert_eq!(h, &*CODE);
                *h = Hash([0; 32]);
            }
        }
        hash.update(item.0.to_xdr(Limits::none()).unwrap());
        hash.update(item.1.to_xdr(Limits::none()).unwrap());
    }
    for event in host.get_contract_events().unwrap().0 {
        if event.event.type_ == ContractEventType::Contract {
            hash.update([event.failed_call as u8]);
            hash.update(event.event.to_xdr(Limits::none()).unwrap());
        }
    }
    let amounts = [
        r.instructions,
        r.mem_bytes,
        r.disk_read_entries.into(),
        r.memory_read_entries.into(),
        r.write_entries.into(),
        r.disk_read_bytes.into(),
        r.write_bytes.into(),
        r.contract_events_size_bytes.into(),
        r.persistent_rent_ledger_bytes,
        r.persistent_entry_rent_bumps.into(),
        r.temporary_rent_ledger_bytes,
        r.temporary_entry_rent_bumps.into(),
        fee.total,
        fee.persistent_entry_rent,
        fee.temporary_entry_rent,
        fee.persistent_entry_rent / 12,
    ];
    let row = serde_json::json!({
        "version": 1,
        "side": std::env::var("PAGEBOOK_SIDE").unwrap(),
        "wasm_sha256": std::format!("{}", *CODE),
        "case": thread::current().name().unwrap(),
        "ordinal": ORDINAL.with(|n| n.replace(n.get() + 1)),
        "method": name,
        "digest": std::format!("{:x}", hash.finalize()),
        "metrics": amounts,
    });
    std::writeln!(CALLS.lock().unwrap(), "{row}").unwrap();
}
