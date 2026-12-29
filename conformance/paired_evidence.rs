//! Validate the distinct typed fields from one read of a paired journal.
use serde::Deserialize;
use soroban_env_host::{
    DEFAULT_XDR_RW_LIMITS, Host, InvocationResources, Symbol, TryFromVal, Val,
    budget::Budget,
    xdr::{
        ContractCostType, ContractDataDurability, ContractIdPreimage, LedgerKey, Limits, ReadXdr,
        ScAddress, ScVal, ScVec, SorobanAuthorizationEntry, SorobanAuthorizedFunction,
        SorobanAuthorizedInvocation, SorobanCredentials, SorobanDelegateSignature,
    },
};
use std::io::{self, BufRead};

use soro::resources;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
enum Check {
    Method(String),
    Args(String),
    Mock(String),
    Outcome(String),
    Event(String),
    Auth(String, String),
    Entry(String),
    Storage(String, String),
    Costs([i64; 16]),
    EnforcedAuth(Vec<String>, Vec<(String, String)>),
}

fn decode<T: ReadXdr>(s: &str) -> Result<T> {
    // Bound allocations by the supplied data, even for a forged opaque length.
    let limits = Limits {
        len: s.len() / 4 * 3,
        ..DEFAULT_XDR_RW_LIMITS
    };
    Ok(T::from_xdr_base64(s, limits)?)
}

// Conversion checks nested symbols, address types and strictly ordered map
// keys. Decoding the XDR discriminants alone cannot establish these properties.
fn valid_val(host: &Host, val: &ScVal) -> bool {
    Val::try_from_val(host, val).is_ok()
}

fn vector(host: &Host, s: &str) -> Result<ScVec> {
    let ScVal::Vec(Some(v)) = decode(s)? else {
        return Err("expected ScVal vector".into());
    };
    for (i, val) in v.iter().enumerate() {
        Val::try_from_val(host, val).map_err(|e| format!("invalid vector element {i}: {e:?}"))?;
    }
    Ok(v)
}

fn signer(address: &ScAddress) -> bool {
    matches!(address, ScAddress::Account(_) | ScAddress::Contract(_))
}

fn valid_preimage(preimage: &ContractIdPreimage) -> bool {
    match preimage {
        ContractIdPreimage::Address(a) => signer(&a.address),
        ContractIdPreimage::Asset(_) => true,
    }
}

fn valid_auth(host: &Host, inv: &SorobanAuthorizedInvocation) -> bool {
    let valid = match &inv.function {
        SorobanAuthorizedFunction::ContractFn(call) => {
            matches!(call.contract_address, ScAddress::Contract(_))
                && Symbol::try_from_val(host, &call.function_name).is_ok()
                && call.args.iter().all(|v| valid_val(host, v))
        }
        SorobanAuthorizedFunction::CreateContractHostFn(call) => {
            valid_preimage(&call.contract_id_preimage)
        }
        SorobanAuthorizedFunction::CreateContractV2HostFn(call) => {
            valid_preimage(&call.contract_id_preimage)
                && call.constructor_args.iter().all(|v| valid_val(host, v))
        }
    };
    valid
        && inv
            .sub_invocations
            .iter()
            .all(|child| valid_auth(host, child))
}

fn valid_entry(host: &Host, entry: SorobanAuthorizationEntry) -> bool {
    fn valid_delegate(host: &Host, delegate: &SorobanDelegateSignature) -> bool {
        signer(&delegate.address)
            && valid_val(host, &delegate.signature)
            && delegate
                .nested_delegates
                .iter()
                .all(|d| valid_delegate(host, d))
    }
    valid_auth(host, &entry.root_invocation)
        && match entry.credentials {
            SorobanCredentials::SourceAccount => true,
            SorobanCredentials::Address(c) | SorobanCredentials::AddressV2(c) => {
                signer(&c.address) && valid_val(host, &c.signature)
            }
            SorobanCredentials::AddressWithDelegates(c) => {
                signer(&c.address_credentials.address)
                    && valid_val(host, &c.address_credentials.signature)
                    && c.delegates.iter().all(|d| valid_delegate(host, d))
            }
        }
}

fn valid_storage(host: &Host, key: LedgerKey, value: ScVal) -> bool {
    let LedgerKey::ContractData(data) = key else {
        return false;
    };
    match (data.key, value) {
        (ScVal::LedgerKeyContractInstance, ScVal::ContractInstance(instance)) => {
            data.durability == ContractDataDurability::Persistent
                && matches!(data.contract, ScAddress::Contract(_))
                && instance
                    .storage
                    .is_none_or(|m| valid_val(host, &ScVal::Map(Some(m))))
        }
        (ScVal::LedgerKeyNonce(_), ScVal::Void) => {
            data.durability == ContractDataDurability::Temporary && signer(&data.contract)
        }
        (k, v) => {
            matches!(data.contract, ScAddress::Contract(_))
                && valid_val(host, &k)
                && valid_val(host, &v)
        }
    }
}

fn check_costs(c: [i64; 16], min_cpu: i64) -> Result<()> {
    let r = InvocationResources {
        instructions: c[0],
        mem_bytes: c[1],
        disk_read_entries: c[2].try_into()?,
        memory_read_entries: c[3].try_into()?,
        write_entries: c[4].try_into()?,
        disk_read_bytes: c[5].try_into()?,
        write_bytes: c[6].try_into()?,
        contract_events_size_bytes: c[7].try_into()?,
        persistent_rent_ledger_bytes: c[8],
        persistent_entry_rent_bumps: c[9].try_into()?,
        temporary_rent_ledger_bytes: c[10],
        temporary_entry_rent_bumps: c[11].try_into()?,
    };
    // The paired WASMs access both instance and code. Restored entries
    // count as disk reads; writes and rent bumps are part of this footprint.
    let reads = c[2] + c[3];
    if c[0] < min_cpu
        || reads < 2
        || reads < c[4]
        || reads < c[9] + c[11]
        || (c[2] == 0 && c[5] != 0)
        || (c[4] == 0 && c[6] != 0)
        || (c[8] == 0) != (c[9] == 0)
        || (c[10] == 0) != (c[11] == 0)
    {
        return Err(format!("impossible invocation resources: {c:?}").into());
    }
    let expected = resources::costs(&r);
    if c != expected {
        return Err(format!(
            "wrong fees or rent: {:?}, expected {:?}",
            &c[12..],
            &expected[12..]
        )
        .into());
    }
    Ok(())
}

// The host emits exhausted children in their original order, recursively.
// Advancing the iterator prevents using one grant for multiple invocations.
fn covers(grant: &SorobanAuthorizedInvocation, used: &SorobanAuthorizedInvocation) -> bool {
    use SorobanAuthorizedFunction::{CreateContractHostFn, CreateContractV2HostFn};
    let same_function = match (&grant.function, &used.function) {
        // The host converts legacy creates to V2 with no constructor arguments.
        (CreateContractHostFn(a), CreateContractV2HostFn(b)) => {
            a.contract_id_preimage == b.contract_id_preimage
                && a.executable == b.executable
                && b.constructor_args.is_empty()
        }
        (a, b) => a == b,
    };
    let mut children = grant.sub_invocations.iter();
    same_function
        && used
            .sub_invocations
            .iter()
            .all(|child| children.any(|candidate| covers(candidate, child)))
}

fn check_enforced_auth(entries: Vec<String>, auth: Vec<(String, String)>) -> Result<()> {
    // get_authenticated_authorizations filters the supplied trackers to the
    // verified ones. Unused entries may occur anywhere in the list.
    let mut entries = entries.into_iter();
    for (signer, invocation) in auth {
        let signer: ScAddress = decode(&signer)?;
        let invocation = decode(&invocation)?;
        loop {
            let supplied = entries.next().ok_or("no matching authorization entry")?;
            let entry: SorobanAuthorizationEntry = decode(&supplied)?;
            let address = match entry.credentials {
                SorobanCredentials::Address(c) | SorobanCredentials::AddressV2(c) => c.address,
                SorobanCredentials::AddressWithDelegates(c) => c.address_credentials.address,
                // Only source-account deployment sets a source in this runner,
                // and it switches the host to recording mode for that call.
                SorobanCredentials::SourceAccount => continue,
            };
            if address == signer && covers(&entry.root_invocation, &invocation) {
                break;
            }
        }
    }
    Ok(())
}

fn check(item: Check, min_cpu: i64) -> Result<()> {
    use ScVal::{Address, Vec};
    // Drop the object table and its budget after each distinct field.
    let host = Host::default();
    let valid = match item {
        Check::EnforcedAuth(entries, auth) => return check_enforced_auth(entries, auth),
        Check::Costs(c) => return check_costs(c, min_cpu),
        Check::Method(s) => Symbol::try_from_val(&host, &s.as_str()).is_ok(),
        Check::Entry(s) => valid_entry(&host, decode(&s)?),
        Check::Auth(address, invocation) => {
            signer(&decode(&address)?) && valid_auth(&host, &decode(&invocation)?)
        }
        Check::Storage(k, v) => valid_storage(&host, decode(&k)?, decode(&v)?),
        Check::Outcome(s) => valid_val(&host, &decode(&s)?),
        Check::Args(s) => return vector(&host, &s).map(drop),
        Check::Mock(s) => matches!(
            &vector(&host, &s)?[..],
            [
                Address(ScAddress::Contract(_)),
                ScVal::Symbol(_),
                Vec(Some(_)),
                _
            ]
        ),
        Check::Event(s) => matches!(
            &vector(&host, &s)?[..],
            [Address(ScAddress::Contract(_)), Vec(Some(_)), _]
        ),
    };
    if !valid {
        return Err("invalid host XDR value".into());
    }
    Ok(())
}

fn main() -> Result<()> {
    // Even resolving the exported function incurs this charge on the pinned host.
    let budget = Budget::default();
    budget.charge(ContractCostType::InvokeVmFunction, None)?;
    let min_cpu = budget.get_cpu_insns_consumed()?.try_into()?;
    let mut errors = vec![];
    for (index, line) in io::stdin().lock().lines().enumerate() {
        let (label, item): (String, Check) = serde_json::from_str(&line?)?;
        if let Err(error) = check(item, min_cpu) {
            errors.push((index, format!("{label}: {error}")));
        }
    }
    if !errors.is_empty() {
        // Distinguish rejected fields from an interrupted or malformed batch.
        eprintln!("{}", serde_json::to_string(&errors)?);
        std::process::exit(2);
    }
    Ok(())
}
