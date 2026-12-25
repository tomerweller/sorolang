//! Validate the distinct typed fields from one read of a paired journal.
use serde::Deserialize;
use soroban_env_host::{
    DEFAULT_XDR_RW_LIMITS, InvocationResources, Val,
    budget::Budget,
    xdr::{
        ContractCostType, ContractDataDurability, LedgerKey, Limits, ReadXdr, ScAddress, ScVal,
        ScVec, SorobanAuthorizationEntry, SorobanAuthorizedFunction, SorobanAuthorizedInvocation,
        SorobanCredentials, SorobanDelegateSignature,
    },
};
use std::io::{self, BufRead};

#[path = "../src/test_runner/meter/resources.rs"]
mod resources;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
enum Check {
    Args(String),
    Mock(String),
    Outcome(String),
    Event(String),
    Auth(String, String),
    Entry(String),
    Storage(String, String),
    Costs([i64; 16]),
}

fn decode<T: ReadXdr>(s: &str) -> Result<T> {
    // Bound allocations by the supplied data, even for a forged opaque length.
    let limits = Limits {
        len: s.len() / 4 * 3,
        ..DEFAULT_XDR_RW_LIMITS
    };
    Ok(T::from_xdr_base64(s, limits)?)
}

fn vector(s: &str) -> Result<ScVec> {
    match decode(s)? {
        ScVal::Vec(Some(v)) if v.iter().all(Val::can_represent_scval_recursive) => Ok(v),
        _ => Err("expected ScVal vector".into()),
    }
}

fn valid_auth(inv: &SorobanAuthorizedInvocation) -> bool {
    let args = match &inv.function {
        SorobanAuthorizedFunction::ContractFn(call) => {
            if !matches!(call.contract_address, ScAddress::Contract(_)) {
                return false;
            }
            &call.args[..]
        }
        SorobanAuthorizedFunction::CreateContractHostFn(_) => &[],
        SorobanAuthorizedFunction::CreateContractV2HostFn(call) => &call.constructor_args[..],
    };
    args.iter().all(Val::can_represent_scval_recursive)
        && inv.sub_invocations.iter().all(valid_auth)
}

fn valid_entry(entry: SorobanAuthorizationEntry) -> bool {
    fn valid_delegate(delegate: &SorobanDelegateSignature) -> bool {
        Val::can_represent_scval_recursive(&delegate.signature)
            && delegate.nested_delegates.iter().all(valid_delegate)
    }
    valid_auth(&entry.root_invocation)
        && match entry.credentials {
            SorobanCredentials::SourceAccount => true,
            SorobanCredentials::Address(c) | SorobanCredentials::AddressV2(c) => {
                Val::can_represent_scval_recursive(&c.signature)
            }
            SorobanCredentials::AddressWithDelegates(c) => {
                Val::can_represent_scval_recursive(&c.address_credentials.signature)
                    && c.delegates.iter().all(valid_delegate)
            }
        }
}

fn valid_storage(key: LedgerKey, value: ScVal) -> bool {
    let LedgerKey::ContractData(data) = key else {
        return false;
    };
    match (data.key, value) {
        (ScVal::LedgerKeyContractInstance, ScVal::ContractInstance(instance)) => {
            data.durability == ContractDataDurability::Persistent
                && matches!(data.contract, ScAddress::Contract(_))
                && instance
                    .storage
                    .is_none_or(|m| Val::can_represent_scval_recursive(&ScVal::Map(Some(m))))
        }
        (ScVal::LedgerKeyNonce(_), ScVal::Void) => {
            data.durability == ContractDataDurability::Temporary
        }
        (k, v) => Val::can_represent_scval_recursive(&k) && Val::can_represent_scval_recursive(&v),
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

fn check(item: Check, min_cpu: i64) -> Result<()> {
    use ScVal::{Address, Symbol, Vec};
    let valid = match item {
        Check::Costs(c) => return check_costs(c, min_cpu),
        Check::Entry(s) => valid_entry(decode(&s)?),
        Check::Auth(signer, invocation) => {
            matches!(
                decode(&signer)?,
                ScAddress::Account(_) | ScAddress::Contract(_)
            ) && valid_auth(&decode(&invocation)?)
        }
        Check::Storage(k, v) => valid_storage(decode(&k)?, decode(&v)?),
        Check::Outcome(s) => Val::can_represent_scval_recursive(&decode(&s)?),
        Check::Args(s) => return vector(&s).map(drop),
        Check::Mock(s) => matches!(
            &vector(&s)?[..],
            [Address(ScAddress::Contract(_)), Symbol(_), Vec(Some(_)), _]
        ),
        Check::Event(s) => matches!(
            &vector(&s)?[..],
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
    for line in io::stdin().lock().lines() {
        let (label, item): (String, Check) = serde_json::from_str(&line?)?;
        check(item, min_cpu).map_err(|e| format!("{label}: {e}"))?;
    }
    Ok(())
}
