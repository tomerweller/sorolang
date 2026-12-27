//! Address construction shared by test expressions and verification samples.
use super::*;

pub(super) const MUXED_ACCOUNT_PROTOCOL: u32 = 23;
pub(super) const MUXED_CONTRACT_PROTOCOL: u32 = 30;

fn fixture_bytes(n: u32) -> [u8; 32] {
    let mut bytes = [0; 32];
    bytes[28..].copy_from_slice(&n.to_be_bytes());
    bytes
}

pub(super) fn fixture_contract(n: u32) -> ContractId {
    contract(fixture_bytes(n))
}

pub(super) fn fixture_account(n: u32) -> ScAddress {
    ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(
        fixture_bytes(n),
    ))))
}

pub(super) fn test_address(addr: ScAddress, muxed: bool, protocol: u32) -> Result<ScVal> {
    match &addr {
        ScAddress::Account(_) | ScAddress::Contract(_) => (),
        ScAddress::MuxedAccount(_) | ScAddress::MuxedContract(_) if !muxed => {
            return Err("address expects a G... account or C... contract; use muxed_address(...) for muxed addresses".into());
        }
        ScAddress::MuxedAccount(_) if protocol < MUXED_ACCOUNT_PROTOCOL => {
            return Err("muxed account requires protocol 23 or higher".into());
        }
        ScAddress::MuxedContract(_) if protocol < MUXED_CONTRACT_PROTOCOL => {
            return Err("muxed contract requires protocol 30 or higher".into());
        }
        ScAddress::MuxedAccount(_) | ScAddress::MuxedContract(_) => (),
        _ => return Err("unsupported Stellar StrKey for this address type".into()),
    }
    Ok(ScVal::Address(addr))
}

pub(super) fn make_muxed_address(base: &ScAddress, id: u64, protocol: u32) -> Result<ScVal> {
    let addr = match base {
        ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(ed25519))) => {
            ScAddress::MuxedAccount(MuxedEd25519Account {
                id,
                ed25519: ed25519.clone(),
            })
        }
        ScAddress::Contract(contract_id) => ScAddress::MuxedContract(MuxedContract {
            id,
            contract_id: contract_id.clone(),
        }),
        other => {
            return Err(format!(
                "muxed_address(base, id) expects an unmuxed G... account or C... contract address, found {}",
                format_address(other)
            ));
        }
    };
    test_address(addr, true, protocol)
}

pub(super) fn format_address(addr: &ScAddress) -> String {
    match addr {
        ScAddress::Account(_) => format!("Account({addr})"),
        ScAddress::Contract(_) => format!("Contract({addr})"),
        ScAddress::MuxedAccount(_) => format!("MuxedAccount({addr})"),
        ScAddress::MuxedContract(_) => format!("MuxedContract({addr})"),
        ScAddress::ClaimableBalance(_) => format!("ClaimableBalance({addr})"),
        ScAddress::LiquidityPool(_) => format!("LiquidityPool({addr})"),
    }
}
