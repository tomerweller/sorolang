//! Export PageBook's public storage schema from the SDK 30 scratch workspace.
use pagebook_types::{BestTick, Config, FeeAccrual, Level, Market, Order};
use soroban_sdk::xdr::{Limits, ReadXdr, ScSpecEntry, WriteXdr};
use std::io::Write;

fn main() {
    let mut output = std::io::stdout().lock();
    for bytes in [
        Config::spec_xdr().as_slice(),
        Market::spec_xdr().as_slice(),
        Level::spec_xdr().as_slice(),
        BestTick::spec_xdr().as_slice(),
        Order::spec_xdr().as_slice(),
        FeeAccrual::spec_xdr().as_slice(),
    ] {
        let mut entry = ScSpecEntry::from_xdr(bytes, Limits::none()).unwrap();
        let ScSpecEntry::UdtStructV0(s) = &mut entry else {
            panic!("expected PageBook storage struct");
        };
        // Use the same unqualified public names as the CLI's interface.
        let name = s.name.to_string();
        s.name = name
            .strip_prefix("::pagebook_types::entries::")
            .unwrap()
            .try_into()
            .unwrap();
        output
            .write_all(&entry.to_xdr(Limits::none()).unwrap())
            .unwrap();
    }
}
