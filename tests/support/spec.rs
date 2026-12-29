//! Read the published interface of a compiled contract.
use soroban_env_host::xdr::{Limited, Limits, ReadXdr, ScSpecEntry};
use wasmparser::{Parser, Payload};

/// Every entry in publication order. A module has exactly one spec section.
pub fn spec_entries(wasm: &[u8]) -> Vec<ScSpecEntry> {
    let sections: Vec<_> = Parser::new(0)
        .parse_all(wasm)
        .filter_map(|payload| match payload.unwrap() {
            Payload::CustomSection(s) if s.name() == "contractspecv0" => Some(s.data()),
            _ => None,
        })
        .collect();
    let [mut data] = sections[..] else {
        panic!("expected one contract spec, found {}", sections.len());
    };
    let mut entries = vec![];
    while !data.is_empty() {
        entries.push(ScSpecEntry::read_xdr(&mut Limited::new(&mut data, Limits::none())).unwrap());
    }
    entries
}
