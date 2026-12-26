//! The paired runner and the SDK integration tests use the same cost order.
/// Extract the 16 metered invocation resource and fee counters in canonical order.
pub fn costs(r: &soroban_env_host::InvocationResources) -> [i64; 16] {
    // SDK mainnet snapshot (2026-07-10), including conservative rent.
    let fee = r.estimate_fees(
        &soroban_env_host::fees::FeeConfiguration {
            fee_per_instruction_increment: 7,
            fee_per_disk_read_entry: 1563,
            fee_per_write_entry: 2500,
            fee_per_disk_read_1kb: 447,
            fee_per_write_1kb: 875,
            fee_per_historical_1kb: 4059,
            fee_per_contract_event_1kb: 5000,
            fee_per_transaction_size_1kb: 406,
        },
        12000,
        1215,
        2430,
    );
    [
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
    ]
}
