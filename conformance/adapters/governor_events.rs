// SDK 30 exposes the last invocation's events as XDR. Preserve the full
// ordered (address, topics, data) tuples consumed by the Governor tests.
pub fn invocation_events(e: &soroban_sdk::Env) -> soroban_sdk::Vec<(
    soroban_sdk::Address,
    soroban_sdk::Vec<soroban_sdk::Val>,
    soroban_sdk::Val,
)> {
    use soroban_sdk::{testutils::Events, xdr, TryIntoVal};
    let mut events = soroban_sdk::Vec::new(e);
    for event in e.events().all().events() {
        let id = xdr::ScAddress::Contract(event.contract_id.clone().unwrap());
        let xdr::ContractEventBody::V0(body) = &event.body;
        events.push_back((
            id.try_into_val(e).unwrap(),
            body.topics.try_into_val(e).unwrap(),
            body.data.try_into_val(e).unwrap(),
        ));
    }
    events
}
