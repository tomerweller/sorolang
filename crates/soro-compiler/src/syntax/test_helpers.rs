// Generate the dispatch constants and the CLI reference from the same spellings.
macro_rules! helpers {
    ($($name:ident($($args:literal),+)),+ $(,)?) => {
        #[allow(non_upper_case_globals)]
        pub mod helper {
            $(pub const $name: &str = stringify!($name);)+
        }
        pub fn is_test_helper(name: &str) -> bool {
            matches!(name, $(stringify!($name))|+)
        }
        /// Call forms accepted by the local test runner, including overloads.
        pub const TEST_HELPERS: &[&str] = &[$($(concat!(stringify!($name), "(", $args, ")"),)+)+];
    };
}
helpers! {
    address("2", "\"strkey\""), account("1"), muxed_address("\"strkey\"", "addr, id"),
    hex("\"ff\""), xdr("\"…\""), to_xdr("value"),
    get("items, i"), len("items"),
    event("contract, topics, data"), auth("principal, contract, method, args", "principal, contract, method, args, children"),
    same_value("left, right"),
    unordered("items"), fails("call(…)"), error("n"), try_call("'method', …"),
    collect("n, i, expression"), sample_i128("seed, index"),
    auth_entries("entry_bytes, …"),
    debug(""), logs(""), diagnostic("\"text\""),
    inspect("slot"), store("kind, key, value"), erase("kind, key"), has("kind, key"), read("kind, key"),
    entry_bytes("key"), ledger("sequence, timestamp"), ttl_limits("persistent, temporary, maximum"),
    ttl("", "kind, key"), observed("field"), resources("field"), unlimited(""), reset(""),
    mock("id, 'method', args_vec, result"), init("args…"), init_at("id, args…"),
    adversary("id, 'mode'"),
    target("id"), deploy("id, \"other.soro\", args…"), invoke_at("id, 'method', args…"),
    wasm_hash("\"other.soro\""), asset("bytes", "bytes, flags", "\"code\", \"G…\"", "\"code\", \"G…\", flags"),
}
