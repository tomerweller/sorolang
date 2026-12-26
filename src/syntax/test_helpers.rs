// Generate the dispatch constants and the CLI reference from the same spellings.
macro_rules! helpers {
    ($($name:ident($($args:literal),+)),+ $(,)?) => {
        #[allow(non_upper_case_globals)]
        pub(crate) mod helper {
            $(pub const $name: &str = concat!("@env::", stringify!($name));)+
        }
        pub(crate) fn test_helper(name:&str)->Option<&'static str>{
            match name {$(stringify!($name)=>Some(helper::$name),)+ _=>None}
        }
        /// Call forms accepted by the local test runner, including overloads.
        pub const TEST_HELPERS: &[&str] = &[$($(concat!(stringify!($name), "(", $args, ")"),)+)+];
    };
}
helpers! {
    address("2", "\"…\""), hex("\"ff\""), xdr("\"…\""), to_xdr("value"),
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
    wasm_hash("\"other.soro\""), asset("bytes", "bytes, flags"),
}
