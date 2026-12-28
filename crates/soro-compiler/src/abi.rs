// Derive compact import names and arities from the pinned host, not a second ABI table.
macro_rules! bindings {
    ($($(#[$ma:meta])* mod $module:ident $m:literal {
        $($(#[$fa:meta])* { $n:literal, $($min:literal)?, $($max:literal)?,
            fn $name:ident ($($arg:ident:$t:ty),*) -> $ret:ty })*
    })*) => {
        pub(crate) fn import(name: &str) -> Option<(&'static str, &'static str, usize)> {
            match name {
                $($(stringify!($name) if true $(&& crate::PROTOCOL >= $min)? $(&& crate::PROTOCOL <= $max)? =>
                    Some(($m, $n, 0 $(+ { let _ = stringify!($arg); 1 })*)),)*)*
                _ => None,
            }
        }
        pub fn host_name(module: &str, field: &str) -> Option<&'static str> {
            let name = match (module, field) {
                $($(($m, $n) => stringify!($name),)*)*
                _ => return None,
            };
            import(name).map(|_| name)
        }
    };
}
soroban_env_common::call_macro_with_all_host_functions! {bindings}

pub(crate) fn arity(name: &str) -> usize {
    import(name).expect("known compiler host import").2
}

#[test]
fn only_protocol_30_imports_round_trip() {
    let (module, field, _) = import("verify_sig_ml_dsa_65").unwrap();
    assert_eq!(host_name(module, field), Some("verify_sig_ml_dsa_65"));
    // The test function in the host table was only available at protocol 19.
    assert_eq!(import("protocol_gated_dummy"), None);
    assert_eq!(host_name("t", "0"), None);
}
