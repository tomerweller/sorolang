// Derive compact import names and arities from the pinned host, not a second ABI table.
macro_rules! bindings {
    ($($(#[$ma:meta])* mod $module:ident $m:literal {
        $($(#[$fa:meta])* { $n:literal, $($min:literal)?, $($max:literal)?,
            fn $name:ident ($($arg:ident:$t:ty),*) -> $ret:ty })*
    })*) => {
        pub fn import(name:&str)->(&'static str,&'static str,usize){
            match name {
                $($(stringify!($name)=>($m,$n,0 $(+ {let _=stringify!($arg);1})*),)*)*
                _=>unreachable!("unknown compiler host import {name}"),
            }
        }
    };
}
soroban_env_common::call_macro_with_all_host_functions! {bindings}
