//! Expand bundled Soro modules before type checking. `$` cannot begin a source
//! identifier. Module internals are hygienic even when parents reuse names.
use crate::{Result, syntax::*};
use std::collections::{BTreeMap, BTreeSet};

mod extensions;
pub use extensions::bundled_extensions;
pub(crate) use extensions::extension;

// Keep lookup and documentation tied to the same embedded sources.
macro_rules! bundle {
    ($($name:literal => $file:literal),+ $(,)?) => {
        const MODULES: &[(&str, &str, &str)] = &[
            $(($name, concat!("stdlib/", $file), include_str!(concat!("../stdlib/", $file)))),+
        ];
    };
}
bundle! {
    "Fungible" => "fungible.soro",
    "Pause" => "pause.soro",
    "OzFungible" => "oz_fungible.soro",
    "OzAccess" => "oz_access.soro",
    "OzCountries" => "oz_countries.soro",
    "OzOwnable" => "oz_ownable.soro",
    "OzTokenBinder" => "oz_token_binder.soro",
    "OzAccountTypes" => "oz_account_types.soro",
    "OzSigners" => "oz_signers.soro",
    "OzNft" => "oz_nft.soro",
    "OzVotes" => "oz_votes.soro",
    "OzGovernor" => "oz_governor.soro",
}

/// Names and repository-relative source paths of the embedded standard library.
pub fn bundled_modules() -> impl Iterator<Item = (&'static str, &'static str)> {
    MODULES.iter().map(|&(name, file, _)| (name, file))
}

const SEP41: [&str; 10] = [
    "allowance",
    "approve",
    "balance",
    "transfer",
    "transfer_from",
    "burn",
    "burn_from",
    "decimals",
    "name",
    "symbol",
];

fn rename(e: &mut Expr, names: &BTreeMap<String, String>, at: usize) {
    e.at = at;
    if matches!(e.op.as_str(), "@fold" | "@repeat")
        && let Some(callback) = e.args.get_mut(2)
        && let Some(mapped) = names.get(&format!("@{}", callback.op))
    {
        callback.op = mapped[1..].into();
    }
    if let Some(n) = names.get(&e.op) {
        e.op = n.clone()
    }
    for child in &mut e.args {
        rename(child, names, at)
    }
}

pub fn expand(mut c: Contract) -> Result<Contract> {
    for (alias, (lib, at, existing)) in std::mem::take(&mut c.modules) {
        let (_, _, source) = MODULES
            .iter()
            .find(|(name, _, _)| *name == lib)
            .ok_or_else(|| (at, format!("unknown module {lib}")))?;
        let m = parse(source).map_err(|(_, msg)| (at, msg))?;
        // Only the bundled SDK schema may stand in for raw auth contexts.
        c.has_auth_context |= lib == "OzAccountTypes";
        // A schema-only module has no operations to authorize or initialize.
        let types_only = m.functions.is_empty() && m.storage.is_empty();
        let mut rules = if types_only {
            BTreeMap::new()
        } else {
            c.policies
                .remove(&alias)
                .ok_or((at, format!("missing policy for {alias}")))?
        };
        let mut exports = BTreeSet::new();
        for (_, item, pos) in c.exports.iter().filter(|(n, _, _)| n == &alias) {
            let list = if item == "Governor" && lib == "OzGovernor" {
                m.functions
                    .iter()
                    .filter(|f| {
                        f.public && !matches!(f.name.as_str(), "__constructor" | "timelock")
                    })
                    .map(|f| f.name.as_str())
                    .collect()
            } else if item == "AccessControl" && lib == "OzAccess" {
                m.functions
                    .iter()
                    .filter(|f| f.public && f.name != "__constructor")
                    .map(|f| f.name.as_str())
                    .collect()
            } else if item == "NonFungibleToken" && lib == "OzNft" {
                vec![
                    "balance",
                    "owner_of",
                    "transfer",
                    "transfer_from",
                    "approve",
                    "approve_for_all",
                    "get_approved",
                    "is_approved_for_all",
                    "name",
                    "symbol",
                    "token_uri",
                ]
            } else if item == "SEP41" {
                SEP41.to_vec()
            } else {
                vec![item.as_str()]
            };
            for method in list {
                if !exports.insert(method.to_string())
                    || method == "__constructor"
                    || !m.functions.iter().any(|f| f.name == method && f.public)
                    || c.functions.iter().any(|f| f.name == method)
                {
                    return Err((
                        *pos,
                        format!("private, missing or conflicting export `{method}`"),
                    ));
                }
            }
        }
        c.exports.retain(|(n, _, _)| n != &alias);
        let mut names = BTreeMap::new();
        for (n, mut st) in m.storage {
            let id = format!("${alias}_{n}");
            // The OZ ledger must address existing SDK entries after upgrades.
            // Preserve its explicit keys and still reject collisions below.
            if !matches!(
                lib.as_str(),
                "OzFungible"
                    | "OzAccess"
                    | "OzCountries"
                    | "OzOwnable"
                    | "OzTokenBinder"
                    | "OzNft"
                    | "OzVotes"
                    | "OzGovernor"
            ) {
                st.key = format!("{alias}_{}", st.key);
            }
            st.at = at;
            if st.key.len() > 32
                || c.storage
                    .values()
                    .any(|s| s.class == st.class && s.key == st.key)
            {
                return Err((at, "aliased or oversized module key".into()));
            }
            names.insert(n.clone(), id.clone());
            names.insert(format!("#{n}"), format!("#{id}"));
            c.storage.insert(id, st);
        }
        for (n, interface) in m.interfaces {
            if c.interfaces.insert(n, interface).is_some() {
                return Err((at, "module interface collision".into()));
            }
        }
        for (n, mut event) in m.events {
            event.at = at;
            if c.events.insert(n, event).is_some() {
                return Err((at, "module event collision".into()));
            }
        }
        for (key, doc) in m.docs {
            if let Some(method) = key.strip_prefix("fn ")
                && !exports.contains(method.split('.').next().unwrap())
            {
                continue;
            }
            c.docs.insert(key, doc);
        }
        for (n, schema) in m.schemas {
            if c.enums.contains_key(&n)
                || c.records.contains_key(&n)
                || c.schemas.insert(n, schema).is_some()
            {
                return Err((at, "module schema collision".into()));
            }
        }
        for (n, fields) in m.records {
            if c.enums.contains_key(&n)
                || c.schemas.contains_key(&n)
                || c.records.insert(n, fields).is_some()
            {
                return Err((at, "module schema collision".into()));
            }
        }
        for (n, code) in m.errors {
            if c.errors.values().any(|&v| v == code) || c.errors.insert(n, code).is_some() {
                return Err((at, "module error collision".into()));
            }
        }
        for f in &m.functions {
            let n = &f.name;
            let id = if exports.contains(n) {
                n.clone()
            } else {
                format!("${alias}_{n}")
            };
            names.insert(format!("@{n}"), format!("@{id}"));
        }
        if existing && c.functions.iter().any(|f| f.name == "__constructor") {
            return Err((
                at,
                "existing modules require a constructorless upgrade".into(),
            ));
        }
        let mut initialized = existing || types_only;
        for f in &mut c.functions {
            for s in &mut f.body {
                if s.op == "do" && s.args[0].op == format!("@{alias}.init") {
                    if f.name != "__constructor" || initialized {
                        return Err((s.at, "module initialization only once in init".into()));
                    }
                    s.args[0].op = names["@__constructor"].clone();
                    initialized = true;
                } else if s.op == "do"
                    && let Some(method) = s.args[0].op.strip_prefix(&format!("@{alias}."))
                {
                    if method == "__constructor"
                        || !m.functions.iter().any(|g| g.public && g.name == method)
                    {
                        return Err((s.at, format!("private or unknown module method `{method}`")));
                    }
                    // Resolve to the same guarded body used by an export.
                    s.args[0].op = names[&format!("@{method}")].clone();
                }
            }
        }
        if !initialized {
            return Err((at, format!("missing {alias}.init in constructor")));
        }
        for mut f in m.functions {
            let original = f.name.clone();
            f.at = at;
            f.name = names[&format!("@{original}")][1..].into();
            for s in &mut f.body {
                s.at = at;
                if s.op != "emit"
                    && let Some(n) = names.get(&s.name)
                {
                    s.name = n.clone()
                }
                for e in &mut s.args {
                    rename(e, &names, at)
                }
            }
            if f.public && !f.view && original != "__constructor" {
                let rule = rules
                    .remove(&original)
                    .ok_or((at, format!("unclassified operation {original}")))?;
                if let Some(guard) = rule {
                    let expr = &guard.args[0];
                    let predicate = if expr.op == "!" { &expr.args[0] } else { expr };
                    if !predicate.args.is_empty()
                        || !c.functions.iter().any(|g| {
                            g.view && g.params.is_empty() && predicate.op == format!("@{}", g.name)
                        })
                    {
                        return Err((at, "guard needs a zero-argument view predicate".into()));
                    }
                    f.body.insert(0, guard);
                }
            }
            f.public = exports.contains(&original);
            if c.functions.iter().any(|g| g.name == f.name) {
                return Err((at, "module name collision".into()));
            }
            c.functions.push(f);
        }
        if !rules.is_empty() {
            return Err((at, "policy names non-mutating or unknown method".into()));
        }
    }
    if !c.policies.is_empty() || !c.exports.is_empty() {
        return Err((0, "unknown policy or export module".into()));
    }
    if !c.functions.iter().any(|f| f.public) {
        return Err((0, "expected at least one public function".into()));
    }
    Ok(c)
}
