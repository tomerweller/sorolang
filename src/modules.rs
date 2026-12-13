//! Expand imported Soro modules before type checking. `$` cannot begin a source
//! identifier. Module internals are hygienic even when parents reuse names.
use crate::{Result, syntax::*};
use std::collections::{BTreeMap, BTreeSet};

fn rename(e: &mut Expr, names: &BTreeMap<String, String>, at: usize) {
    e.at = at;
    // Case labels and payload binders are not references to storage or constants.
    if e.op == "match:" {
        rename(&mut e.args[0], names, at);
        for arm in &mut e.args[1..] {
            rename(&mut arm.args[0], names, at);
        }
        return;
    }
    if matches!(e.op.as_str(), "@fold" | "@repeat" | "@repeat_while") {
        for callback in e.args.iter_mut().skip(2) {
            if let Some(mapped) = names.get(&format!("@{}", callback.op)) {
                callback.op = mapped[1..].into();
            }
        }
    }
    if let Some(n) = names.get(&e.op) {
        e.op = n.clone()
    }
    for child in &mut e.args {
        rename(child, names, at)
    }
}

type Methods = BTreeMap<String, BTreeMap<String, String>>;

fn resolve_calls(e: &mut Expr, modules: &Methods) -> Result<()> {
    if let Some(method) = e.op.strip_prefix('.').and_then(|s| s.strip_suffix("()")) {
        let base = &e.args[0];
        if modules.contains_key(&base.op) {
            e.op = format!("@{}.{method}", base.op);
            e.args.remove(0);
        } else if e.args.len() == 1 {
            return Err((e.at, "omit parentheses for a fieldless variant".into()));
        } else {
            e.op.truncate(e.op.len() - 2);
        }
    }
    if let Some((alias, method)) = e.op.strip_prefix('@').and_then(|s| s.split_once('.'))
        && let Some(methods) = modules.get(alias)
    {
        e.op = methods
            .get(method)
            .ok_or_else(|| (e.at, format!("private or unknown module method `{method}`")))?
            .clone();
    }
    for arg in &mut e.args {
        resolve_calls(arg, modules)?;
    }
    Ok(())
}

pub fn expand(mut c: Contract) -> Result<Contract> {
    expand_scope(&mut c)?;
    if !c.functions.iter().any(|f| f.public) {
        return Err((0, "expected at least one public function".into()));
    }
    Ok(c)
}

fn expand_scope(c: &mut Contract) -> Result<()> {
    if c.functions.iter().any(|f| c.groups.contains_key(&f.name)) {
        return Err((0, "group and function share a name".into()));
    }
    let mut methods = Methods::new();
    let mut predicates = Vec::new();
    let parent_count = c.functions.len();
    for (alias, (mut m, at, existing)) in std::mem::take(&mut c.modules) {
        expand_scope(&mut m).map_err(|(_, msg)| (at, format!("{alias}: {msg}")))?;
        // Check in the defining scope before merging names. Parent declarations
        // must never supply an undeclared dependency or mask a bad binding.
        crate::ir::check(m.clone()).map_err(|(_, msg)| (at, format!("{alias}: {msg}")))?;
        c.has_auth_context |= m.has_auth_context;
        // Pure libraries need no empty policy block. Every mutating method
        // is still checked individually below, even when it isn't exported.
        let mut rules = c.policies.remove(&alias).unwrap_or_default();
        for (group, methods) in &m.groups {
            if let Some(rule) = rules.remove(group) {
                for method in methods {
                    if !m
                        .functions
                        .iter()
                        .any(|f| f.name == *method && f.public && !f.view)
                    {
                        return Err((at, "policy group must contain only public mutations".into()));
                    }
                    if rules.insert(method.clone(), rule.clone()).is_some() {
                        return Err((at, "overlapping policy".into()));
                    }
                }
            }
        }
        let mut exports = BTreeSet::new();
        for (_, item, pos) in c.exports.iter().filter(|(n, _, _)| n == &alias) {
            let list = m
                .groups
                .get(item)
                .map_or(std::slice::from_ref(item), Vec::as_slice);
            for method in list.iter().map(String::as_str) {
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
        for (name, value) in m.constants {
            let id = format!("${alias}_{name}");
            names.insert(name, id.clone());
            if c.constants.insert(id, value).is_some() {
                return Err((at, "module constant collision".into()));
            }
        }
        for (n, mut st) in m.storage {
            let id = format!("${alias}_{n}");
            // Packages implementing an existing ledger schema can retain its keys.
            if !st.explicit_key {
                st.key = format!("{alias}_{}", st.key);
            }
            st.at = at;
            if (!st.key.starts_with('"') && st.key.len() > 32)
                || c.storage
                    .values()
                    .any(|s| s.class == st.class && s.key == st.key)
            {
                return Err((at, "aliased or oversized module key".into()));
            }
            names.insert(n.clone(), id.clone());
            names.insert(format!("#{n}"), format!("#{id}"));
            if c.storage.insert(id, st).is_some() {
                return Err((at, "module storage collision".into()));
            }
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
        for (name, variants) in m.enums {
            if c.records.contains_key(&name)
                || c.schemas.contains_key(&name)
                || c.enums.insert(name, variants).is_some()
            {
                return Err((at, "module enum collision".into()));
            }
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
        let mut initialized = existing || !m.functions.iter().any(|f| f.name == "__constructor");
        for f in &mut c.functions[..parent_count] {
            let mut depth = 0;
            for s in &mut f.body {
                match s.op.as_str() {
                    "$if" => depth += 1,
                    "$end" => depth -= 1,
                    _ => {}
                }
                if s.op == "do" && s.args[0].op == format!("@{alias}.init") {
                    if f.name != "__constructor" || initialized || depth != 0 {
                        return Err((s.at, "module initialization only once in init".into()));
                    }
                    s.args[0].op = names["@__constructor"].clone();
                    initialized = true;
                }
            }
        }
        if !initialized {
            return Err((at, format!("missing {alias}.init in constructor")));
        }
        let calls = methods.entry(alias.clone()).or_default();
        for mut f in m.functions {
            let original = f.name.clone();
            f.at = at;
            f.name = names[&format!("@{original}")][1..].into();
            if f.public && original != "__constructor" {
                calls.insert(original.clone(), format!("@{}", f.name));
            }
            for s in &mut f.body {
                s.at = at;
                if matches!(s.op.as_str(), "write" | "delete" | "extend")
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
                    if !predicate.args.is_empty() {
                        return Err((at, "guard needs a zero-argument view predicate".into()));
                    }
                    predicates.push((at, predicate.op.clone()));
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
    for (at, predicate) in predicates {
        if !c
            .functions
            .iter()
            .any(|g| g.view && g.params.is_empty() && predicate == format!("@{}", g.name))
        {
            return Err((at, "guard needs a zero-argument view predicate".into()));
        }
    }
    if !c.policies.is_empty() || !c.exports.is_empty() {
        return Err((0, "unknown policy or export module".into()));
    }
    for f in &mut c.functions[..parent_count] {
        for s in &mut f.body {
            for arg in &mut s.args {
                resolve_calls(arg, &methods)?;
            }
        }
    }
    Ok(())
}
