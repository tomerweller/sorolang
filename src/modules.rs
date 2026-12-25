//! Expand imported Soro modules before type checking. `$` cannot begin a source
//! identifier. Module internals are hygienic even when parents reuse names.
use crate::{Result, syntax::*};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Names {
    values: BTreeMap<String, String>,
    functions: BTreeMap<String, (String, usize)>,
}

fn rename(e: &mut Expr, names: &Names, at: usize, imported: bool) {
    e.at = at;
    // Case labels and payload binders are not references to storage or constants.
    if e.op == "match:" {
        rename(&mut e.args[0], names, at, imported);
        for arm in &mut e.args[1..] {
            arm.at = at;
            rename(&mut arm.args[0], names, at, imported);
            for binder in &mut arm.args[1..] {
                binder.at = at;
            }
        }
        return;
    }
    // A differently sized call can be a built-in even if this module
    // declares a function of the same name.
    if let Some((mapped, arity)) = e.op.strip_prefix('@').and_then(|n| names.functions.get(n))
        && *arity == e.args.len()
    {
        e.op = format!("@{mapped}");
    } else if e.op.starts_with('@') {
        // Preserve the defining scope's non-function calls across *all*
        // subsequent expansions, including another parent of this parent.
        e.op.insert(0, '$');
    }
    if matches!(
        (e.op.as_str(), e.args.len()),
        ("$@fold" | "$@repeat" | "$@buffered_range", 3) | ("$@repeat_while", 4)
    ) {
        for arg in &mut e.args[..2] {
            rename(arg, names, at, imported);
        }
        for callback in &mut e.args[2..] {
            callback.at = at;
            if let Some((mapped, _)) = names.functions.get(&callback.op) {
                callback.op.clone_from(mapped);
            }
        }
        return;
    } else if (!imported || e.op.starts_with(['$', '#']))
        && let Some(n) = names.values.get(&e.op)
    {
        // Imported storage and constants have already been prefixed. A
        // remaining bare name belongs to the original function, even when
        // this intermediate module has a declaration with the same name.
        e.op = n.clone()
    }
    // A bare qualifier such as Color in Color.Red names a type or a
    // local record, never an integer constant or a storage location.
    // Constructor payloads and computed bases still need expansion.
    for (i, child) in e.args.iter_mut().enumerate() {
        if i == 0 && e.op.starts_with('.') && names.values.contains_key(&child.op) {
            child.at = at;
        } else {
            rename(child, names, at, imported);
        }
    }
}

type Methods = BTreeMap<String, BTreeMap<String, String>>;

fn visit_mut(
    body: &mut [Stmt],
    nested: bool,
    visit: &mut impl FnMut(&mut Stmt, bool) -> Result<()>,
) -> Result<()> {
    for stmt in body {
        visit(stmt, nested)?;
        if let StmtKind::If {
            then_body,
            else_body,
            ..
        } = &mut stmt.kind
        {
            visit_mut(then_body, true, visit)?;
            if let Some(otherwise) = else_body {
                visit_mut(otherwise, true, visit)?;
            }
        }
    }
    Ok(())
}

// Resolve before merging the parent's declarations. Keep policy metadata
// and the inserted runtime check bound to the same defining enum.
fn bind_module_errors(c: &mut Contract) -> Result<()> {
    fn bind(errors: &Errors, name: &mut String) {
        if !name.contains('.')
            && let Ok(Some((id, _))) = errors.resolve(name)
            && !id.starts_with("Error.")
        {
            *name = id.into();
        }
    }
    fn expression(errors: &Errors, e: &mut Expr) {
        if let Some((op @ ("fail" | "require" | "demand"), name)) = e.op.split_once(':') {
            let mut name = name.to_owned();
            bind(errors, &mut name);
            e.op = format!("{op}:{name}");
        }
        for arg in &mut e.args {
            expression(errors, arg);
        }
    }
    for f in &mut c.functions {
        visit_mut(&mut f.body, false, &mut |stmt, _| {
            if let StmtKind::Check { error, .. } = &mut stmt.kind {
                bind(&c.errors, error);
            }
            for arg in stmt.expressions_mut() {
                expression(&c.errors, arg);
            }
            Ok(())
        })?;
    }
    for (_, rule) in c.boundaries.values_mut().flatten() {
        if let Some(guard) = rule {
            bind(&c.errors, &mut guard.error);
        }
    }
    Ok(())
}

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
    let mut overrides = BTreeMap::new();
    for export in std::mem::take(&mut c.error_docs) {
        let at = export.at;
        if c.errors.get(&export.item).is_some() {
            return Err((
                at,
                format!("local error `{}` cannot be overridden", export.item),
            ));
        }
        if overrides
            .insert(export.item.clone(), (export, false))
            .is_some()
        {
            return Err((at, "duplicate error documentation override".into()));
        }
    }
    let parent_count = c.functions.len();
    for (alias, (mut m, at, existing)) in std::mem::take(&mut c.modules) {
        if c.records.contains_key(&alias)
            || c.enums.contains_key(&alias)
            || c.schemas.contains_key(&alias)
            || c.storage.contains_key(&alias)
            || c.constants.contains_key(&alias)
            || c.events.contains_key(&alias)
        {
            return Err((
                at,
                format!("module alias `{alias}` conflicts with declaration"),
            ));
        }
        expand_scope(&mut m).map_err(|(_, msg)| (at, format!("{alias}: {msg}")))?;
        // Check in the defining scope before merging names. Parent declarations
        // must never supply an undeclared dependency or mask a bad binding.
        crate::ir::check(m.clone()).map_err(|(_, msg)| (at, format!("{alias}: {msg}")))?;
        bind_module_errors(&mut m)?;
        for (id, (export, found)) in &mut overrides {
            if m.errors.get(id).is_some() {
                if *found || export.module != alias {
                    return Err((
                        export.at,
                        format!("ambiguous or wrong module for error `{id}`"),
                    ));
                }
                *found = true;
            }
        }
        c.has_auth_context |= m.has_auth_context;
        c.merge_declarations(&mut m, at)?;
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
        for export in c.exports.iter().filter(|e| e.module == alias) {
            let item = &export.item;
            c.exports_sep41 |= item == "SEP41" && m.groups.contains_key(item);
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
                        export.at,
                        format!("private, missing or conflicting export `{method}`"),
                    ));
                }
                if let Some(doc) = &export.doc {
                    m.docs.insert(format!("fn {method}"), doc.clone());
                }
            }
        }
        c.exports.retain(|e| e.module != alias);
        let mut names = Names::default();
        for (name, value) in m.constants {
            let id = format!("${alias}_{name}");
            names.values.insert(name, id.clone());
            if c.constants.insert(id, value).is_some() {
                return Err((at, "module constant collision".into()));
            }
        }
        for (n, mut st) in m.storage {
            let id = format!("${alias}_{n}");
            st.path = format!("{alias}.{}", st.path);
            // Packages implementing an existing ledger schema can retain its keys.
            if !st.explicit_key {
                st.key = format!("{alias}_{}", st.key);
            }
            st.at = at;
            if !valid_storage_key(&st.key)
                || c.storage
                    .values()
                    .any(|s| s.class == st.class && s.key == st.key)
            {
                return Err((at, "aliased or oversized module key".into()));
            }
            names.values.insert(n.clone(), id.clone());
            names.values.insert(format!("#{n}"), format!("#{id}"));
            if c.storage.insert(id, st).is_some() {
                return Err((at, "module storage collision".into()));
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
        for f in &m.functions {
            let n = &f.name;
            let id = if exports.contains(n) {
                n.clone()
            } else {
                format!("${alias}_{n}")
            };
            names.functions.insert(n.clone(), (id, f.params.len()));
        }
        if existing && c.functions.iter().any(|f| f.name == "__constructor") {
            return Err((
                at,
                "existing modules require a constructorless upgrade".into(),
            ));
        }
        let mut initialized = existing || !m.functions.iter().any(|f| f.name == "__constructor");
        let init = format!("@{alias}.init");
        for f in &mut c.functions[..parent_count] {
            visit_mut(&mut f.body, false, &mut |s, nested| {
                if let StmtKind::Do(call) = &mut s.kind
                    && call.op == init
                {
                    if f.name != "__constructor" || initialized || nested {
                        return Err((s.at, "module initialization only once in init".into()));
                    }
                    call.op = format!("@{}", names.functions["__constructor"].0);
                    initialized = true;
                }
                Ok(())
            })?;
        }
        if !initialized {
            return Err((at, format!("missing {alias}.init in constructor")));
        }
        let calls = methods.entry(alias.clone()).or_default();
        for mut f in m.functions {
            let original = f.name.clone();
            f.at = at;
            f.name.clone_from(&names.functions[&original].0);
            if f.public && original != "__constructor" {
                calls.insert(original.clone(), format!("@{}", f.name));
            }
            visit_mut(&mut f.body, false, &mut |s, _| {
                use StmtKind::*;
                s.at = at;
                if let Write { name, .. } | Delete { name, .. } | Extend { name, .. } = &mut s.kind
                    && let Some(n) = names.values.get(name)
                {
                    name.clone_from(n);
                }
                for e in s.expressions_mut() {
                    rename(e, &names, at, f.imported)
                }
                Ok(())
            })?;
            if f.public && !f.view && original != "__constructor" {
                let rule = rules
                    .remove(&original)
                    .ok_or((at, format!("unclassified operation {original}")))?;
                c.boundaries
                    .entry(f.name.clone())
                    .or_default()
                    .push((format!("{alias}.{original}"), rule.clone()));
                if let Some(guard) = rule {
                    let expr = &guard.condition;
                    let predicate = if expr.op == "!" { &expr.args[0] } else { expr };
                    if !predicate.args.is_empty() {
                        return Err((at, "guard needs a zero-argument view predicate".into()));
                    }
                    predicates.push((at, predicate.op.clone()));
                    f.body.insert(
                        0,
                        Stmt {
                            at: guard.at,
                            kind: StmtKind::Check {
                                condition: guard.condition,
                                error: guard.error,
                            },
                        },
                    );
                }
            }
            // The outer guard runs first. Retain the inner declarations too,
            // with their predicates specialized exactly like the body.
            if let Some(inner) = m.boundaries.remove(&original) {
                for (path, mut rule) in inner {
                    if let Some(guard) = &mut rule {
                        rename(&mut guard.condition, &names, at, f.imported);
                    }
                    c.boundaries
                        .entry(f.name.clone())
                        .or_default()
                        .push((format!("{alias}.{path}"), rule));
                }
            }
            f.public = exports.contains(&original);
            f.imported = true;
            if c.functions.iter().any(|g| g.name == f.name) {
                return Err((at, "module name collision".into()));
            }
            c.functions.push(f);
        }
        if !rules.is_empty() {
            return Err((at, "policy names non-mutating or unknown method".into()));
        }
    }
    for (id, (export, found)) in overrides {
        if !found {
            return Err((export.at, format!("missing imported error `{id}`")));
        }
        c.docs.insert(format!("error {id}"), export.doc.unwrap());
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
    for (group, members) in &c.groups {
        let mut seen = BTreeSet::new();
        for member in members {
            if !seen.insert(member.as_str())
                || member == "__constructor"
                || !c.functions.iter().any(|f| f.name == *member && f.public)
            {
                return Err((0, format!("invalid member `{member}` in group `{group}`")));
            }
        }
    }
    if !c.policies.is_empty() || !c.exports.is_empty() {
        return Err((0, "unknown policy or export module".into()));
    }
    for f in &mut c.functions[..parent_count] {
        visit_mut(&mut f.body, false, &mut |s, _| {
            for arg in s.expressions_mut() {
                resolve_calls(arg, &methods)?;
            }
            Ok(())
        })?;
    }
    Ok(())
}
