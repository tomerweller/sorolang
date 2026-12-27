//! Canonical `.spec.lock` rendering, term formatting, and obligation SHA-256 digesting.
use super::{BackendMeta, Channel, ClaimId, ClaimOrigin, Guarantees};
use crate::{
    ir::{Contract, Kind, Label, Op as B, Type},
    spec::{RuleValue, Scenario, Term},
    syntax::{RuleGoal, RuleStep, Schema, UnaryOp},
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

impl RuleValue {
    fn render(&self) -> String {
        match self {
            Self::Word { binding, high } => {
                format!("wasm_{}({binding})", if *high { "high" } else { "low" })
            }
            Self::Expr(t) => requirement(t, false),
            Self::If(c, a, b) => format!(
                "if {} {{ {} }} else {{ {} }}",
                requirement(c, false),
                a.render(),
                b.render()
            ),
            Self::Storage {
                name,
                keys,
                fallback,
            } => {
                let key = if keys.is_empty() {
                    name.clone()
                } else {
                    format!("{name}[{}]", Self::list(keys))
                };
                match fallback {
                    Some(d) => format!("read_or({key}, {})", d.render()),
                    None => format!("present({key})"),
                }
            }
        }
    }

    fn list(values: &[Self]) -> String {
        values
            .iter()
            .map(Self::render)
            .collect::<Vec<_>>()
            .join(", ")
    }
}

impl Scenario {
    pub(crate) fn statement(&self, name: &str) -> String {
        let params = self
            .params
            .iter()
            .map(|(p, t)| format!("{p}: {t}"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut out = format!("rule {name}({params}) {{ ");
        for t in &self.assumptions {
            write!(out, "assume {}; ", requirement(t, false)).unwrap();
        }
        for step in &self.steps {
            match step {
                RuleStep::Assume(value) => write!(out, "assume {}; ", value.render()).unwrap(),
                RuleStep::Symbolic { name, ty } => {
                    write!(out, "let {name} = symbolic<{ty}>(); ").unwrap()
                }
                RuleStep::Let { name, ty, value } => {
                    write!(out, "let {name}: {ty} = {}; ", value.render()).unwrap()
                }
                RuleStep::Call {
                    binding,
                    method,
                    args,
                    ..
                } => {
                    if let Some(name) = binding {
                        write!(out, "let {name} = ").unwrap();
                    }
                    write!(out, "call {method}({}); ", RuleValue::list(args)).unwrap();
                }
            }
        }
        let goal = match &self.goal {
            RuleGoal::Assert(t) => format!("assert {}", requirement(t, false)),
            RuleGoal::Satisfy(t) => format!("satisfy {}", requirement(t, false)),
            RuleGoal::Reject => "rejects".to_string(),
        };
        format!("{out}{goal} }}")
    }
}

impl Guarantees {
    /// Render the standalone guarantee baseline without proof annotations.
    pub fn render_lock(&self) -> String {
        self.render_lock_inner(None)
    }

    /// Render the canonical specification lock annotated with exact prover coverage
    /// so unmodeled and partially-proven obligations are never presented as fully proven.
    pub fn render_lock_with_coverage(
        &self,
        backend: BackendMeta,
        checked: &BTreeSet<ClaimId>,
        partial: &BTreeSet<ClaimId>,
    ) -> String {
        self.render_lock_inner(Some((backend, checked, partial)))
    }

    fn render_lock_inner(
        &self,
        coverage: Option<(BackendMeta, &BTreeSet<ClaimId>, &BTreeSet<ClaimId>)>,
    ) -> String {
        let annotate = |key: &ClaimId, origin: Option<&str>| -> String {
            let status = coverage.map(|(_, checked, partial)| {
                if checked.contains(key) {
                    None
                } else if partial.contains(key) {
                    Some("partial")
                } else {
                    Some("unmodeled")
                }
            });
            match (origin, status.flatten()) {
                (Some(o), Some(s)) => format!(" // {o}; {s}"),
                (Some(o), None) => format!(" // {o}"),
                (None, Some(s)) => format!(" // {s}"),
                (None, None) => String::new(),
            }
        };

        let mut out = String::new();
        let inventory = self.report_claims();
        let header = if let Some((backend, checked, _)) = coverage {
            let prover = backend.name;
            let formal: BTreeSet<_> = inventory
                .iter()
                .filter(|r| r.channel == Channel::Formal)
                .map(|r| r.id.clone())
                .collect();
            let proven = formal.intersection(checked).count();
            let gaps = formal.len() - proven;
            let uncovered = self
                .methods
                .iter()
                .filter(|(name, m)| {
                    !m.claims
                        .iter()
                        .any(|c| checked.contains(&ClaimId::ensures(name, &c.text)))
                })
                .count();
            format!(
                "// {prover}: {proven}/{} formal claims proven; {gaps} unresolved; {uncovered} methods without proven postconditions.",
                formal.len()
            )
        } else {
            format!("// {} requirements; proof status unknown.", self.contract)
        };
        writeln!(out, "{header}\nguarantees {} {{", self.contract).unwrap();
        if let Some((backend, _, _)) = coverage {
            writeln!(
                out,
                "    // Soroban {}; {} {}",
                backend.protocol, backend.name, backend.assumptions
            )
            .unwrap();
        }
        out.push_str("    standard Core_v1\n");
        for policy in &self.policies {
            let id = policy.formal_id();
            let text = id.statement();
            let note = annotate(&id, None);
            writeln!(out, "    {text}{note}").unwrap();
        }
        if self.fungible {
            out.push_str("    standard Fungible\n");
        }
        for (name, rule) in &self.rules {
            let id = ClaimId::scenario(rule.statement(name));
            let text = id.statement();
            let note = annotate(&id, Some("explicit"));
            writeln!(out, "    {text}{note}").unwrap();
        }
        for inv in &self.invariants {
            let id = ClaimId::invariant(&inv.display);
            let text = id.statement();
            let origin = (inv.origin != ClaimOrigin::Inferred).then_some(inv.origin.label());
            let note = annotate(&id, origin);
            writeln!(out, "    {text}{note}").unwrap();
        }
        for (name, method) in &self.methods {
            let params = method
                .params
                .iter()
                .map(|(n, t)| format!("{n}: {t}"))
                .collect::<Vec<_>>()
                .join(", ");
            let result = if method.output == Type::Void {
                String::new()
            } else {
                format!(" -> {}", method.output)
            };
            let label = if name == "__constructor" {
                "init"
            } else {
                name.as_str()
            };
            writeln!(out, "\n    {label}({params}){result} {{").unwrap();
            if method.partial {
                out.push_str("        partial // Inference did not cover the entire method.\n");
            }
            for claim in &method.claims {
                if method.channel(claim) != Channel::Formal {
                    continue;
                }
                let id = ClaimId::ensures(name, &claim.text);
                let text = id.statement();
                let origin =
                    (claim.origin != ClaimOrigin::Inferred).then_some(claim.origin.label());
                let note = annotate(&id, origin);
                writeln!(out, "        {text}{note}").unwrap();
            }
            out.push_str("    }\n");
        }
        out.push_str("}\n");
        out.push_str("requirements { // Evidence collected separately from proofs.\n");
        for row in inventory
            .into_iter()
            .filter(|r| r.channel != Channel::Formal)
        {
            writeln!(
                out,
                "    {} {}: {} // {}",
                row.channel.label(),
                row.id.method,
                row.id.statement(),
                row.origin
            )
            .unwrap();
        }
        out.push_str("}\n");
        let digest = self.obligations_digest(&out);
        writeln!(out, "// obligations: sha256:{digest}").unwrap();
        out
    }

    fn obligations_digest(&self, rendered: &str) -> String {
        let bytes = serde_json::to_vec(&("soro-spec-lock-v3", rendered, self))
            .expect("serializable guarantees");
        format!("{:x}", Sha256::digest(bytes))
    }
}

// Keep one copy of each reachable predicate/helper, regardless of how many
// policies share it. Maps use checked names; vectors preserve semantic order.
pub(super) fn dependencies(c: &Contract) -> [u8; 32] {
    #[derive(Serialize)]
    enum Layout<'a> {
        Record(&'a [(String, Type)], bool),
        Schema(&'a Schema),
        Symbols(&'a [String]),
        NumericDomain(Vec<u32>),
    }
    let mut layouts = BTreeMap::new();
    let mut types = vec![];
    let mut storage = BTreeMap::new();
    for (name, slot) in &c.storage {
        types.extend(&slot.indices);
        types.push(&slot.ty);
        storage.insert(
            name,
            (&slot.key, slot.class as u64, &slot.indices, &slot.ty),
        );
    }
    for f in c.functions.iter().filter(|f| f.public) {
        types.extend(f.params.iter().map(|(_, t)| t));
        types.push(&f.output);
    }

    let mut pending = vec![];
    let mut guarded = BTreeMap::new();
    for (_, guard) in c.boundaries.values().flatten() {
        let Some(guard) = guard else { continue };
        // The rule quantifies over the target's arguments even if expansion
        // made the guarded function private.
        let target = &c.functions[guard.method.0];
        let params = target.params.iter().map(|(_, ty)| ty).collect::<Vec<_>>();
        types.extend(params.iter().copied());
        guarded.insert(&target.name, params);
        pending.push(&c.functions[guard.predicate.0]);
    }
    let mut validated = vec![];
    let mut functions = BTreeMap::new();
    while let Some(f) = pending.pop() {
        if functions.contains_key(&f.name) {
            continue;
        }
        // Each call or callback in preorder consumes one resolved name.
        // This preserves call sites even when two helpers have the same type.
        let mut targets = vec![];
        for root in f.expressions() {
            let mut work = vec![root];
            while let Some(e) = work.pop() {
                match e.kind {
                    Kind::LocalCall(id) | Kind::Callback(id) => {
                        let callee = &c.functions[id.0];
                        targets.push(&callee.name);
                        pending.push(callee);
                    }
                    // Constructing or projecting a record uses its field
                    // layout without validating the values again.
                    Kind::Construct | Kind::Field(_) => {
                        let ty = if e.kind == Kind::Construct {
                            &e.ty
                        } else {
                            &e.args[0].ty
                        };
                        if let Some(name) = ty.name()
                            && let Some(fields) = c.records.get(name)
                        {
                            layouts.insert(
                                name,
                                Layout::Record(fields, c.local_records.contains(name)),
                            );
                        }
                    }
                    // Keep these sites in sync with backend value validation.
                    // A new validator can change which inputs a guard accepts;
                    // cover its layout dependencies in tests/certora.rs.
                    Kind::Call(_)
                    | Kind::TryCall(_)
                    | Kind::Builtin(B::Decode | B::Fixed | B::Get | B::LookupOr) => {
                        validated.push(&e.ty)
                    }
                    Kind::Builtin(B::Unpack) => validated.push(&e.args[0].ty),
                    Kind::Builtin(B::Fold) => validated.extend(e.args[0].ty.item()),
                    Kind::Project { ref fields, .. }
                    | Kind::Arm {
                        label: Label::Union(_, ref fields),
                        ..
                    } => validated.extend(fields),
                    _ => {}
                }
                work.extend(e.args.iter().rev());
            }
        }
        let params = f.params.iter().map(|(_, ty)| ty).collect::<Vec<_>>();
        functions.insert(&f.name, (params, &f.output, &f.body, targets));
    }

    // Bind complete storage and ABI layouts first. For private validation
    // the host checks a vector or map tag, leaving element checks to lookup.
    let mut seen = BTreeSet::new();
    for (full, mut work) in [(true, types), (false, validated)] {
        while let Some(ty) = work.pop() {
            if !full && matches!(ty, Type::Map(..) | Type::Vector(_)) {
                continue;
            }
            work.extend(ty.children());
            let Some(name) = ty.name() else {
                continue;
            };
            if !seen.insert(name) {
                continue;
            }
            let layout = if let Some(fields) = c.records.get(name) {
                work.extend(fields.iter().map(|(_, t)| t));
                Layout::Record(fields, c.local_records.contains(name))
            } else if let Some(Schema::Numeric(cases)) = c.schemas.get(name)
                && !full
            {
                Layout::NumericDomain(cases.iter().map(|(_, value)| *value).collect())
            } else if let Some(schema) = c.schemas.get(name) {
                work.extend(schema.types());
                Layout::Schema(schema)
            } else if let Some(symbols) = c.enums.get(name) {
                Layout::Symbols(symbols)
            } else {
                continue;
            };
            layouts.insert(name, layout);
        }
    }
    let bytes = serde_json::to_vec(&(storage, layouts, guarded, functions))
        .expect("serializable checked dependencies");
    Sha256::digest(bytes).into()
}

/// Render a checked `Term` in canonical Soro specification notation.
#[doc(hidden)]
pub fn requirement(term: &Term, nested: bool) -> String {
    match term {
        // An ABI parameter may itself be called `result`. Never print its
        // comparison with the return value as the tautology `result == result`.
        Term::Param(x) if x == "result" => "args.result".into(),
        Term::Literal(x) | Term::Param(x) => x.clone(),
        Term::Result => "result".into(),
        Term::If(c, a, b) => format!(
            "if {} {{ {} }} else {{ {} }}",
            requirement(c, false),
            requirement(a, false),
            requirement(b, false)
        ),
        Term::Present { old, name, keys } => {
            let key = if keys.is_empty() {
                name.clone()
            } else {
                format!(
                    "{name}[{}]",
                    keys.iter()
                        .map(|k| requirement(k, false))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            if *old {
                format!("old(present({key}))")
            } else {
                format!("present({key})")
            }
        }
        Term::AddressField {
            old,
            storage,
            field,
        } => {
            let path = format!("{storage}.{field}");
            if *old { format!("old({path})") } else { path }
        }
        Term::Authorized(who, _) => format!("authorized({})", requirement(who, false)),
        Term::Unary(op, x) => format!(
            "{}{}",
            match op {
                UnaryOp::Not => "!",
                UnaryOp::Neg => "-",
            },
            requirement(x, true)
        ),
        Term::Binary(op, x, y) => {
            let text = format!(
                "{} {} {}",
                requirement(x, true),
                op.token(),
                requirement(y, true)
            );
            if nested { format!("({text})") } else { text }
        }
        Term::Read {
            old,
            name,
            getter,
            keys,
            default,
        } => {
            let args = keys
                .iter()
                .map(|k| requirement(k, false))
                .collect::<Vec<_>>()
                .join(", ");
            let read = if let Some(getter) = getter {
                format!("{getter}({args})")
            } else {
                let field = if keys.is_empty() {
                    name.clone()
                } else {
                    format!("{name}[{args}]")
                };
                match default {
                    Some(d) => format!("read_or({field}, {})", requirement(d, false)),
                    None => field,
                }
            };
            if *old { format!("old({read})") } else { read }
        }
    }
}

#[test]
fn checked_in_lock_digests_match_current_obligations() {
    use std::{fs, path::Path};

    // Reuse the recorded coverage text. This checks the obligation identities
    // independently of running the prover to verify the coverage itself.
    fn check(dir: &Path) -> usize {
        let mut count = 0;
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                count += check(&path);
            } else if let Some(name) = entry
                .file_name()
                .to_str()
                .unwrap()
                .strip_suffix(".spec.lock")
            {
                let source = fs::read_to_string(dir.join(format!("{name}.soro"))).unwrap();
                let guarantees = crate::Source::new(&source, dir).guarantees().unwrap();
                let lock = fs::read_to_string(&path).unwrap();
                let (text, digest) = lock.rsplit_once("// obligations: sha256:").unwrap();
                assert_eq!(
                    guarantees.obligations_digest(text),
                    digest.trim_end(),
                    "{}",
                    path.display()
                );
                count += 1;
            }
        }
        count
    }
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    assert!(check(&examples) >= 7);
}
