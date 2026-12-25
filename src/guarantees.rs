//! Backend-independent contract guarantees: authored specs, standard profiles,
//! module policies, and bounded straight-line symbolic inference.
use crate::{
    ir::{Kind, Op as B, Type, Typed, integer},
    spec::{RuleValue, Scenario, Term},
    syntax::{
        Contract, Expr, Func, RuleGoal, RuleStep, Stmt, StmtKind, Storage, StorageClass,
        StorageKey, single_return, statements,
    },
};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Canonical evidence key. Identical obligations share observations across
/// origins, but never across methods or distinct policy facets.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ClaimId {
    /// Public method or `*` for a contract-wide obligation.
    pub method: String,
    obligation: Obligation,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Obligation {
    Rollback,
    Policy { guard: String, facet: PolicyFacet },
    Scenario(String),
    Invariant(String),
    Denial(String),
    Ensures(String),
    MethodCoverage,
    Witness(String),
}

impl ClaimId {
    fn new(method: &str, obligation: Obligation) -> Self {
        Self {
            method: method.into(),
            obligation,
        }
    }

    pub(crate) fn at_method(mut self, method: &str) -> Self {
        self.method = method.into();
        self
    }
    pub(crate) fn rollback() -> Self {
        Self::new("*", Obligation::Rollback)
    }
    pub(crate) fn scenario(statement: String) -> Self {
        Self::new("*", Obligation::Scenario(statement))
    }
    pub(crate) fn witness(statement: String) -> Self {
        Self::new("*", Obligation::Witness(statement))
    }
    pub(crate) fn uncovered(method: &str) -> Self {
        Self::new(method, Obligation::MethodCoverage)
    }
    pub(crate) fn denial(method: &str, principal: &str) -> Self {
        Self::new(method, Obligation::Denial(principal.into()))
    }
    pub(crate) fn invariant(body: impl Into<String>) -> Self {
        Self::new("*", Obligation::Invariant(body.into()))
    }
    pub(crate) fn ensures(method: &str, body: impl Into<String>) -> Self {
        Self::new(method, Obligation::Ensures(body.into()))
    }

    /// The separate non-return part of a policy naming a specific error.
    pub fn non_return(&self) -> Option<Self> {
        match &self.obligation {
            Obligation::Policy {
                guard,
                facet: PolicyFacet::ErrorIdentity(_),
            } => Some(Self::new(
                "*",
                Obligation::Policy {
                    guard: guard.clone(),
                    facet: PolicyFacet::NonReturn,
                },
            )),
            _ => None,
        }
    }

    /// Category shown in the claim table.
    pub fn scope(&self) -> &'static str {
        match self.obligation {
            Obligation::Rollback => "on_failure",
            Obligation::Policy { .. } => "policy",
            Obligation::Scenario(_) => "rule",
            Obligation::Invariant(_) => "invariant",
            Obligation::Denial(_) => "rejects",
            Obligation::Ensures(_) => "ensures",
            Obligation::MethodCoverage => "method",
            Obligation::Witness(_) => "witness",
        }
    }

    /// Render only at the report, lock or diagnostics boundary.
    pub fn statement(&self) -> String {
        match &self.obligation {
            Obligation::Rollback => "on_failure rollback".into(),
            Obligation::Policy { guard, facet } => match facet {
                PolicyFacet::NonReturn => format!("policy {guard} (no return on guard failure)"),
                PolicyFacet::Trap => format!("policy {guard} else trap"),
                PolicyFacet::ErrorIdentity(label) => format!("policy {guard} else {label}"),
            },
            Obligation::Scenario(text) | Obligation::Witness(text) => text.clone(),
            Obligation::Invariant(body) => format!("invariant {body}"),
            Obligation::Denial(who) => denial_claim(who),
            Obligation::Ensures(body) => format!("ensures {body}"),
            Obligation::MethodCoverage => "method coverage".into(),
        }
    }
}

/// Backend-owned information printed in a proof-annotated lock.
#[derive(Clone, Copy)]
pub struct BackendMeta {
    /// Prover name used in the coverage summary.
    pub name: &'static str,
    /// Version, execution mode and verification bounds.
    pub assumptions: &'static str,
    /// Protocol of the release module.
    pub protocol: u32,
}

pub use crate::spec::ClaimOrigin;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum PolicyFacet {
    NonReturn,
    Trap,
    ErrorIdentity(String),
}

/// Module-boundary policy guard guarantee.
#[derive(Clone, Debug)]
pub struct PolicyGuarantee {
    /// Lowered contract function guarded by this policy.
    pub function: String,
    /// Module-qualified display path (e.g. `token.transfer`).
    pub path: String,
    /// Guard predicate function name.
    pub predicate: String,
    /// Human-readable predicate display string.
    pub display_pred: String,
    /// Whether the policy requires the negated predicate (`!pred()`).
    pub negated: bool,
    /// Error label or `"trap"` returned when the guard fails.
    pub error_label: String,
    /// Policy guard index on the function.
    pub index: usize,
    binding: Vec<u8>,
}

impl PolicyGuarantee {
    /// The symbolic obligation never includes a named error identity.
    pub(crate) fn formal_id(&self) -> ClaimId {
        let id = self.id();
        id.non_return().unwrap_or(id)
    }
    /// The complete guarded requirement, including the failure outcome.
    pub fn id(&self) -> ClaimId {
        let sign = if self.negated { "!" } else { "" };
        ClaimId::new(
            "*",
            Obligation::Policy {
                guard: format!("{} when {}{}()", self.path, sign, self.display_pred),
                facet: if self.names_error() {
                    PolicyFacet::ErrorIdentity(self.error_label.clone())
                } else {
                    PolicyFacet::Trap
                },
            },
        )
    }

    /// Whether the policy names a contract error rather than an untyped trap.
    pub fn names_error(&self) -> bool {
        self.error_label != "trap"
    }
}

/// Contract-wide invariant preserved across public entry points.
#[derive(Clone, Debug)]
pub struct Invariant {
    /// Universal quantifiers `(name, type)` over storage keys, if any.
    pub binders: Vec<(String, String)>,
    /// Invariant predicate term.
    pub(crate) term: Term,
    /// Human-readable invariant statement.
    pub display: String,
    /// Provenance of the invariant.
    pub origin: ClaimOrigin,
}

/// Structured semantics of a method-level guarantee claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ClaimKind {
    Predicate(Term),
    Fits {
        ty: String,
        expr: Term,
    },
    Store {
        field: String,
        keys: Vec<Term>,
        value: Term,
    },
    Present {
        field: String,
        keys: Vec<Term>,
    },
    Authorized {
        principal: Term,
        optional: bool,
        scoped: Option<Vec<(String, Term)>>,
    },
    Unchanged {
        field: String,
        except: Option<Term>,
    },
    Monotone {
        field: String,
        keys: Vec<Term>,
        op: String,
        when: Option<Term>,
    },
    AuthCount(usize),
    EventCount(usize),
    SingleEventTopics(Vec<String>),
    TokenEvent {
        start: usize,
        amount_index: usize,
        payload: bool,
    },
    ExternalCallsZero,
    Upgrade {
        hash_param: String,
        owner_field: String,
    },
    Allowance {
        field: String,
        owner: String,
        spender: String,
        amount: String,
    },
}

/// Distinguish a permission from the stronger request or ordering condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ClaimFacet {
    Whole,
    Native,
    Principal,
    BeforeUpgrade,
}

/// One guarantee claim attached to a public method.
#[derive(Clone, Debug)]
pub struct Claim {
    /// Human-readable claim statement (without leading `ensures `).
    pub text: String,
    /// Provenance of this claim.
    pub origin: ClaimOrigin,
    pub(crate) kind: ClaimKind,
    pub(crate) facet: ClaimFacet,
}

/// Guarantees extracted for a single public contract method.
#[derive(Clone, Debug)]
pub struct MethodGuarantees {
    /// Generated postconditions whose storage layout or types require host checks.
    pub runtime_reasons: BTreeMap<String, &'static str>,
    /// Public parameter `(name, type)` list.
    pub params: Vec<(String, String)>,
    /// Public return type name.
    pub output: String,
    /// Postcondition claims for this method.
    pub claims: Vec<Claim>,
    /// Principal checked by an allow-list denial rejection claim, if any.
    pub denial_auth: Option<String>,
    /// Whether symbolic inference left this method partially summarized.
    pub partial: bool,
}

/// Complete backend-independent guarantee set extracted from a Soro contract.
#[derive(Clone, Debug)]
pub struct Guarantees {
    /// Contract name.
    pub contract: String,
    /// True when the contract includes explicit `spec` clauses or Fungible standard checks.
    pub checked: bool,
    pub(crate) rules: BTreeMap<String, Scenario>,
    /// True when the contract implements the Fungible/SEP-41 profile.
    pub fungible: bool,
    // Include the physical ledger schema even when the displayed term uses a getter.
    storage_schema: BTreeMap<String, Storage>,
    /// Module-boundary policy guard guarantees.
    pub policies: Vec<PolicyGuarantee>,
    /// Contract-wide invariants (explicit, standard, and inferred).
    pub invariants: Vec<Invariant>,
    /// Per-method guarantees keyed by entry-point name.
    pub methods: BTreeMap<String, MethodGuarantees>,
}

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
                    let ty = crate::ir::source_name(ty);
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

pub(crate) fn denial_claim(who: &str) -> String {
    format!(
        "rejects Unauthorized when valid_args() && root_allowlist_denies({who}) && no_credentials()"
    )
}

/// A requirement and the channel responsible for checking it.
#[derive(Clone, Debug)]
pub struct ReportClaim {
    /// Identity shared by the host and proof coverage.
    pub id: ClaimId,
    /// Source or standard that introduced the claim.
    pub origin: &'static str,
    /// Evidence required for this property, independent of the current run.
    pub channel: Channel,
    /// Additional model limitation specific to this method or schema.
    pub reason: Option<&'static str>,
}

/// Where a requirement can be checked. Formal claims may also have host observations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Channel {
    /// Candidate for a symbolic rule, subject to the backend's type and domain checks.
    Formal,
    /// Requires concrete observations or dedicated host tests.
    Runtime,
    /// Requires analysis of the program's effects.
    Audit,
}

impl Channel {
    /// Stable report label.
    pub fn label(self) -> &'static str {
        match self {
            Self::Formal => "formal",
            Self::Runtime => "runtime",
            Self::Audit => "audit",
        }
    }
}

impl Claim {
    pub(crate) fn channel(&self) -> Channel {
        use ClaimKind::*;
        match self.kind {
            Authorized { .. } if self.facet == ClaimFacet::BeforeUpgrade => Channel::Audit,
            Authorized { .. }
            | AuthCount(_)
            | EventCount(_)
            | SingleEventTopics(_)
            | TokenEvent { .. }
            | ExternalCallsZero
            | Upgrade { .. }
            | Allowance { .. } => Channel::Runtime,
            Predicate(_)
            | Fits { .. }
            | Store { .. }
            | Present { .. }
            | Unchanged { .. }
            | Monotone { .. } => Channel::Formal,
        }
    }
}

impl MethodGuarantees {
    pub(crate) fn channel(&self, claim: &Claim) -> Channel {
        if claim.origin != ClaimOrigin::Explicit && self.runtime_reasons.contains_key(&claim.text) {
            Channel::Runtime
        } else {
            claim.channel()
        }
    }
}

impl Guarantees {
    /// Independent inventory of formal, runtime and static requirements.
    pub fn report_claims(&self) -> Vec<ReportClaim> {
        use Channel::*;
        let row = |id, origin, channel| ReportClaim {
            id,
            origin,
            channel,
            reason: None,
        };
        let mut rows = vec![row(ClaimId::rollback(), "Core_v1", Runtime)];
        for policy in &self.policies {
            rows.push(row(policy.formal_id(), "policy", Formal));
            if policy.names_error() {
                rows.push(row(policy.id(), "policy", Runtime));
            }
        }
        for (name, rule) in &self.rules {
            rows.push(row(
                ClaimId::scenario(rule.statement(name)),
                "explicit",
                Formal,
            ));
        }
        for inv in &self.invariants {
            rows.push(row(
                ClaimId::invariant(&inv.display),
                inv.origin.label(),
                Formal,
            ));
        }
        for (method, guarantees) in &self.methods {
            if let Some(who) = &guarantees.denial_auth {
                rows.push(row(ClaimId::denial(method, who), "inferred", Runtime));
            }
            for claim in &guarantees.claims {
                rows.push(ReportClaim {
                    id: ClaimId::ensures(method, &claim.text),
                    origin: claim.origin.label(),
                    channel: guarantees.channel(claim),
                    reason: guarantees.runtime_reasons.get(&claim.text).copied(),
                });
            }
        }
        rows
    }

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
            let result = if method.output == "void" {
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
        let mut h = Sha256::new();
        h.update(b"soro-spec-lock-v2\0");
        h.update(rendered.as_bytes());
        h.update(b"\0");
        h.update(self.contract.as_bytes());
        h.update([u8::from(self.checked), u8::from(self.fungible)]);
        // Preserve the v2 tuple layout and omit source positions and paths.
        let schema: Vec<_> = self
            .storage_schema
            .iter()
            .map(|(name, st)| {
                (
                    name,
                    st.key.lock_name(),
                    st.class as u64,
                    &st.indices,
                    &st.ty,
                )
            })
            .collect();
        h.update(serde_json::to_vec(&schema).expect("serializable ledger schema"));
        for p in &self.policies {
            h.update(b"P:");
            h.update(p.function.as_bytes());
            h.update(b":");
            h.update(p.path.as_bytes());
            h.update(b":");
            h.update(p.predicate.as_bytes());
            h.update([u8::from(p.negated)]);
            h.update(p.error_label.as_bytes());
            h.update((p.index as u64).to_le_bytes());
            h.update(&p.binding);
        }
        if !self.rules.is_empty() {
            // Include resolved getter bodies even inside arguments and branches.
            h.update(serde_json::to_vec(&self.rules).unwrap());
        }
        for inv in &self.invariants {
            h.update(b"I:");
            h.update(inv.origin.label().as_bytes());
            for (n, t) in &inv.binders {
                h.update(n.as_bytes());
                h.update(b":");
                h.update(t.as_bytes());
            }
            hash_term(&mut h, &inv.term);
        }
        for (name, m) in &self.methods {
            h.update(b"M:");
            h.update(name.as_bytes());
            h.update(b":");
            h.update(m.output.as_bytes());
            h.update([u8::from(m.partial)]);
            for (n, t) in &m.params {
                h.update(n.as_bytes());
                h.update(b":");
                h.update(t.as_bytes());
            }
            if let Some(who) = &m.denial_auth {
                h.update(b"D:");
                h.update(who.as_bytes());
            }
            for c in &m.claims {
                h.update(b"C:");
                h.update(c.origin.label().as_bytes());
                h.update(b":");
                h.update(c.text.as_bytes());
                hash_claim_kind(&mut h, &c.kind);
            }
        }
        h.finalize().iter().map(|b| format!("{b:02x}")).collect()
    }
}

fn hash_term(h: &mut Sha256, term: &Term) {
    match term {
        Term::Literal(s) => {
            h.update(b"L:");
            h.update(s.as_bytes());
        }
        Term::Param(s) => {
            h.update(b"V:");
            h.update(s.as_bytes());
        }
        Term::Result => h.update(b"R"),
        Term::If(c, a, b) => {
            h.update(b"If:");
            for t in [c, a, b] {
                hash_term(h, t);
            }
        }
        Term::Present { old, name, keys } => {
            h.update(b"Present:");
            h.update([u8::from(*old)]);
            h.update(name.as_bytes());
            h.update([keys.len() as u8]);
            for key in keys {
                hash_term(h, key);
            }
        }
        Term::AddressField { storage, field } => {
            h.update(format!("Field:{storage}.{field}").as_bytes());
        }
        Term::OldAddressField { storage, field } => {
            h.update(b"F:");
            h.update(storage.as_bytes());
            h.update(b".");
            h.update(field.as_bytes());
        }
        Term::Read {
            old,
            name,
            getter,
            keys,
            default,
        } => {
            h.update(b"S:");
            h.update([u8::from(*old)]);
            h.update(name.as_bytes());
            if let Some(g) = getter {
                h.update(b"G:");
                h.update(g.as_bytes());
            }
            for k in keys {
                hash_term(h, k);
            }
            if let Some(d) = default {
                h.update(b"D:");
                hash_term(h, d);
            }
        }
        Term::Authorized(who, opt) => {
            h.update(b"A:");
            h.update([u8::from(*opt)]);
            hash_term(h, who);
        }
        Term::Unary(op, inner) => {
            h.update(b"U:");
            h.update(op.as_bytes());
            hash_term(h, inner);
        }
        Term::Binary(op, a, b) => {
            h.update(b"B:");
            h.update(op.as_bytes());
            hash_term(h, a);
            hash_term(h, b);
        }
    }
}

fn hash_claim_kind(h: &mut Sha256, kind: &ClaimKind) {
    match kind {
        ClaimKind::Predicate(t) => {
            h.update(b"Pred:");
            hash_term(h, t);
        }
        ClaimKind::Fits { ty, expr } => {
            h.update(b"Fits:");
            h.update(ty.as_bytes());
            hash_term(h, expr);
        }
        ClaimKind::Store { field, keys, value } => {
            h.update(b"Store:");
            h.update(field.as_bytes());
            for k in keys {
                hash_term(h, k);
            }
            hash_term(h, value);
        }
        ClaimKind::Present { field, keys } => {
            h.update(b"Present:");
            h.update(field.as_bytes());
            for k in keys {
                hash_term(h, k);
            }
        }
        ClaimKind::Authorized {
            principal,
            optional,
            scoped,
        } => {
            h.update(b"Auth:");
            h.update([u8::from(*optional)]);
            hash_term(h, principal);
            if let Some(args) = scoped {
                for (ty, arg) in args {
                    h.update(ty.as_bytes());
                    hash_term(h, arg);
                }
            }
        }
        ClaimKind::Unchanged { field, except } => {
            h.update(b"Unchanged:");
            h.update(field.as_bytes());
            if let Some(ex) = except {
                hash_term(h, ex);
            }
        }
        ClaimKind::Monotone {
            field,
            keys,
            op,
            when,
        } => {
            h.update(b"Mono:");
            h.update(field.as_bytes());
            h.update(op.as_bytes());
            for k in keys {
                hash_term(h, k);
            }
            if let Some(w) = when {
                hash_term(h, w);
            }
        }
        ClaimKind::AuthCount(n) => {
            h.update(b"AuthCount:");
            h.update((*n as u64).to_le_bytes());
        }
        ClaimKind::EventCount(n) => {
            h.update(b"EventCount:");
            h.update((*n as u64).to_le_bytes());
        }
        ClaimKind::SingleEventTopics(topics) => {
            h.update(b"Topics:");
            for t in topics {
                h.update(t.as_bytes());
                h.update(b"\0");
            }
        }
        ClaimKind::TokenEvent {
            start,
            amount_index,
            payload,
        } => {
            h.update(b"TokenEvent:");
            h.update((*start as u64).to_le_bytes());
            h.update((*amount_index as u64).to_le_bytes());
            h.update([u8::from(*payload)]);
        }
        ClaimKind::ExternalCallsZero => h.update(b"Ext0"),
        ClaimKind::Upgrade {
            hash_param,
            owner_field,
        } => {
            h.update(b"Upgrade:");
            h.update(hash_param.as_bytes());
            h.update(b":");
            h.update(owner_field.as_bytes());
        }
        ClaimKind::Allowance {
            field,
            owner,
            spender,
            amount,
        } => {
            h.update(b"Allowance:");
            h.update(field.as_bytes());
            h.update(b":");
            h.update(owner.as_bytes());
            h.update(b":");
            h.update(spender.as_bytes());
            h.update(b":");
            h.update(amount.as_bytes());
        }
    }
}

/// Render a checked `Term` in canonical Soro specification notation.
pub(crate) fn requirement(term: &Term, nested: bool) -> String {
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
        Term::AddressField { storage, field } => format!("{storage}.{field}"),
        Term::OldAddressField { storage, field } => format!("old({storage}.{field})"),
        Term::Authorized(who, _) => format!("authorized({})", requirement(who, false)),
        Term::Unary(op, x) => format!(
            "{}{}",
            if op == "!" { "!" } else { "-" },
            requirement(x, true)
        ),
        Term::Binary(op, x, y) => {
            let text = format!("{} {op} {}", requirement(x, true), requirement(y, true));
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

pub(crate) fn extract(ir: &Typed) -> Guarantees {
    let c = &ir.contract;
    let policies = extract_policies(c);
    let profiles: BTreeMap<String, Profile> = c
        .functions
        .iter()
        .filter(|f| f.public)
        .filter_map(|f| select_profile(ir, f).map(|p| (f.name.clone(), p)))
        .collect();
    let checked = c.spec.is_some() || ir.spec.fungible || !profiles.is_empty();

    let mut invariants = vec![];
    for (origin, term) in &ir.spec.invariants {
        let origin = *origin;
        invariants.push(Invariant {
            binders: vec![],
            display: requirement(term, false),
            term: term.clone(),
            origin,
        });
    }

    let entries: Vec<(&Func, Option<Summary>)> = c
        .functions
        .iter()
        .filter(|f| f.public)
        .map(|f| (f, summarize(c, f)))
        .collect();

    // Automatically inferred nonnegativity invariants.
    for (field, storage) in &c.storage {
        let mut written = false;
        let supported = entries.iter().all(|(f, summary)| {
            let Some(summary) = summary else { return false };
            if f.name == "__constructor" {
                return false;
            }
            if summary.write.as_ref() != Some(field) {
                return true;
            }
            written = true;
            summary.monotone
        });
        if !supported || !written {
            continue;
        }
        let (binders, keys, display) = if storage.indices.is_empty() {
            (vec![], vec![], format!("read_or({}, 0) >= 0", storage.path))
        } else {
            (
                vec![("account".into(), "Address".into())],
                vec![Term::Param("account".into())],
                format!(
                    "forall account: Address => read_or({}[account], 0) >= 0",
                    storage.path
                ),
            )
        };
        let term = Term::Binary(
            ">=".into(),
            Box::new(Term::Read {
                old: false,
                name: field.clone(),
                getter: None,
                keys,
                default: Some(Box::new(Term::Literal("0".into()))),
            }),
            Box::new(Term::Literal("0".into())),
        );
        invariants.push(Invariant {
            binders,
            term,
            display,
            origin: ClaimOrigin::Inferred,
        });
    }

    // One proof obligation per typed predicate. Keep the authored origin
    // when the same obligation also follows from the implementation.
    let mut unique: Vec<Invariant> = vec![];
    for inv in invariants {
        if let Some(prior) = unique.iter_mut().find(|prior| {
            prior.display == inv.display && prior.term == inv.term && prior.binders == inv.binders
        }) {
            if inv.origin == ClaimOrigin::Explicit {
                *prior = inv;
            }
        } else {
            unique.push(inv);
        }
    }
    let invariants = unique;
    let mut methods = BTreeMap::new();
    for (f, summary) in entries {
        let mut claims = vec![];
        let profile = profiles.get(&f.name);
        if let Some(p) = profile {
            claims.extend(p.claims.iter().cloned());
        }
        let post = ir.spec.methods.get(&f.name);
        if let Some(terms) = post {
            for (origin, term) in terms {
                let origin = *origin;
                claims.push(Claim {
                    text: requirement(term, false),
                    origin,
                    kind: ClaimKind::Predicate(term.clone()),
                    facet: ClaimFacet::Native,
                });
            }
        }
        let denial_auth = summary.as_ref().and_then(|_| {
            if let StmtKind::Auth {
                principal,
                scope: None,
            } = &f.body.first()?.kind
                && principal.kind() == Kind::Value
                && f.params.iter().any(|(n, _)| n == &principal.op)
            {
                Some(principal.op.clone())
            } else {
                None
            }
        });
        let partial = summary.is_none();
        if let Some(summary) = summary {
            claims.extend(summary.claims);
        }
        // Permission and exact invocation are independent evidence facets.
        // Reuse an existing principal obligation when one is already present.
        for i in 0..claims.len() {
            let claim = &claims[i];
            if let ClaimKind::Authorized {
                principal,
                optional,
                scoped: None,
            } = &claim.kind
            {
                let term = Term::Authorized(Box::new(principal.clone()), *optional);
                let text = requirement(&term, false);
                if !claims.iter().any(|other| other.text == text) {
                    claims.push(Claim {
                        text,
                        origin: claim.origin,
                        kind: ClaimKind::Predicate(term),
                        facet: ClaimFacet::Principal,
                    });
                }
            }
        }
        let mut unique: Vec<Claim> = vec![];
        for claim in claims {
            if let Some(prior) = unique
                .iter_mut()
                .find(|prior| prior.text == claim.text && prior.kind == claim.kind)
            {
                if claim.origin == ClaimOrigin::Explicit {
                    *prior = claim;
                }
            } else {
                unique.push(claim);
            }
        }
        let params = f
            .params
            .iter()
            .map(|(name, ty)| (name.clone(), ty.to_string()))
            .collect::<Vec<_>>();
        let mut runtime_reasons = BTreeMap::new();
        for claim in &unique {
            if claim.origin != ClaimOrigin::Explicit
                && claim.channel() == Channel::Formal
                && let Err(why) =
                    crate::certora::support::method_support(c, &params, &f.output, claim)
            {
                runtime_reasons.insert(claim.text.clone(), why);
            }
        }
        methods.insert(
            f.name.clone(),
            MethodGuarantees {
                runtime_reasons,
                params,
                output: f.output.to_string(),
                claims: unique,
                denial_auth,
                partial,
            },
        );
    }

    Guarantees {
        contract: c.name.clone(),
        checked,
        rules: ir.spec.rules.clone(),
        fungible: ir.spec.fungible,
        storage_schema: c.storage.clone(),
        policies,
        invariants,
        methods,
    }
}

// Fingerprint the resolved predicate and its helper bodies without source
// positions. A guard can change semantics without changing its public name.
fn policy_binding(c: &Contract, pred: &str, error: &str) -> Vec<u8> {
    fn expr(e: &Expr, pending: &mut BTreeSet<String>) -> serde_json::Value {
        let kind = e.info.as_ref().map(|info| info.kind);
        // Iteration callbacks are local calls with bare names.
        if kind == Some(Kind::LocalCall) {
            pending.insert(e.op.trim_start_matches('@').into());
        }
        // Preserve the v2 storage tags independently of source spellings.
        let op = match kind {
            Some(Kind::Default) => "@read_or",
            Some(Kind::Builtin(crate::ir::Op::Optional)) => "@optional",
            Some(Kind::Builtin(crate::ir::Op::Present)) => "@present",
            _ => &e.op,
        };
        serde_json::json!([
            op,
            e.args.iter().map(|a| expr(a, pending)).collect::<Vec<_>>()
        ])
    }
    // The v2 lock format uses one entry per branch boundary. Keep those
    // wire tags here, including the distinction between absent and empty else.
    fn block(body: &[Stmt], pending: &mut BTreeSet<String>, out: &mut Vec<serde_json::Value>) {
        use StmtKind::*;
        for stmt in body {
            let (tag, name): (&str, &str) = match &stmt.kind {
                Let { name, .. } => ("let", name),
                Discard(_) => ("discard", ""),
                Do(_) => ("do", ""),
                Return(_) => ("return", ""),
                If { .. } => ("$if", ""),
                Check { error, .. } => ("check", error),
                Auth { scope, .. } => ("auth", if scope.is_some() { "scoped" } else { "" }),
                Write { name, .. } => ("write", name),
                Delete { name, .. } => ("delete", name),
                Extend { name, .. } => ("extend", name),
                Emit { event, .. } => ("emit", event.as_deref().unwrap_or_default()),
            };
            let args = stmt
                .expressions()
                .map(|e| expr(e, pending))
                .collect::<Vec<_>>();
            out.push(serde_json::json!([tag, name, args]));
            if let If {
                then_body,
                else_body,
                ..
            } = &stmt.kind
            {
                block(then_body, pending, out);
                if let Some(otherwise) = else_body {
                    out.push(serde_json::json!(["$else", "", []]));
                    block(otherwise, pending, out);
                }
                out.push(serde_json::json!(["$end", "", []]));
            }
        }
    }
    let mut pending = BTreeSet::from([pred.to_owned()]);
    let mut bodies = BTreeMap::new();
    while let Some(name) = pending.pop_first() {
        if bodies.contains_key(&name) {
            continue;
        }
        if let Some(f) = c.functions.iter().find(|f| f.name == name) {
            let mut body = vec![];
            // Reordering parameters can change which value an unchanged
            // expression reads. Keep the v2 encoding for nullary functions.
            if !f.params.is_empty() {
                body.push(serde_json::json!(["$params", f.params]));
            }
            block(&f.body, &mut pending, &mut body);
            bodies.insert(name, body);
        }
    }
    serde_json::to_vec(&(c.errors.get(error), bodies)).expect("serializable policy")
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
    assert!(check(Path::new("examples")) >= 7);
}

#[test]
fn policy_binding_preserves_storage_defaults_and_distinguishes_other_reads() {
    let binding = |body: &str| {
        let source = format!(
            "contract Guard {{
            instance stopped: bool
            instance other: bool
            errors {{ Disabled = 1000 }}
            pub view fn paused() -> bool {{ {body} }}
        }}"
        );
        crate::Source::new(&source, std::path::Path::new("."))
            .process(|ir| Ok(policy_binding(&ir.contract, "paused", "Disabled")))
            .unwrap()
    };
    let original = binding("return read stopped ?? false");
    assert_eq!(
        original,
        br#"[1000,{"paused":[["return","",[["@read_or",[["stopped",[]],["false",[]]]]]]]}]"#
    );
    assert_eq!(
        binding("if true { if false {} else {} } else { return false }; return true"),
        br#"[1000,{"paused":[["$if","",[["true",[]]]],["$if","",[["false",[]]]],["$else","",[]],["$end","",[]],["$else","",[]],["return","",[["false",[]]]],["$end","",[]],["return","",[["true",[]]]]]}]"#
    );
    for other in [
        "return read stopped ?? true",
        "return read other ?? false",
        "let flag = read stopped; return flag ?? false",
        "let flags = [0: true]; return flags[0] ?? false",
    ] {
        assert_ne!(original, binding(other), "{other}");
    }
}

fn extract_policies(c: &Contract) -> Vec<PolicyGuarantee> {
    let mut out = vec![];
    for (key, chain) in &c.boundaries {
        for (i, (path, rule)) in chain.iter().enumerate() {
            if !c.functions.iter().any(|f| &f.name == key) {
                continue;
            }
            let Some(check) = rule else {
                continue;
            };
            let e = &check.condition;
            let negated = e.op == "!";
            let predicate = if negated { &e.args[0] } else { e };
            let pred = predicate.op.trim_start_matches('@');
            let display_pred = pred.trim_start_matches('$').replace('$', ".");
            let error_label = if check.error == "trap" || check.error.is_empty() {
                "trap".into()
            } else {
                check.error.clone()
            };
            out.push(PolicyGuarantee {
                function: key.clone(),
                path: path.clone(),
                predicate: pred.into(),
                display_pred,
                negated,
                error_label,
                index: i,
                binding: policy_binding(c, pred, &check.error),
            });
        }
    }
    out
}

#[derive(Clone, PartialEq, Eq)]
struct Location {
    field: String,
    keys: Vec<Term>,
}

#[derive(Clone)]
struct Value {
    term: Term,
    text: String,
    origin: Origin,
}

#[derive(Clone, Default)]
enum Origin {
    #[default]
    Other,
    Nonnegative,
    Constant(bool),
    ZeroDefault(Location),
    Increment {
        loc: Location,
        delta: Term,
        amount_text: String,
        constant: Option<bool>,
    },
}

impl Value {
    fn new(term: Term, text: String) -> Self {
        Self {
            term,
            text,
            origin: Origin::Other,
        }
    }
}

type Env = BTreeMap<String, Value>;

#[derive(Default)]
struct Summary {
    claims: Vec<Claim>,
    auth_count: usize,
    write: Option<String>,
    budget: usize,
    events: usize,
    event_topics: Vec<String>,
    external: bool,
    stored: Option<(usize, String, Location, Term)>,
    monotone: bool,
}

fn typ(e: &Expr) -> &str {
    e.ty().as_str()
}

pub(crate) fn skippable(e: &Expr) -> bool {
    e.info.as_ref().is_some_and(|info| {
        matches!(
            info.kind,
            Kind::Value
                | Kind::Builtin(B::SelfAddress | B::EmptyMap | B::EmptyVec)
                | Kind::Read
                | Kind::Construct
                | Kind::Field
                | Kind::Variant
                | Kind::Checked
                | Kind::Compare
                | Kind::Logic
                | Kind::Default
                | Kind::Require
        )
    }) && e.args.iter().all(skippable)
}

impl Summary {
    fn add(&mut self, text: String, kind: ClaimKind) {
        self.claims.push(Claim {
            text,
            origin: ClaimOrigin::Inferred,
            kind,
            facet: ClaimFacet::Whole,
        });
    }

    fn expr(&mut self, c: &Contract, env: &Env, e: &Expr) -> Option<Value> {
        self.budget = self.budget.checked_sub(1)?;
        let op = e.op.as_str();
        let args = &e.args;
        let value = match e.kind() {
            Kind::Value if env.contains_key(op) => env[op].clone(),
            Kind::Value if integer(typ(e)) => {
                let n = op.trim_end_matches(typ(e));
                Value {
                    term: Term::Literal(n.into()),
                    text: n.into(),
                    origin: if n.starts_with('-') {
                        Origin::Other
                    } else {
                        Origin::Constant(n != "0")
                    },
                }
            }
            Kind::Value if matches!(op, "true" | "false") => {
                Value::new(Term::Literal(op.into()), op.into())
            }
            Kind::Logic if op == "!" => {
                let x = self.expr(c, env, &args[0])?;
                Value::new(
                    Term::Unary("!".into(), Box::new(x.term)),
                    format!("!{}", x.text),
                )
            }
            Kind::Require if self.write.is_none() && typ(e) == "Address" => {
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == StorageClass::Temporary {
                    return None;
                }
                let (loc, label) = self.location(c, env, field, &key.args)?;
                let term = Term::Read {
                    old: true,
                    name: field.into(),
                    getter: None,
                    keys: loc.keys.clone(),
                    default: None,
                };
                self.add(
                    format!("old(present({label}))"),
                    ClaimKind::Present {
                        field: field.into(),
                        keys: loc.keys,
                    },
                );
                Value::new(term, format!("old({label})"))
            }
            Kind::Default if self.write.is_none() => {
                if args[1].kind() != Kind::Value {
                    return None;
                }
                let key = &args[0];
                let field = key.op.trim_start_matches('#');
                if c.storage.get(field)?.class == StorageClass::Temporary {
                    return None;
                }
                let (loc, label) = self.location(c, env, field, &key.args)?;
                let d = self.expr(c, env, &args[1])?;
                Value {
                    term: Term::Read {
                        old: true,
                        name: field.into(),
                        getter: None,
                        keys: loc.keys.clone(),
                        default: Some(Box::new(d.term)),
                    },
                    text: format!("old(read_or({label}, {}))", d.text),
                    origin: if d.text == "0" {
                        Origin::ZeroDefault(loc)
                    } else {
                        Origin::Other
                    },
                }
            }
            Kind::Checked | Kind::Compare
                if matches!(op, "+" | "-" | "*" | "<" | ">" | "<=" | ">=" | "==" | "!=") =>
            {
                let x = self.expr(c, env, &args[0])?;
                let y = self.expr(c, env, &args[1])?;
                let text = format!("({} {op} {})", x.text, y.text);
                let term = Term::Binary(op.into(), Box::new(x.term), Box::new(y.term.clone()));
                if e.kind() == Kind::Checked {
                    let t = typ(e);
                    self.add(
                        format!("fits({t}, {text})"),
                        ClaimKind::Fits {
                            ty: t.into(),
                            expr: term.clone(),
                        },
                    );
                }
                let origin = match (op, x.origin, y.origin) {
                    ("+", Origin::ZeroDefault(loc), Origin::Nonnegative) => Origin::Increment {
                        loc,
                        delta: y.term,
                        amount_text: y.text,
                        constant: None,
                    },
                    ("+", Origin::ZeroDefault(loc), Origin::Constant(positive)) => {
                        Origin::Increment {
                            loc,
                            delta: y.term,
                            amount_text: y.text,
                            constant: Some(positive),
                        }
                    }
                    _ => Origin::Other,
                };
                Value { text, origin, term }
            }
            Kind::LocalCall => {
                let f = c.functions.iter().find(|f| f.name == op[1..])?;
                let mut locals = Env::new();
                for ((p, _), a) in f.params.iter().zip(args) {
                    locals.insert(p.clone(), self.expr(c, env, a)?);
                }
                self.body(c, f, locals)?
            }
            _ => return None,
        };
        (value.text.len() < 4096).then_some(value)
    }

    fn location(
        &mut self,
        c: &Contract,
        env: &Env,
        field: &str,
        keys: &[Expr],
    ) -> Option<(Location, String)> {
        let path = c.storage.get(field)?.path.as_str();
        match keys {
            [] => Some((
                Location {
                    field: field.into(),
                    keys: vec![],
                },
                path.into(),
            )),
            [k] if typ(k) == "Address" && skippable(k) => {
                let key = self.expr(c, env, k)?;
                Some((
                    Location {
                        field: field.into(),
                        keys: vec![key.term],
                    },
                    format!("{path}[{}]", key.text),
                ))
            }
            _ => None,
        }
    }

    fn body(&mut self, c: &Contract, f: &Func, mut env: Env) -> Option<Value> {
        let mut body = crate::spec::without_renewal(&f.body);
        // Only drop a renewal whose key and lifetime have no effects.
        let dropped = &f.body[..f.body.len() - body.len()];
        use StmtKind::*;
        if !statements(dropped).all(|s| match &s.kind {
            Extend { .. } => s.expressions().all(skippable),
            If { condition, .. } => condition.args.iter().all(skippable),
            Let { value, .. } => value.args.iter().all(skippable),
            _ => false,
        }) {
            body = f.body.as_slice().into();
        }
        for stmt in body.iter() {
            self.budget = self.budget.checked_sub(1)?;
            match &stmt.kind {
                Let { name, value, .. } => {
                    let x = self.expr(c, &env, value)?;
                    env.insert(name.clone(), x);
                }
                Return(value) => return self.expr(c, &env, value),
                Check { condition, .. } => {
                    let x = self.expr(c, &env, condition)?;
                    self.add(x.text, ClaimKind::Predicate(x.term.clone()));
                }
                Auth { principal, scope } => {
                    let who = self.expr(c, &env, principal)?;
                    let mut labels = vec![];
                    let mut terms = vec![];
                    if let Some(args) = scope {
                        for e in args {
                            let x = self.expr(c, &env, e)?;
                            labels.push(x.text);
                            terms.push((typ(e).to_string(), x.term));
                        }
                    }
                    let label = if scope.is_some() {
                        format!("({})", labels.join(", "))
                    } else {
                        "invocation".into()
                    };
                    let scoped = scope.is_some().then_some(terms);
                    let optional = matches!(&who.term, Term::Read { default: None, .. });
                    self.add(
                        format!("authorized({}) for {label}", who.text),
                        ClaimKind::Authorized {
                            principal: who.term,
                            optional,
                            scoped,
                        },
                    );
                    self.auth_count += 1;
                }
                Write {
                    name: n,
                    keys,
                    value: rhs,
                } if self.write.is_none() && c.storage[n].class != StorageClass::Temporary => {
                    let (loc, label) = self.location(c, &env, n, keys)?;
                    let x = self.expr(c, &env, rhs)?;
                    if self.write.is_some() {
                        return None;
                    }
                    let index = self.claims.len();
                    self.add(
                        format!("{label} == {}", x.text),
                        ClaimKind::Store {
                            field: n.clone(),
                            keys: loc.keys.clone(),
                            value: x.term.clone(),
                        },
                    );
                    if let [k] = loc.keys.as_slice() {
                        let key_text = requirement(k, false);
                        self.add(
                            format!("unchanged_except({}, {key_text})", c.storage[n].path),
                            ClaimKind::Unchanged {
                                field: n.clone(),
                                except: Some(k.clone()),
                            },
                        );
                    }
                    if let Origin::Increment {
                        loc: inc_loc,
                        delta,
                        amount_text,
                        constant,
                    } = &x.origin
                        && inc_loc == &loc
                    {
                        self.monotone = true;
                        let old = format!("old(read_or({label}, 0))");
                        self.add(
                            format!("{label} >= {old}"),
                            ClaimKind::Monotone {
                                field: n.clone(),
                                keys: loc.keys.clone(),
                                op: ">=".into(),
                                when: None,
                            },
                        );
                        if let Some(positive) = constant {
                            let op = if *positive { ">" } else { "==" };
                            self.add(
                                format!("{label} {op} {old}"),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op: op.into(),
                                    when: None,
                                },
                            );
                        } else {
                            self.add(
                                format!("{label} > {old} when {amount_text} > 0"),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op: ">".into(),
                                    when: Some(Term::Binary(
                                        ">".into(),
                                        Box::new(delta.clone()),
                                        Box::new(Term::Literal("0".into())),
                                    )),
                                },
                            );
                            self.add(
                                format!("{label} == {old} when {amount_text} == 0"),
                                ClaimKind::Monotone {
                                    field: n.clone(),
                                    keys: loc.keys.clone(),
                                    op: "==".into(),
                                    when: Some(Term::Binary(
                                        "==".into(),
                                        Box::new(delta.clone()),
                                        Box::new(Term::Literal("0".into())),
                                    )),
                                },
                            );
                        }
                    }
                    self.stored = Some((index, label, loc, x.term));
                    self.write = Some(n.clone());
                }
                Emit { args: a, .. } if a.iter().all(skippable) => {
                    self.events += 1;
                    if let [topic, _] = a.as_slice()
                        && typ(topic) == "Symbol"
                        && topic.op.starts_with('\'')
                    {
                        self.event_topics.push(topic.op.clone());
                    }
                }
                Extend { name, .. }
                    if name == "instance"
                        && stmt.expressions().all(|x| x.kind() == Kind::Value) => {}
                Do(value) | Discard(value) if value.kind() == Kind::LocalCall => {
                    self.expr(c, &env, value)?;
                }
                Do(value) | Discard(value)
                    if value.kind() == Kind::Call && value.args.iter().all(skippable) =>
                {
                    self.external = true
                }
                _ => return None,
            }
        }
        Some(Value::new(Term::Literal("unit".into()), "unit".into()))
    }
}

fn summarize(c: &Contract, f: &Func) -> Option<Summary> {
    let mut env = Env::new();
    for (p, t) in &f.params {
        if !integer(t) && !matches!(t.as_str(), "Address" | "bool") {
            return None;
        }
        env.insert(
            p.clone(),
            Value {
                term: Term::Param(p.clone()),
                text: requirement(&Term::Param(p.clone()), false),
                origin: if t.starts_with('u') {
                    Origin::Nonnegative
                } else {
                    Origin::Other
                },
            },
        );
    }
    let mut summary = Summary {
        budget: 128,
        ..Default::default()
    };
    let result = summary.body(c, f, env)?;
    if f.output != "void" {
        let eq = Term::Binary(
            "==".into(),
            Box::new(Term::Result),
            Box::new(result.term.clone()),
        );
        summary.add(
            format!("result == {}", result.text),
            ClaimKind::Predicate(eq),
        );
        if let Some((index, label, loc, value)) = summary.stored.take()
            && value == result.term
        {
            summary.claims[index] = Claim {
                text: format!("{label} == result"),
                origin: ClaimOrigin::Inferred,
                kind: ClaimKind::Store {
                    field: loc.field.clone(),
                    keys: loc.keys.clone(),
                    value: Term::Result,
                },
                facet: ClaimFacet::Whole,
            };
        }
    }
    for n in c.storage.keys() {
        if summary.write.as_ref() != Some(n) {
            summary.add(
                format!("unchanged({})", c.storage[n].path),
                ClaimKind::Unchanged {
                    field: n.clone(),
                    except: None,
                },
            );
        }
    }
    summary.add(
        format!("auth_count() == {}", summary.auth_count),
        ClaimKind::AuthCount(summary.auth_count),
    );
    summary.add(
        format!("event_count() == {}", summary.events),
        ClaimKind::EventCount(summary.events),
    );
    if summary.events == 1
        && let Some(topic) = summary.event_topics.first()
    {
        summary.add(
            format!("single_event_topics({topic})"),
            ClaimKind::SingleEventTopics(vec![topic.clone()]),
        );
    }
    if !summary.external {
        summary.add("external_calls() == 0".into(), ClaimKind::ExternalCallsZero);
    }
    Some(summary)
}

struct Profile {
    claims: Vec<Claim>,
}

fn select_profile(ir: &Typed, f: &Func) -> Option<Profile> {
    if !f.public || f.output != "void" {
        return None;
    }
    let c = &ir.contract;
    let mut claims = vec![];
    let types = f.params.iter().map(|(_, t)| t.as_str()).collect::<Vec<_>>();
    let arg = |i: usize| f.params[i].0.as_str();
    let authority = || {
        let mut candidates = c.storage.iter().filter(|(n, s)| {
            matches!(n.as_str(), "admin" | "owner" | "next_owner")
                && s.ty == "Address"
                && s.class != StorageClass::Temporary
                && s.indices.is_empty()
        });
        let (n, _) = candidates.next()?;
        candidates.next().is_none().then_some(n)
    };
    match (f.name.as_str(), types.as_slice()) {
        ("set_admin" | "set_owner", ["Address"]) | ("upgrade", ["Bytes32"]) => {
            let owner = authority()?;
            let upgrade = f.name == "upgrade";
            let origin = if upgrade {
                ClaimOrigin::Upgradeable
            } else {
                ClaimOrigin::Ownable
            };
            let principal = Term::Read {
                old: true,
                name: owner.clone(),
                getter: None,
                keys: vec![],
                default: None,
            };
            if upgrade {
                claims.push(Claim {
                    text: format!("authorized(old({owner})) for invocation before upgrade"),
                    origin,
                    kind: ClaimKind::Authorized {
                        principal,
                        optional: true,
                        scoped: None,
                    },
                    facet: ClaimFacet::BeforeUpgrade,
                });
                claims.push(Claim {
                    text: format!("upgraded_to({})", arg(0)),
                    origin,
                    kind: ClaimKind::Upgrade {
                        hash_param: arg(0).into(),
                        owner_field: owner.clone(),
                    },
                    facet: ClaimFacet::Whole,
                });
            } else {
                claims.push(Claim {
                    text: format!("authorized(old({owner})) for invocation"),
                    origin,
                    kind: ClaimKind::Authorized {
                        principal: principal.clone(),
                        optional: true,
                        scoped: None,
                    },
                    facet: ClaimFacet::Whole,
                });
                claims.push(Claim {
                    text: format!("{owner} == {}", arg(0)),
                    origin,
                    kind: ClaimKind::Store {
                        field: owner.clone(),
                        keys: vec![],
                        value: Term::Param(arg(0).into()),
                    },
                    facet: ClaimFacet::Whole,
                });
            }
        }
        ("pause" | "unpause", [] | ["Address"]) => {
            let getter = c.functions.iter().find(|g| {
                g.public && g.name == "paused" && g.params.is_empty() && g.output == "bool"
            })?;
            let result = single_return(&getter.body)?;
            if result.op != "read-default:" {
                return None;
            }
            let read = &result.args;
            let n = read[0].op.trim_start_matches('#');
            let storage = c.storage.get(n)?;
            if !storage.indices.is_empty()
                || storage.class == StorageClass::Temporary
                || read[1].op != "false"
            {
                return None;
            }
            let next = f.name == "pause";
            for old in [true, false] {
                let expected = next != old;
                let pred = Term::Binary(
                    "==".into(),
                    Box::new(Term::Read {
                        old,
                        name: n.into(),
                        getter: Some("paused".into()),
                        keys: vec![],
                        default: Some(Box::new(Term::Literal("false".into()))),
                    }),
                    Box::new(Term::Literal(expected.to_string())),
                );
                let text = if old {
                    format!("old(paused()) == {expected}")
                } else {
                    format!("paused() == {expected}")
                };
                claims.push(Claim {
                    text,
                    origin: ClaimOrigin::Pausable,
                    kind: ClaimKind::Predicate(pred),
                    facet: ClaimFacet::Whole,
                });
            }
        }
        _ if !ir.spec.fungible => return None,
        ("transfer_from", ["Address", "Address", "Address", "i128"])
        | ("burn_from", ["Address", "Address", "i128"])
        | ("burn", ["Address", "i128"])
        | ("approve", ["Address", "Address", "i128", "u32"])
        | ("transfer", ["Address", "MuxedAddress" | "Address", "i128"])
        | ("mint", ["Address", "i128"]) => {
            let method = f.name.as_str();
            let delegated = method.ends_with("_from");
            let burn = method.starts_with("burn");
            let i = if method == "approve" {
                2
            } else {
                types.len() - 1
            };
            if !matches!(method, "transfer" | "mint") {
                let auth_term = Term::Authorized(Box::new(Term::Param(arg(0).into())), false);
                claims.push(Claim {
                    text: format!("authorized({})", arg(0)),
                    origin: ClaimOrigin::Fungible,
                    kind: ClaimKind::Predicate(auth_term),
                    facet: ClaimFacet::Whole,
                });
            }
            let nonneg = Term::Binary(
                ">=".into(),
                Box::new(Term::Param(arg(i).into())),
                Box::new(Term::Literal("0".into())),
            );
            claims.push(Claim {
                text: format!("{} >= 0", arg(i)),
                origin: ClaimOrigin::Fungible,
                kind: ClaimKind::Predicate(nonneg),
                facet: ClaimFacet::Whole,
            });
            if burn || delegated {
                let Term::Binary(_, supply, _) = &ir.spec.invariants[0].1 else {
                    return None;
                };
                let delta = if burn {
                    format!(" - {}", arg(i))
                } else {
                    String::new()
                };
                let mut old = supply.clone();
                if let Term::Read { old: flag, .. } = old.as_mut() {
                    *flag = true;
                }
                if burn {
                    old = Box::new(Term::Binary(
                        "-".into(),
                        old,
                        Box::new(Term::Param(arg(i).into())),
                    ));
                }
                let pred = Term::Binary("==".into(), supply.clone(), old);
                claims.push(Claim {
                    text: format!("total_supply() == old(total_supply()){delta}"),
                    origin: ClaimOrigin::Fungible,
                    kind: ClaimKind::Predicate(pred),
                    facet: ClaimFacet::Whole,
                });
            }
            let action = method.trim_end_matches("_from");
            let start = usize::from(delegated);
            let mut labels = vec![format!("'{action}'")];
            for (j, t) in types.iter().enumerate().take(i).skip(start) {
                labels.push(if *t == "MuxedAddress" {
                    format!("address({})", arg(j))
                } else {
                    arg(j).into()
                });
            }
            let payload_label = match method {
                "mint" | "burn" | "burn_from"
                    if schema(c, "Amount", &[("amount", "i128".into())]) =>
                {
                    Some(format!("Amount({})", arg(i)))
                }
                "approve"
                    if schema(
                        c,
                        "AllowanceData",
                        &[
                            ("amount", "i128".into()),
                            ("live_until_ledger", "u32".into()),
                        ],
                    ) =>
                {
                    Some(format!("AllowanceData({}, {})", arg(i), arg(3)))
                }
                "transfer"
                    if types[1] == "MuxedAddress"
                        && schema(
                            c,
                            "Payment",
                            &[
                                ("amount", "i128".into()),
                                ("to_muxed_id", Type::from("u64").optional()),
                            ],
                        )
                        && schema(c, "Amount", &[("amount", "i128".into())]) =>
                {
                    Some(format!("payment({}, muxed_id({}))", arg(i), arg(1)))
                }
                "transfer_from" if schema(c, "Amount", &[("amount", "i128".into())]) => {
                    Some(arg(i).into())
                }
                _ => None,
            };
            let payload = payload_label.is_some();
            let text = if let Some(label) = payload_label {
                format!("single_event([{}], {label})", labels.join(", "))
            } else {
                format!("single_event_topics({})", labels.join(", "))
            };
            claims.push(Claim {
                text,
                origin: ClaimOrigin::Fungible,
                kind: ClaimKind::TokenEvent {
                    start,
                    amount_index: i,
                    payload,
                },
                facet: ClaimFacet::Whole,
            });
            if delegated
                && let Some((field, _)) = c.storage.iter().find(|(_, s)| {
                    s.class == StorageClass::Temporary
                        && matches!(&s.key, StorageKey::Tagged(tag) if tag == "Allowance")
                        && s.indices == ["AllowanceKey"]
                        && s.ty == "AllowanceData"
                })
                && schema(
                    c,
                    "AllowanceKey",
                    &[("owner", "Address".into()), ("spender", "Address".into())],
                )
                && schema(
                    c,
                    "AllowanceData",
                    &[
                        ("amount", "i128".into()),
                        ("live_until_ledger", "u32".into()),
                    ],
                )
            {
                claims.push(Claim {
                    text: format!("spends_live_allowance({}, {}, {})", arg(1), arg(0), arg(i)),
                    origin: ClaimOrigin::Fungible,
                    kind: ClaimKind::Allowance {
                        field: field.clone(),
                        owner: arg(1).into(),
                        spender: arg(0).into(),
                        amount: arg(i).into(),
                    },
                    facet: ClaimFacet::Whole,
                });
            }
        }
        _ => return None,
    }
    Some(Profile { claims })
}

fn schema(c: &Contract, name: &str, types: &[(&str, Type)]) -> bool {
    c.records.get(name).is_some_and(|xs| {
        xs.iter()
            .map(|(n, t)| (n.as_str(), t))
            .eq(types.iter().map(|(n, t)| (*n, t)))
    })
}
