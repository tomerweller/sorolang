//! Backend-independent contract guarantees: authored specs, standard profiles,
//! module policies, and bounded straight-line symbolic inference.
use crate::{
    ir::{
        Arithmetic, Contract, Expr, Failure, Func, Kind, Label, Literal, Logic, Op as B, Type,
        Typed,
    },
    spec::{RuleValue, Scenario, Term},
    syntax::{RuleGoal, RuleStep, Schema, StmtKind, StorageClass, StorageKey, single_return},
};
use serde::Serialize;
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
    #[doc(hidden)]
    pub fn rollback() -> Self {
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
    #[doc(hidden)]
    pub fn invariant(body: impl Into<String>) -> Self {
        Self::new("*", Obligation::Invariant(body.into()))
    }
    #[doc(hidden)]
    pub fn ensures(method: &str, body: impl Into<String>) -> Self {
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
#[derive(Clone, Debug, Serialize)]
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
    /// Contract error name, `"trap"`, or quoted diagnostic message.
    pub error_label: String,
    /// Policy guard index on the function.
    pub index: usize,
    error_code: Option<u32>,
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
        self.error_code.is_some()
    }
}

/// Contract-wide invariant preserved across public entry points.
#[derive(Clone, Debug, Serialize)]
pub struct Invariant {
    /// Universal quantifiers `(name, type)` over storage keys, if any.
    pub binders: Vec<(String, Type)>,
    /// Invariant predicate term.
    pub(crate) term: Term,
    /// Human-readable invariant statement.
    pub display: String,
    /// Provenance of the invariant.
    pub origin: ClaimOrigin,
}

/// Structured semantics of a method-level guarantee claim.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[doc(hidden)]
pub enum ClaimKind {
    Predicate(Term),
    Fits {
        ty: Type,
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
        scoped: Option<Vec<(Type, Term)>>,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[doc(hidden)]
pub enum ClaimFacet {
    Whole,
    Native,
    Principal,
    BeforeUpgrade,
}

/// One guarantee claim attached to a public method.
#[derive(Clone, Debug, Serialize)]
pub struct Claim {
    /// Human-readable claim statement (without leading `ensures `).
    pub text: String,
    /// Provenance of this claim.
    pub origin: ClaimOrigin,
    #[doc(hidden)]
    pub kind: ClaimKind,
    #[doc(hidden)]
    pub facet: ClaimFacet,
}

/// Guarantees extracted for a single public contract method.
#[derive(Clone, Debug, Serialize)]
pub struct MethodGuarantees {
    /// Generated postconditions whose storage layout or types require host checks.
    #[serde(skip)] // The report binds the channel, not diagnostic wording.
    pub runtime_reasons: BTreeMap<String, &'static str>,
    /// Public parameter `(name, type)` list.
    pub params: Vec<(String, Type)>,
    /// Public return type.
    pub output: Type,
    /// Postcondition claims for this method.
    pub claims: Vec<Claim>,
    /// Principal checked by an allow-list denial rejection claim, if any.
    pub denial_auth: Option<String>,
    /// Whether symbolic inference left this method partially summarized.
    pub partial: bool,
}

/// Complete backend-independent guarantee set extracted from a Soro contract.
#[derive(Clone, Debug, Serialize)]
pub struct Guarantees {
    /// Contract name.
    pub contract: String,
    /// True when the contract includes explicit `spec` clauses or Fungible standard checks.
    pub checked: bool,
    pub(crate) rules: BTreeMap<String, Scenario>,
    /// True when the contract implements the Fungible/SEP-41 profile.
    pub fungible: bool,
    // Bind the checked dependencies while the IR is still available.
    dependencies: [u8; 32],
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
fn dependencies(c: &Contract) -> [u8; 32] {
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

#[doc(hidden)]
pub fn extract(ir: &Typed) -> Guarantees {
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
                vec![("account".into(), Type::Address)],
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
                && let Kind::Local(id) = principal.kind
                && id.0 < f.params.len()
            {
                Some(f.params[id.0].0.clone())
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
        let mut runtime_reasons = BTreeMap::new();
        for claim in &unique {
            if claim.origin != ClaimOrigin::Explicit
                && claim.channel() == Channel::Formal
                && let Err(why) =
                    crate::certora::support::method_support(c, &f.params, &f.output, claim)
            {
                runtime_reasons.insert(claim.text.clone(), why);
            }
        }
        methods.insert(
            f.name.clone(),
            MethodGuarantees {
                runtime_reasons,
                params: f.params.clone(),
                output: f.output.clone(),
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
        dependencies: dependencies(&ir.contract),
        policies,
        invariants,
        methods,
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

fn extract_policies(c: &Contract) -> Vec<PolicyGuarantee> {
    let mut out = vec![];
    for (key, chain) in &c.boundaries {
        for (i, (path, rule)) in chain.iter().enumerate() {
            let Some(check) = rule else {
                continue;
            };
            let pred = &c.functions[check.predicate.0].name;
            let display_pred = pred.trim_start_matches('$').replace('$', ".");
            let error_label = check.error.to_string();
            out.push(PolicyGuarantee {
                function: key.clone(),
                path: path.clone(),
                predicate: pred.into(),
                display_pred,
                negated: check.negated,
                error_label,
                index: i,
                error_code: match check.error {
                    Failure::Contract { code, .. } => Some(code),
                    _ => None,
                },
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

type Env = Vec<Value>;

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

pub(crate) fn skippable(e: &Expr) -> bool {
    matches!(
        e.kind,
        Kind::Literal(_)
            | Kind::Local(_)
            | Kind::Builtin(B::SelfAddress | B::EmptyMap | B::EmptyVec)
            | Kind::Read { .. }
            | Kind::Construct
            | Kind::Field(_)
            | Kind::Variant(_)
            | Kind::Checked(_)
            | Kind::Compare(_)
            | Kind::Logic(_)
            | Kind::Default
            | Kind::Require(_)
    ) && e.args.iter().all(skippable)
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
        let args = &e.args;
        let value = match e.kind {
            Kind::Local(id) => env.get(id.0)?.clone(),
            Kind::Literal(ref lit) => {
                let origin = match lit {
                    Literal::Bool(_) => Origin::Other,
                    _ => match lit.sign()? {
                        std::cmp::Ordering::Less => Origin::Other,
                        sign => Origin::Constant(sign.is_gt()),
                    },
                };
                let text = lit.to_string();
                Value {
                    term: Term::Literal(text.clone()),
                    text,
                    origin,
                }
            }
            Kind::Logic(Logic::Not) => {
                let x = self.expr(c, env, &args[0])?;
                Value::new(
                    Term::Unary("!".into(), Box::new(x.term)),
                    format!("!{}", x.text),
                )
            }
            Kind::Require(_) if self.write.is_none() && e.ty == Type::Address => {
                let key = &args[0];
                let (field, slot) = key.storage();
                if slot.class == StorageClass::Temporary {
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
                if !args[1].is_atom() {
                    return None;
                }
                let key = &args[0];
                let (field, slot) = key.storage();
                if slot.class == StorageClass::Temporary {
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
                    origin: if matches!(d.origin, Origin::Constant(false)) {
                        Origin::ZeroDefault(loc)
                    } else {
                        Origin::Other
                    },
                }
            }
            Kind::Checked(Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul)
            | Kind::Compare(_) => {
                let x = self.expr(c, env, &args[0])?;
                let y = self.expr(c, env, &args[1])?;
                let op = match e.kind {
                    Kind::Checked(op) => op.token(),
                    Kind::Compare(op) => op.token(),
                    _ => unreachable!(),
                };
                let text = format!("({} {op} {})", x.text, y.text);
                let term = Term::Binary(op.into(), Box::new(x.term), Box::new(y.term.clone()));
                if matches!(e.kind, Kind::Checked(_)) {
                    let t = &e.ty;
                    self.add(
                        format!("fits({t}, {text})"),
                        ClaimKind::Fits {
                            ty: t.clone(),
                            expr: term.clone(),
                        },
                    );
                }
                let origin = match (&e.kind, x.origin, y.origin) {
                    (
                        Kind::Checked(Arithmetic::Add),
                        Origin::ZeroDefault(loc),
                        Origin::Nonnegative,
                    ) => Origin::Increment {
                        loc,
                        delta: y.term,
                        amount_text: y.text,
                        constant: None,
                    },
                    (
                        Kind::Checked(Arithmetic::Add),
                        Origin::ZeroDefault(loc),
                        Origin::Constant(positive),
                    ) => Origin::Increment {
                        loc,
                        delta: y.term,
                        amount_text: y.text,
                        constant: Some(positive),
                    },
                    _ => Origin::Other,
                };
                Value { text, origin, term }
            }
            Kind::LocalCall(id) => {
                let f = &c.functions[id.0];
                let mut locals = Env::new();
                for a in args {
                    locals.push(self.expr(c, env, a)?);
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
            [k] if k.ty == Type::Address && skippable(k) => {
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
        let body = crate::spec::without_renewal(f);
        use StmtKind::*;
        for stmt in body.iter() {
            self.budget = self.budget.checked_sub(1)?;
            match &stmt.kind {
                Let { value, .. } => {
                    let x = self.expr(c, &env, value)?;
                    env.push(x);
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
                            terms.push((e.ty.clone(), x.term));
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
                    target,
                    keys,
                    value: rhs,
                } if self.write.is_none() && target.slot.class != StorageClass::Temporary => {
                    let n = &target.name;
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
                        && let Kind::Literal(lit @ Literal::Symbol(_)) = &topic.kind
                    {
                        self.event_topics.push(lit.to_string());
                    }
                }
                Extend { target: None, .. } if stmt.expressions().all(Expr::is_atom) => {}
                Do(value) | Discard(value) if matches!(value.kind, Kind::LocalCall(_)) => {
                    self.expr(c, &env, value)?;
                }
                Do(value) | Discard(value)
                    if matches!(value.kind, Kind::Call(_)) && value.args.iter().all(skippable) =>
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
        if !t.is_integer() && !matches!(t, Type::Address | Type::Bool) {
            return None;
        }
        env.push(Value {
            term: Term::Param(p.clone()),
            text: requirement(&Term::Param(p.clone()), false),
            origin: if t.is_integer() && !t.is_signed() {
                Origin::Nonnegative
            } else {
                Origin::Other
            },
        });
    }
    let mut summary = Summary {
        budget: 128,
        ..Default::default()
    };
    let result = summary.body(c, f, env)?;
    if f.output != Type::Void {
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
    if !f.public || f.output != Type::Void {
        return None;
    }
    let c = &ir.contract;
    let mut claims = vec![];
    let types = f.params.iter().map(|(_, t)| t).collect::<Vec<_>>();
    let arg = |i: usize| f.params[i].0.as_str();
    let authority = || {
        let mut candidates = c.storage.iter().filter(|(n, s)| {
            matches!(n.as_str(), "admin" | "owner" | "next_owner")
                && s.ty == Type::Address
                && s.class != StorageClass::Temporary
                && s.indices.is_empty()
        });
        let (n, _) = candidates.next()?;
        candidates.next().is_none().then_some(n)
    };
    match (f.name.as_str(), types.as_slice()) {
        ("set_admin" | "set_owner", [Type::Address]) | ("upgrade", [Type::Fixed(32)]) => {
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
        ("pause" | "unpause", [] | [Type::Address]) => {
            let getter = c.functions.iter().find(|g| {
                g.public && g.name == "paused" && g.params.is_empty() && g.output == Type::Bool
            })?;
            let result = single_return(&getter.body)?;
            if result.kind != Kind::Default {
                return None;
            }
            let read = &result.args;
            let (n, storage) = read[0].storage();
            if !storage.indices.is_empty()
                || storage.class == StorageClass::Temporary
                || read[1].kind != Kind::Literal(Literal::Bool(false))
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
        ("transfer_from", [Type::Address, Type::Address, Type::Address, Type::I128])
        | ("burn_from", [Type::Address, Type::Address, Type::I128])
        | ("burn", [Type::Address, Type::I128])
        | ("approve", [Type::Address, Type::Address, Type::I128, Type::U32])
        | (
            "transfer",
            [
                Type::Address,
                Type::MuxedAddress | Type::Address,
                Type::I128,
            ],
        )
        | ("mint", [Type::Address, Type::I128]) => {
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
                labels.push(if **t == Type::MuxedAddress {
                    format!("address({})", arg(j))
                } else {
                    arg(j).into()
                });
            }
            let payload_label = match method {
                "mint" | "burn" | "burn_from" if schema(c, "Amount", &[("amount", Type::I128)]) => {
                    Some(format!("Amount({})", arg(i)))
                }
                "approve"
                    if schema(
                        c,
                        "AllowanceData",
                        &[("amount", Type::I128), ("live_until_ledger", Type::U32)],
                    ) =>
                {
                    Some(format!("AllowanceData({}, {})", arg(i), arg(3)))
                }
                "transfer"
                    if *types[1] == Type::MuxedAddress
                        && schema(
                            c,
                            "Payment",
                            &[
                                ("amount", Type::I128),
                                ("to_muxed_id", Type::U64.optional()),
                            ],
                        )
                        && schema(c, "Amount", &[("amount", Type::I128)]) =>
                {
                    Some(format!("payment({}, muxed_id({}))", arg(i), arg(1)))
                }
                "transfer_from" if schema(c, "Amount", &[("amount", Type::I128)]) => {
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
            if delegated && let Some((field, _)) = c.storage.iter().find(|(_, s)| {
                s.class == StorageClass::Temporary
                    && matches!(&s.key, StorageKey::Tagged(tag) if tag == "Allowance")
                    && matches!(s.indices.as_slice(), [Type::Named(key)] if key == "AllowanceKey")
                    && s.ty.name() == Some("AllowanceData")
            })
                && schema(
                    c,
                    "AllowanceKey",
                    &[("owner", Type::Address), ("spender", Type::Address)],
                )
                && schema(
                    c,
                    "AllowanceData",
                    &[("amount", Type::I128), ("live_until_ledger", Type::U32)],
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
