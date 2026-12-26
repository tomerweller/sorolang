//! Backend-independent contract guarantees: authored specs, standard profiles,
//! module policies, and bounded straight-line symbolic inference.
mod infer;
mod lock;
mod profiles;

pub use crate::spec::ClaimOrigin;
pub(crate) use infer::skippable;
#[doc(hidden)]
pub use lock::requirement;

use crate::{
    ir::{Func, Kind, Type, Typed},
    spec::{Scenario, Term},
    syntax::StmtKind,
};
use infer::{Summary, summarize};
use lock::dependencies;
use profiles::{Profile, extract_policies, select_profile};
use serde::Serialize;
use std::collections::BTreeMap;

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
