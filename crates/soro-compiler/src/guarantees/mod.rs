//! Backend-independent contract guarantees: authored specs, the Fungible profile,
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
    syntax::{BinaryOp, StmtKind},
};
use infer::{Summary, summarize};
use lock::dependencies;
use profiles::{extract_policies, fungible_claims};
use serde::Serialize;
use std::{collections::BTreeMap, sync::Arc};

/// Canonical evidence key. Identical obligations share observations across
/// origins, but never across methods or distinct policy facets.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ClaimId {
    /// Public method or `*` for a contract-wide obligation.
    pub method: String,
    obligation: Arc<Obligation>,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Obligation {
    Rollback,
    Policy {
        guard: String,
        facet: PolicyFacet,
    },
    Scenario(String),
    Invariant {
        term: Term,
        binders: Vec<(String, Type)>,
    },
    Denial(String),
    Ensures {
        kind: ClaimKind,
        before_upgrade: bool,
        text: String,
    },
    MethodCoverage,
    Witness(String),
}

impl ClaimId {
    fn new(method: &str, obligation: Obligation) -> Self {
        Self {
            method: method.into(),
            obligation: Arc::new(obligation),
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
    /// Whether this claim applies to calls with authorization denied.
    pub fn is_denial(&self) -> bool {
        matches!(self.obligation.as_ref(), Obligation::Denial(_))
    }

    /// Method condition that can be tested against an invocation.
    pub fn postcondition(&self) -> Option<&ClaimKind> {
        match self.obligation.as_ref() {
            Obligation::Ensures {
                kind,
                before_upgrade: false,
                ..
            } => Some(kind),
            _ => None,
        }
    }

    /// Invariant observable without assigning arbitrary keys.
    pub fn unquantified(&self) -> Option<&Term> {
        match self.obligation.as_ref() {
            Obligation::Invariant { term, binders } if binders.is_empty() => Some(term),
            _ => None,
        }
    }
    /// The separate non-return part of a policy naming a specific error.
    pub fn non_return(&self) -> Option<Self> {
        match self.obligation.as_ref() {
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
        match self.obligation.as_ref() {
            Obligation::Rollback => "on_failure",
            Obligation::Policy { .. } => "policy",
            Obligation::Scenario(_) => "rule",
            Obligation::Invariant { .. } => "invariant",
            Obligation::Denial(_) => "rejects",
            Obligation::Ensures { .. } => "ensures",
            Obligation::MethodCoverage => "method",
            Obligation::Witness(_) => "witness",
        }
    }

    /// Render only at the report, lock or diagnostics boundary.
    pub fn statement(&self) -> String {
        match self.obligation.as_ref() {
            Obligation::Rollback => "on_failure rollback".into(),
            Obligation::Policy { guard, facet } => match facet {
                PolicyFacet::NonReturn => format!("policy {guard} (no return on guard failure)"),
                PolicyFacet::Trap => format!("policy {guard} else trap"),
                PolicyFacet::ErrorIdentity(label) => format!("policy {guard} else {label}"),
            },
            Obligation::Scenario(text) | Obligation::Witness(text) => text.clone(),
            Obligation::Invariant { term, binders } => {
                let body = requirement(term, false);
                if binders.is_empty() {
                    format!("invariant {body}")
                } else {
                    let names = binders
                        .iter()
                        .map(|(n, t)| format!("{n}: {t}"))
                        .collect::<Vec<_>>();
                    format!("invariant forall {} => {body}", names.join(", "))
                }
            }
            Obligation::Denial(who) => denial_claim(who),
            Obligation::Ensures { text, .. } => format!("ensures {text}"),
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
    // A preceding guard may legitimately reject with a different code.
    pub(crate) fn expected_error(&self) -> Option<u32> {
        self.error_code.filter(|_| self.index == 0)
    }

    pub(crate) fn formal_id(&self) -> ClaimId {
        let id = self.id();
        if self.expected_error().is_some() {
            id
        } else {
            id.non_return().unwrap_or(id)
        }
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
    /// Provenance of the invariant.
    pub origin: ClaimOrigin,
    #[serde(skip)]
    pub(crate) unsupported: Option<&'static str>,
}

impl Invariant {
    /// The obligation includes all universal quantifiers.
    pub fn id(&self) -> ClaimId {
        ClaimId::new(
            "*",
            Obligation::Invariant {
                term: self.term.clone(),
                binders: self.binders.clone(),
            },
        )
    }

    pub(crate) fn channel(&self) -> Channel {
        if self.origin == ClaimOrigin::Inferred && self.unsupported.is_some() {
            Channel::Runtime
        } else {
            Channel::Formal
        }
    }
}

/// Structured semantics of a method-level guarantee claim.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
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
    Authorized {
        index: usize,
        principal: Term,
        scoped: Option<Vec<(Type, Term)>>,
    },
    Unchanged {
        field: String,
        except: Option<Term>,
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
    Upgrade(usize),
    Allowance(String),
}

/// Native clauses run with the source spec. Ordering requires static review.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[doc(hidden)]
pub enum ClaimFacet {
    Whole,
    Native,
    // A mathematical consequence of an increment, even when the same
    // comparison is evaluated separately in the method.
    Growth,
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
    #[serde(skip)]
    pub(crate) unsupported: Option<&'static str>,
}

/// Guarantees extracted for a single public contract method.
#[derive(Clone, Debug, Serialize)]
pub struct MethodGuarantees {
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

impl MethodGuarantees {
    /// Runtime rejection required when the host enforces an empty authorization list.
    pub fn denial(&self, method: &str) -> Option<ClaimId> {
        self.denial_auth
            .as_ref()
            .map(|who| ClaimId::new(method, Obligation::Denial(who.clone())))
    }
}

/// Contract guarantees classified for the selected proof domain.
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
    /// Evidence follows the typed obligation. A getter and a host counter can
    /// have the same spelling, as can a return value and a storage write.
    pub fn id(&self, method: &str) -> ClaimId {
        ClaimId::new(
            method,
            Obligation::Ensures {
                kind: self.kind.clone(),
                before_upgrade: self.facet == ClaimFacet::BeforeUpgrade,
                text: self.text.clone(),
            },
        )
    }

    fn predicate(term: Term, origin: ClaimOrigin, facet: ClaimFacet) -> Self {
        Self {
            text: requirement(&term, false),
            kind: ClaimKind::Predicate(term),
            origin,
            facet,
            unsupported: None,
        }
    }

    // A write also requires the exact declared wire type on the host.
    fn store(field: String, keys: Vec<Term>, value: Term) -> Self {
        let target = lock::storage_path(&field, &keys);
        Self {
            text: format!("{target} == {}", requirement(&value, true)),
            kind: ClaimKind::Store { field, keys, value },
            origin: ClaimOrigin::Inferred,
            facet: ClaimFacet::Whole,
            unsupported: None,
        }
    }

    pub(crate) fn channel(&self) -> Channel {
        if self.facet == ClaimFacet::BeforeUpgrade {
            Channel::Audit
        } else if self.origin != ClaimOrigin::Explicit && self.unsupported.is_some() {
            Channel::Runtime
        } else {
            Channel::Formal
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
            if policy.names_error() && policy.expected_error().is_none() {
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
            rows.push(ReportClaim {
                id: inv.id(),
                origin: inv.origin.label(),
                channel: inv.channel(),
                reason: inv.unsupported,
            });
        }
        for (method, guarantees) in &self.methods {
            if let Some(id) = guarantees.denial(method) {
                rows.push(row(id, "inferred", Runtime));
            }
            for claim in &guarantees.claims {
                rows.push(ReportClaim {
                    id: claim.id(method),
                    origin: claim.origin.label(),
                    channel: claim.channel(),
                    reason: claim.unsupported,
                });
            }
        }
        rows
    }
}

pub(crate) fn extract(ir: &Typed, bounded_i128: bool) -> Guarantees {
    let c = &ir.contract;
    let policies = extract_policies(c);

    // Keep one obligation per typed predicate, preferring the authored origin.
    let mut invariants: Vec<Invariant> = vec![];
    let mut invariant = |binders, term, origin| {
        if let Some(prior) = invariants
            .iter_mut()
            .find(|prior| prior.term == term && prior.binders == binders)
        {
            if origin == ClaimOrigin::Explicit {
                prior.origin = origin;
            }
            return;
        }
        invariants.push(Invariant {
            unsupported: crate::certora::support::term_support(c, &term, bounded_i128).err(),
            binders,
            term,
            origin,
        });
    };
    for (origin, term) in &ir.spec.invariants {
        invariant(vec![], term.clone(), *origin);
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
            if summary.written_field() != Some(field.as_str()) {
                return true;
            }
            written = true;
            summary.monotone
        });
        if !supported || !written {
            continue;
        }
        let (binders, keys) = if storage.indices.is_empty() {
            (vec![], vec![])
        } else {
            (
                vec![("account".into(), Type::Address)],
                vec![Term::Param("account".into())],
            )
        };
        let term = Term::Binary(
            BinaryOp::Ge,
            Box::new(Term::Read {
                old: false,
                name: field.clone(),
                getter: None,
                keys,
                default: Some(Box::new(Term::Literal("0".into()))),
            }),
            Box::new(Term::Literal("0".into())),
        );
        invariant(binders, term, ClaimOrigin::Inferred);
    }

    let mut methods = BTreeMap::new();
    for (f, summary) in entries {
        let mut claims = fungible_claims(ir, f).unwrap_or_default();
        let post = ir.spec.methods.get(&f.name);
        if let Some(terms) = post {
            for (origin, term) in terms {
                claims.push(Claim::predicate(term.clone(), *origin, ClaimFacet::Native));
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
        let address_orderings = if let Some(summary) = summary {
            claims.extend(summary.claims);
            summary.address_orderings
        } else {
            vec![]
        };
        let mut unique: Vec<Claim> = vec![];
        for claim in claims {
            if let Some(prior) = unique.iter_mut().find(|prior| {
                prior.kind == claim.kind
                    && (matches!(claim.kind, ClaimKind::Predicate(_)) || prior.facet == claim.facet)
            }) {
                if claim.origin == ClaimOrigin::Explicit {
                    *prior = claim;
                }
            } else {
                unique.push(claim);
            }
        }
        for claim in &mut unique {
            claim.unsupported = crate::certora::support::method_support(
                c,
                f,
                claim,
                &address_orderings,
                bounded_i128,
            )
            .err();
        }
        methods.insert(
            f.name.clone(),
            MethodGuarantees {
                params: f.params.clone(),
                output: f.output.clone(),
                claims: unique,
                denial_auth,
                partial,
            },
        );
    }

    let fungible = ir.spec.fungible.is_some();
    Guarantees {
        contract: c.name.clone(),
        checked: c.spec.is_some() || fungible,
        rules: ir.spec.rules.clone(),
        fungible,
        dependencies: dependencies(&ir.contract),
        policies,
        invariants,
        methods,
    }
}
