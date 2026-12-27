//! Effects propagate through the checked call graph. Only reports assign
//! labels to them; a storage name never identifies a host operation.
use super::{Func, Map, Result, Set};

type Effects = Map<String, Set<Effect>>;

/// Visit public roots first to discover every reachable function, including
/// fold callbacks and policy guards. Check unused declarations afterwards.
pub(super) fn propagate(
    functions: &[Func],
    graph: &Map<String, (Set<Effect>, Set<String>)>,
) -> Result<(Effects, Set<String>)> {
    let mut effects = Effects::new();
    let mut reachable = Set::new();
    let mut active = Set::new();
    let mut path = Vec::new();
    let roots = functions.iter().filter(|f| f.public);
    for root in roots.chain(functions) {
        if effects.contains_key(&root.name) {
            continue;
        }
        // Complete callees before callers without recursion on the Rust stack.
        path.push((&root.name, graph[&root.name].1.iter()));
        active.insert(&root.name);
        while let Some((name, calls)) = path.last_mut() {
            if let Some(next) = calls.find(|n| !effects.contains_key(*n)) {
                if !active.insert(next) {
                    let at = functions.iter().find(|f| f.name == *next).unwrap().at;
                    let cycle = path
                        .iter()
                        .map(|(n, _)| n.as_str())
                        .skip_while(|n| *n != next)
                        .chain([next.as_str()])
                        .collect::<Vec<_>>()
                        .join(" -> ");
                    return Err((at, format!("recursive call cycle involving {cycle}")));
                }
                path.push((next, graph[next].1.iter()));
                continue;
            }
            let (own, callees) = &graph[*name];
            let mut all = own.clone();
            for callee in callees {
                all.extend(effects[callee].iter().cloned());
            }
            if root.public {
                reachable.insert((*name).clone());
            }
            effects.insert((*name).clone(), all);
            active.remove(*name);
            path.pop();
        }
    }
    Ok((effects, reachable))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Effect {
    Read(String),
    Write(String),
    Delete(String),
    Extend(String),
    ExtendInstance,
    Env(Environment),
    Fail(String),
    Trap(Trap),
    Auth(Scope),
    AuthorizeCalls,
    DelegateAuth,
    Call(String),
    TryCall(String),
    Invoke,
    Deploy,
    Upgrade,
    Emit,
    Log,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Environment {
    DelegatedSigners,
    LedgerSequence,
    LedgerTimestamp,
    MaxLiveUntilLedger,
    NetworkId,
    SelfAddress,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Trap {
    Arithmetic,
    Bounds,
    Decode,
    Explicit,
    Host,
    Signature,
    Unwrap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Scope {
    Full,
    Scoped,
}

impl Effect {
    pub(super) fn allowed_in_view(&self) -> bool {
        matches!(
            self,
            Self::Read(_) | Self::Env(_) | Self::Fail(_) | Self::Trap(_)
        )
    }

    pub fn label(&self) -> (&'static str, Option<&str>) {
        match self {
            Self::Read(n) => ("read", Some(n)),
            Self::Write(n) => ("write", Some(n)),
            Self::Delete(n) => ("delete", Some(n)),
            Self::Extend(n) => ("ttl", Some(n)),
            Self::ExtendInstance => ("ttl", Some("instance")),
            Self::Env(source) => (
                "env",
                Some(match source {
                    Environment::DelegatedSigners => "delegated_signers",
                    Environment::LedgerSequence => "ledger_sequence",
                    Environment::LedgerTimestamp => "ledger_timestamp",
                    Environment::MaxLiveUntilLedger => "max_live_until_ledger",
                    Environment::NetworkId => "network_id",
                    Environment::SelfAddress => "self",
                }),
            ),
            Self::Fail(n) => ("fail", Some(n)),
            Self::Trap(reason) => (
                "trap",
                Some(match reason {
                    Trap::Arithmetic => "arithmetic",
                    Trap::Bounds => "bounds",
                    Trap::Decode => "decode",
                    Trap::Explicit => "explicit",
                    Trap::Host => "host",
                    Trap::Signature => "signature",
                    Trap::Unwrap => "unwrap",
                }),
            ),
            Self::Auth(Scope::Full) => ("auth", Some("full")),
            Self::Auth(Scope::Scoped) => ("auth", Some("scoped")),
            Self::AuthorizeCalls => ("authorize_calls", None),
            Self::DelegateAuth => ("delegate_auth", None),
            Self::Call(n) => ("call", Some(n)),
            Self::TryCall(n) => ("try", Some(n)),
            Self::Invoke => ("invoke", None),
            Self::Deploy => ("deploy", None),
            Self::Upgrade => ("upgrade", None),
            Self::Emit => ("emit", None),
            Self::Log => ("log", None),
        }
    }
}
