//! Effects propagate through the checked call graph. Only reports assign
//! labels to them; a storage name never identifies a host operation.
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
