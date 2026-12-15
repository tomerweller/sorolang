//! A whole module needs a checked proof for every public function. The
//! selected-export runner can check subsets; this certificate cannot.
use super::{Result, err};
use crate::{ir::Typed, lean::checked};
use std::fmt::Write;

macro_rules! libraries {
    ($($name:literal),+ $(,)?) => {
        [$(include_str!(concat!("../../../../lean/", $name, ".lean"))),+]
    };
}

pub(super) fn semantics(ir: &Typed) -> String {
    let sources = libraries![
        "WasmTarget",
        "WasmDecode",
        "WasmExpr",
        "WasmExecution",
        "WasmIncrement",
        "ExportSlice",
        "CheckedView",
        "WasmKeyMemory",
        "IndexedFrames",
        "CheckedRole",
        "IndexedImage",
        "RankFrames",
        "CheckedRank",
        "RankImage",
        "CountFrames",
        "CheckedCount",
        "CountImage",
        "GroupFrames",
        "CheckedGroups",
        "GroupImage",
        "MemberFrames",
        "CheckedMember",
        "MemberImage",
        "CheckedAdmin",
        "AdminFrames",
        "AdminImage",
        "SetterFrames",
        "CheckedSetter",
        "SetterImage",
        "RenounceFrames",
        "CheckedRenounce",
        "RenounceImage",
        "TransferFrames",
        "TransferImage",
        "TransferBranches",
        "TransferLocals",
        "CheckedTransfer",
        "RequiredRead",
        "AcceptFrames",
        "AcceptImage",
        "CheckedAccept",
        "RemovalEffects",
        "RemovalMove",
        "RemovalErase",
        "RemovalFrames",
        "RemovalCallers",
        "RemovalImage",
        "CheckedRemoval",
        "RemovalRuntime",
        "RemovalAgreement",
        "RemovalGate",
        "GrantFrames",
        "GrantAppend",
        "GrantImage",
        "CheckedGrant",
        "GrantRuntime",
        "GrantAgreement",
        "ManagerUpgrade",
        "ScoreWrite",
        "ScoreSource",
        "ScoreRead",
        "ScoreRuntime",
    ];
    let mut out = String::new();
    let legacy = libraries!["WasmFrames", "EmptySeeds", "RoleSeeds", "LegacyScore"];
    for source in sources
        .into_iter()
        .chain(legacy.into_iter().filter(|_| is_legacy(ir)))
    {
        for line in source.lines().filter(|l| !l.starts_with("import ")) {
            writeln!(out, "{line}").unwrap();
        }
    }
    // Keep the generated model's opens and options local.
    out.push_str("\nsection\n");
    out
}

macro_rules! view {
    ($name:literal, $proof:literal, $key:literal) => {
        (
            $name,
            $proof,
            $key,
            include_str!(concat!("../../../../lean/", $proof, ".lean.in")),
        )
    };
}
type View = (&'static str, &'static str, &'static str, &'static str);
const SHARED: &[View] = &[
    view!("get_admin", "AdminView", "ENTRY"),
    view!("get_role_admin", "RoleView", "ROLE"),
    view!("has_role", "RankView", "RANK"),
    view!("get_role_member_count", "CountView", "COUNT"),
    view!("get_existing_roles", "GroupView", "GROUP"),
    view!("get_role_member", "MemberView", "MEMBER"),
    view!("set_role_admin", "SetterView", "SET"),
    view!("renounce_admin", "RenounceView", "RENOUNCE"),
    view!("transfer_admin_role", "TransferView", "TRANSFER"),
    view!("accept_admin_transfer", "AcceptView", "ACCEPT"),
    view!("revoke_role", "RevokeView", "REVOKE"),
    view!("renounce_role", "RenounceRoleView", "SELF"),
    view!("grant_role", "GrantView", "GRANT"),
    view!("upgrade", "ManagerView", "UPGRADE"),
];
const CURRENT: &[View] = &[
    view!("set_score", "ScoreView", "SCORE"),
    view!("get_score", "MigrationView", "READ"),
];
const LEGACY: &[View] = &[
    view!("__constructor", "SeedsView", "SEEDS"),
    view!("set_score", "LegacyWriteView", "LEGACYWRITE"),
    view!("get_score", "LegacyReadView", "LEGACYREAD"),
];

fn is_legacy(ir: &Typed) -> bool {
    ir.contract
        .functions
        .iter()
        .any(|f| f.public && f.name == "set_score" && f.params.len() == 2)
}

fn registry(ir: &Typed) -> impl Iterator<Item = &'static View> + Clone + use<> {
    SHARED
        .iter()
        .chain(if is_legacy(ir) { LEGACY } else { CURRENT })
}

pub(super) fn covers(ir: &Typed) -> bool {
    let public = ir.contract.functions.iter().filter(|f| f.public);
    public.clone().count() == registry(ir).count()
        && registry(ir).all(|(name, ..)| public.clone().any(|f| f.name == *name))
}

pub(super) fn bridge(ir: &Typed, wasm: &[u8], model: &str) -> Result<String> {
    let directory = super::super::interface::checked(ir, wasm)?;
    let public = ir
        .contract
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.public)
        .map(|(j, f)| format!("({:?},{j},{})", f.name.as_bytes(), f.params.len()))
        .collect::<Vec<_>>()
        .join(",");
    let mut out = String::from("end\n");
    let mut gate = include_str!("../../../../lean/OnlyAdmin.lean.in").to_owned();
    let mut claims = Vec::new();
    for &(name, proof, key, template) in registry(ir) {
        let entry = checked::export(ir, name).map_err(err)?;
        let mut body = template.to_owned();
        let marker = format!("@{key}@");
        if gate.contains(&marker) {
            // Lean reattaches the continuation and proves equality to the
            // original model. This split is only an untrusted witness.
            let (_, tail) = model
                .split_once(&format!("\ndef f_{name} "))
                .ok_or("missing administrator caller")?;
            let (function, _) = tail.split_once("\ndef ").ok_or("missing model boundary")?;
            let rest = function.lines().skip(3).collect::<Vec<_>>().join("\n");
            gate = gate
                .replace(&marker, &entry)
                .replace(&format!("@{key}_REST@"), &rest);
        } else {
            body = body.replace(&marker, &entry);
        }
        if name == "get_admin" {
            body = body
                .replace("@WASM@", &format!("{wasm:?}"))
                .replace("@METADATA@", &directory["metadata"].to_string())
                .replace("@ARITIES@", &directory["arities"].to_string())
                .replace("@PUBLIC@", &format!("[{public}]"));
        }
        if name == "set_role_admin" {
            out.push_str("@GATE@\n");
        }
        writeln!(out, "{body}").unwrap();
        for theorem in ["finishes", "agrees", "composed"] {
            claims.push(format!("``{proof}.{theorem}"));
        }
    }
    out = out
        .replace("@GATE@", &gate)
        .replace("@MODEL@", &format!("Soro_{}", ir.contract.name));
    let names = registry(ir)
        .map(|(name, ..)| format!("{:?}", name.as_bytes()))
        .collect::<Vec<_>>()
        .join(",");
    out.push_str(
        &include_str!("../../../../lean/CompleteViews.lean.in")
            .replace("@NAMES@", &names)
            .replace("@CLAIMS@", &claims.join(",")),
    );
    Ok(out)
}
