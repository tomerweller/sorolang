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
    let extra: &[&str] = match family(ir) {
        Family::Current => &[],
        Family::Legacy => &libraries!["WasmFrames", "EmptySeeds", "RoleSeeds", "LegacyScore"],
        Family::Policy
        | Family::Auditor
        | Family::TransferAllow
        | Family::Country(_)
        | Family::Asset
        | Family::Balance
        | Family::Supply => &libraries![
            "WasmFrames",
            "EmptySeeds",
            "RoleSeeds",
            "ListedRead",
            "ListedWrite",
            "ListedRuntime",
            "SingletonSeeds",
            "ManagerSeeds",
            "SeedRuntime"
        ],
    };
    let specific: &[&str] = match family(ir) {
        Family::Balance => &libraries![
            "LiteralExport",
            "RenewRequired",
            "ControllerWrite",
            "RegistryWrite",
            "RegistryRuntime",
            "PresetRead",
            "PresetMark",
            "WideCompare",
            "SignedLimbs",
            "Nonnegative",
            "SupplyEffect",
            "EmptyHook",
            "SupplyWrite",
            "SupplyRuntime",
            "SupplyRead",
            "IdBalance",
            "SupplyPreset",
            "SupplyPresetRuntime",
            "IdPreset",
            "IdPresetRuntime",
            "AddressFold",
            "ScopedRead",
            "ScopedChange",
            "ScopedRuntime",
            "ScopedBatch",
            "UnionTag",
            "LongUnionTag",
            "RelationPayload",
            "RelationCases",
            "RelationCode",
            "RelationImage",
            "RelationValues",
            "RelationSource",
            "LookupFrames",
            "CountryRead",
            "LookupImage",
            "LookupRuntime",
            "RegistryFold",
            "RegistryLoop",
            "RegistrySource",
            "RegistryImage",
            "IdBatch",
            "IdBatchRuntime",
            "AssetCall",
            "RegistryReceive",
            "ReceiveRuntime",
            "BalanceRegistry",
            "BalanceHook",
            "SupplyLimbs",
            "SupplyHook",
            "SupplyNumbers",
            "SupplyHookRuntime",
            "SupplyHookFrames",
            "BalanceMath",
            "BalanceRuntime",
            "BalanceCredit",
            "CreditRuntime",
            "TransferKind",
            "TransferMatch",
            "TransferFields",
            "TransferCases",
            "TransferDispatch",
            "BalanceEntry",
            "BalanceTransfer",
            "BalanceRecovery",
            "TransferHook",
            "BalanceMove",
            "BalanceCaller"
        ],
        Family::Country(_) => &libraries![
            "LiteralExport",
            "RenewRequired",
            "EmptyHook",
            "ControllerWrite",
            "WideCompare",
            "ScopedRead",
            "ScopedChange",
            "ScopedRuntime",
            "AddressFold",
            "ScopedBatch",
            "UnionTag",
            "TransferKind",
            "TransferMatch",
            "TransferFields",
            "TransferCases",
            "TransferDispatch",
            "TransferHook",
            "AssetCall",
            "RegistryWrite",
            "RegistryRuntime",
            "PresetRead",
            "PresetMark",
            "SignedLimbs",
            "Nonnegative",
            "SupplyEffect",
            "CountryRead",
            "CountryFold",
            "CountryChange",
            "CountryFrames",
            "CountryRuntime",
            "LongUnionTag",
            "RelationPayload",
            "RelationCases",
            "RelationCode",
            "RelationImage",
            "RelationValues",
            "RelationSource",
            "LookupFrames",
            "LookupImage",
            "LookupRuntime",
            "RegistrySource",
            "RegistryFold",
            "RegistryLoop",
            "RegistryImage",
            "RegistryReceive",
            "ReceiveRuntime",
            "CountryHook",
            "CountryTransfer"
        ],
        Family::Supply => &libraries![
            "LiteralExport",
            "RenewRequired",
            "EmptyHook",
            "ControllerWrite",
            "WideCompare",
            "ScopedRead",
            "ScopedChange",
            "UnionTag",
            "TransferKind",
            "TransferMatch",
            "TransferFields",
            "TransferCases",
            "TransferDispatch",
            "EmptyTransfer",
            "RegistryWrite",
            "RegistryRuntime",
            "PresetRead",
            "PresetMark",
            "SignedLimbs",
            "SupplyRead",
            "Nonnegative",
            "SupplyEffect",
            "SupplyWrite",
            "SupplyRuntime",
            "SupplyPreset",
            "SupplyPresetRuntime",
            "SupplyLimbs",
            "SupplyHook",
            "SupplyHookFrames",
            "SupplyNumbers",
            "SupplyHookRuntime"
        ],
        Family::Asset => &libraries![
            "RenewRequired",
            "EmptyHook",
            "ControllerWrite",
            "AssetCall",
            "AssetRuntime",
            "AssetAdmin",
            "AssetInit"
        ],
        Family::Auditor => &libraries![
            "RenewRequired",
            "FixedRead",
            "FixedRuntime",
            "WideCompare",
            "PointGuards",
            "PointBody",
            "PointRuntime",
            "PointSource",
            "KeyUpdate",
            "KeyRuntime"
        ],
        Family::TransferAllow => &libraries![
            "LiteralExport",
            "RenewRequired",
            "EmptyHook",
            "ControllerWrite",
            "WideCompare",
            "ScopedRead",
            "ScopedChange",
            "ScopedRuntime",
            "AddressFold",
            "ScopedBatch",
            "UnionTag",
            "TransferKind",
            "TransferMatch",
            "TransferFields",
            "TransferCases",
            "TransferDispatch",
            "TransferHook"
        ],
        _ => &[],
    };
    for source in sources
        .into_iter()
        .chain(extra.iter().chain(specific).copied())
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
];
const CURRENT: &[View] = &[
    view!("upgrade", "ManagerView", "UPGRADE"),
    view!("set_score", "ScoreView", "SCORE"),
    view!("get_score", "MigrationView", "READ"),
];
const LEGACY: &[View] = &[
    view!("upgrade", "ManagerView", "UPGRADE"),
    view!("__constructor", "SeedsView", "SEEDS"),
    view!("set_score", "LegacyWriteView", "LEGACYWRITE"),
    view!("get_score", "LegacyReadView", "LEGACYREAD"),
];

const WRITE: &str = include_str!("../../../../lean/ListedWriteView.lean.in");
const POLICY: &[View] = &[
    view!("allowed", "ListedView", "LISTED"),
    view!("is_authorized", "PolicyView", "POLICY"),
    ("allow", "AllowView", "CHANGE", WRITE),
    ("disallow", "DisallowView", "CHANGE", WRITE),
    view!("__constructor", "ManagerSeedsView", "MANAGERSEEDS"),
];
const KEY_UPDATE: &str = include_str!("../../../../lean/KeyView.lean.in");
const AUDITOR: &[View] = &[
    view!("get_key", "FixedView", "FIXED"),
    ("register_key", "RegisterView", "REGISTER", KEY_UPDATE),
    ("rotate_key", "RotateView", "ROTATE", KEY_UPDATE),
    view!("__constructor", "ManagerSeedsView", "MANAGERSEEDS"),
];

const SCOPED_CHANGE: &str = include_str!("../../../../lean/ScopedChangeView.lean.in");
const BATCH: &str = include_str!("../../../../lean/ScopedBatchView.lean.in");
const HOOK: &str = include_str!("../../../../lean/EmptyHookView.lean.in");
const TRANSFER_ALLOW: &[View] = &[
    view!("is_user_allowed", "ScopedView", "SCOPED"),
    (
        "allow_user",
        "AllowUserView",
        "SCOPED_CHANGE",
        SCOPED_CHANGE,
    ),
    (
        "disallow_user",
        "DisallowUserView",
        "SCOPED_CHANGE",
        SCOPED_CHANGE,
    ),
    ("batch_allow_users", "BatchAllowView", "BATCH", BATCH),
    ("batch_disallow_users", "BatchDisallowView", "BATCH", BATCH),
    view!("on_transfer", "TransferHookView", "TRANSFER_HOOK"),
    view!("name", "LiteralView", "LITERAL"),
    view!("get_compliance_address", "ControllerView", "CONTROLLER"),
    view!(
        "set_compliance_address",
        "ControllerWriteView",
        "WRITE_CONTROLLER"
    ),
    ("on_created", "CreatedView", "HOOK", HOOK),
    ("on_destroyed", "DestroyedView", "HOOK", HOOK),
    view!("__constructor", "ManagerSeedsView", "MANAGERSEEDS"),
];

const COUNTRY_CHANGE: &str = include_str!("../../../../lean/CountryChangeView.lean.in");
macro_rules! country {
    ($query:literal, $(($name:literal,$view:literal)),+) => {
        &[
            view!("name","LiteralView","LITERAL"),
            view!("get_compliance_address","ControllerView","CONTROLLER"),
            view!("set_compliance_address","ControllerWriteView","WRITE_CONTROLLER"),
            view!("set_identity_registry_storage","RegistryView","REGISTRY"),
            view!($query,"CountryView","COUNTRY"),
            $(($name,$view,"COUNTRY_CHANGE",COUNTRY_CHANGE),)+
            ("on_destroyed","DestroyedView","HOOK",HOOK),
            ("on_created","CreatedView","COUNTRY_CREATED",include_str!("../../../../lean/CountryCreated.lean.in")),
            view!("on_transfer","CountryTransferView","COUNTRY_TRANSFER"),
            view!("__constructor","ManagerSeedsView","MANAGERSEEDS"),
        ]
    };
}
const COUNTRY_ALLOW: &[View] = country!(
    "is_country_allowed",
    ("add_allowed_country", "AddAllowedCountryView"),
    ("remove_allowed_country", "RemoveAllowedCountryView"),
    ("batch_allow_countries", "BatchAllowCountriesView"),
    ("batch_disallow_countries", "BatchDisallowCountriesView")
);
const COUNTRY_RESTRICT: &[View] = country!(
    "is_country_restricted",
    ("add_country_restriction", "AddCountryRestrictionView"),
    ("remove_country_restriction", "RemoveCountryRestrictionView"),
    ("batch_restrict_countries", "BatchRestrictCountriesView"),
    ("batch_unrestrict_countries", "BatchUnrestrictCountriesView")
);

const SUPPLY_READ: &str = include_str!("../../../../lean/SupplyView.lean.in");
const BALANCE_HOOK: &str = include_str!("../../../../lean/BalanceEntryView.lean.in");
const BALANCE: &[View] = &[
    view!("name", "LiteralView", "LITERAL"),
    view!("get_compliance_address", "ControllerView", "CONTROLLER"),
    view!(
        "set_compliance_address",
        "ControllerWriteView",
        "WRITE_CONTROLLER"
    ),
    view!("set_identity_registry_storage", "RegistryView", "REGISTRY"),
    view!("is_preset_completed", "PresetView", "PRESET"),
    view!("mark_preset_completed", "PresetMarkView", "MARK"),
    ("get_max_balance", "MaxBalanceView", "SUPPLY", SUPPLY_READ),
    (
        "set_max_balance",
        "MaxWriteView",
        "SUPPLY_WRITE",
        include_str!("../../../../lean/SupplyWriteView.lean.in"),
    ),
    view!("get_id_balance", "IdBalanceView", "ID_BALANCE"),
    view!("preset_id_balance", "IdPresetView", "ID_PRESET"),
    view!("batch_preset_id_balances", "IdBatchView", "ID_BATCH"),
    (
        "on_destroyed",
        "DestroyedView",
        "BALANCE_HOOK",
        BALANCE_HOOK,
    ),
    ("on_created", "CreatedView", "BALANCE_HOOK", BALANCE_HOOK),
    view!("on_transfer", "BalanceTransferView", "BALANCE_TRANSFER"),
    view!("__constructor", "ManagerSeedsView", "MANAGERSEEDS"),
];
const SUPPLY_HOOK: &str = include_str!("../../../../lean/SupplyHookView.lean.in");
const SUPPLY: &[View] = &[
    view!("name", "LiteralView", "LITERAL"),
    view!("get_compliance_address", "ControllerView", "CONTROLLER"),
    view!(
        "set_compliance_address",
        "ControllerWriteView",
        "WRITE_CONTROLLER"
    ),
    view!("is_preset_completed", "PresetView", "PRESET"),
    view!("mark_preset_completed", "PresetMarkView", "MARK"),
    view!("on_transfer", "EmptyTransferView", "EMPTY_TRANSFER"),
    ("get_supply_count", "SupplyCountView", "SUPPLY", SUPPLY_READ),
    ("get_supply_limit", "SupplyLimitView", "SUPPLY", SUPPLY_READ),
    view!("set_supply_limit", "SupplyWriteView", "SUPPLY_WRITE"),
    view!("preset_supply_count", "SupplyPresetView", "SUPPLY_PRESET"),
    ("on_created", "CreatedView", "SUPPLY_HOOK", SUPPLY_HOOK),
    ("on_destroyed", "DestroyedView", "SUPPLY_HOOK", SUPPLY_HOOK),
    view!("__constructor", "ManagerSeedsView", "MANAGERSEEDS"),
];

const ASSET_METHOD: &str = include_str!("../../../../lean/AssetMethodView.lean.in");
const ASSET: &[View] = &[
    ("mint", "MintView", "ASSET", ASSET_METHOD),
    ("clawback", "ClawbackView", "ASSET", ASSET_METHOD),
    ("set_authorized", "SetAuthorizedView", "ASSET", ASSET_METHOD),
    view!("set_admin", "AssetAdminView", "ASSET_ADMIN"),
    view!("__constructor", "AssetInitView", "ASSET_INIT"),
];

enum Family {
    Current,
    Legacy,
    Policy,
    Auditor,
    TransferAllow,
    Country(bool),
    Balance,
    Supply,
    Asset,
}

fn family(ir: &Typed) -> Family {
    let public = ir.contract.functions.iter().filter(|f| f.public);
    if public.clone().any(|f| f.name == "is_country_allowed") {
        Family::Country(false)
    } else if public.clone().any(|f| f.name == "is_country_restricted") {
        Family::Country(true)
    } else if public.clone().any(|f| f.name == "batch_preset_id_balances") {
        Family::Balance
    } else if public.clone().any(|f| f.name == "preset_supply_count") {
        Family::Supply
    } else if public.clone().any(|f| f.name == "set_authorized") {
        Family::Asset
    } else if public.clone().any(|f| f.name == "batch_allow_users") {
        Family::TransferAllow
    } else if public.clone().any(|f| f.name == "register_key") {
        Family::Auditor
    } else if public.clone().any(|f| f.name == "is_authorized") {
        Family::Policy
    } else if public
        .clone()
        .any(|f| f.name == "set_score" && f.params.len() == 2)
    {
        Family::Legacy
    } else {
        Family::Current
    }
}

fn registry(ir: &Typed) -> impl Iterator<Item = &'static View> + Clone + use<> {
    SHARED.iter().chain(match family(ir) {
        Family::Current => CURRENT,
        Family::Legacy => LEGACY,
        Family::Policy => POLICY,
        Family::Auditor => AUDITOR,
        Family::TransferAllow => TRANSFER_ALLOW,
        Family::Country(false) => COUNTRY_ALLOW,
        Family::Country(true) => COUNTRY_RESTRICT,
        Family::Supply => SUPPLY,
        Family::Balance => BALANCE,
        Family::Asset => ASSET,
    })
}

pub(super) fn covers(ir: &Typed) -> bool {
    let public = ir.contract.functions.iter().filter(|f| f.public);
    public.clone().count() == registry(ir).count()
        && registry(ir).all(|(name, ..)| public.clone().any(|f| f.name == *name))
}

fn country_change(body: String, name: &str, restricted: bool) -> String {
    let batch = name.starts_with("batch_");
    let add = name.starts_with("add_")
        || matches!(name, "batch_allow_countries" | "batch_restrict_countries");
    let (op, effect) = match (restricted, add) {
        (true, true) => ("restrict", "block"),
        (true, false) => ("unrestrict", "unblock"),
        (false, true) => ("allow", "add"),
        (false, false) => ("disallow", "drop_allowed"),
    };
    body.replace("@OP@", op)
        .replace("@EFFECT@", effect)
        .replace("@MODE@", &format!("⟨{restricted},{add},{batch}⟩"))
        .replace("@TYPE@", if batch { "List U" } else { "U" })
        .replace("@LIST@", if batch { "ns" } else { "[ns]" })
        .replace("@WORD@", if batch { "v" } else { "pack ns.val" })
        .replace("@V@", if batch { "v" } else { "_v" })
        .replace("@ARG@", if batch { "(values ns)" } else { "ns.val" })
        .replace(
            "@VAL@",
            if batch {
                r#".vector ((values ns).map (.number "u32" ·))"#
            } else {
                r#".number "u32" ns.val"#
            },
        )
        .replace(
            "@CHECK@",
            if batch { "" } else { "  have fit := fits ns\n" },
        )
        .replace("@FIT@", if batch { "" } else { ",fit" })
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
        let mut body = template.replace("@VIEW@", proof).replace("@FN@", name);
        if key == "REGISTRY" || (key == "MARK" && !matches!(family(ir), Family::Balance)) {
            out.push_str(
                &include_str!("../../../../lean/ManagerGateView.lean.in")
                    .replace("@AUTH_FN@", "f_authorize"),
            );
            claims.push("``ManagerGateView.code".to_owned());
        }
        if key == "SUPPLY" {
            let (field, symbol) = if name == "get_supply_count" {
                ("counts", "SupplyCount")
            } else if name == "get_max_balance" {
                ("limits", "MaxBalance")
            } else {
                ("limits", "SupplyLimit")
            };
            body = body.replace("@FIELD@", field).replace("@KEY@", symbol);
        }
        if key == "SUPPLY_WRITE" {
            let balance = name == "set_max_balance";
            body = body
                .replace("@MODE@", if balance { ".balance" } else { ".supply" })
                .replace("@KEY@", if balance { "MaxBalance" } else { "SupplyLimit" })
                .replace(
                    "@TOPIC@",
                    if balance {
                        "max_balance_set"
                    } else {
                        "supply_limit_set"
                    },
                )
                .replace("@FIELD@", if balance { "max" } else { "limit" });
        }
        if matches!(family(ir), Family::Balance) {
            if key == "REGISTRY" {
                body = body.replace("@FIELD@", "registries").replace("@AUX@", "");
            }
            if matches!(
                key,
                "CONTROLLER"
                    | "WRITE_CONTROLLER"
                    | "REGISTRY"
                    | "ID_BALANCE"
                    | "ID_PRESET"
                    | "ID_BATCH"
                    | "BALANCE_HOOK"
                    | "BALANCE_TRANSFER"
            ) {
                claims.push(format!("``{proof}.table"));
            }
            if matches!(
                key,
                "CONTROLLER" | "WRITE_CONTROLLER" | "ID_PRESET" | "ID_BATCH"
            ) {
                claims.push(format!("``{proof}.code"));
            }
            if key == "ID_BATCH" {
                let registry = include_str!("../../../../lean/BalanceRegistryView.lean.in")
                    .replace(
                        "@CREATED@",
                        &checked::export(ir, "on_created").map_err(err)?,
                    )
                    .replace(
                        "@DESTROYED@",
                        &checked::export(ir, "on_destroyed").map_err(err)?,
                    );
                let recovery = include_str!("../../../../lean/RecoveryView.lean.in").replace(
                    "@TRANSFER@",
                    &checked::export(ir, "on_transfer").map_err(err)?,
                );
                for helper in [
                    registry.as_str(),
                    include_str!("../../../../lean/DebitView.lean.in"),
                    include_str!("../../../../lean/CreditView.lean.in"),
                    recovery.as_str(),
                    include_str!("../../../../lean/MoveView.lean.in"),
                ] {
                    writeln!(body, "\n{helper}").unwrap();
                }
                for view in [
                    "BalanceRegistryView",
                    "DebitView",
                    "CreditView",
                    "RecoveryView",
                    "MoveView",
                ] {
                    for theorem in ["finishes", "agrees", "composed"] {
                        claims.push(format!("``{view}.{theorem}"));
                    }
                }
                for claim in [
                    "BalanceRegistryView.table",
                    "BalanceRegistryView.codes",
                    "RecoveryView.table",
                    "IdPresetView.local_eq",
                    "IdBatchView.local_eq",
                    "CreditView.local_eq",
                ] {
                    claims.push(format!("``{claim}"));
                }
            }
            if key == "BALANCE_HOOK" {
                let create = name == "on_created";
                body = body
                    .replace("@ENTRY@", name.trim_start_matches("on_"))
                    .replace("@CREATE@", &create.to_string())
                    .replace("@SIDE@", if create { "1" } else { "2" })
                    .replace("@EFFECT@", if create { "credit" } else { "debit" })
                    .replace("@FLAG@", if create { " false" } else { "" })
                    .replace("@BOUND@", if create { " x false" } else { "" })
                    .replace("@OP@", if create { "Credit" } else { "Debit" })
                    .replace(
                        "@MATCH@",
                        if create {
                            "([],[85],4),[t,y,w,0]"
                        } else {
                            "([],[86],3),[t,y,w]"
                        },
                    );
            }
        }
        if key == "SUPPLY_HOOK" {
            let create = name == "on_created";
            if create {
                out.push_str(include_str!("../../../../lean/SupplyActions.lean.in"));
                out.push_str(include_str!("../../../../lean/SupplyCalls.lean.in"));
                claims.push("``SupplyActions.codes".to_owned());
                claims.push("``SupplyActions.linked".to_owned());
            }
            body = body
                .replace("@CREATE@", &create.to_string())
                .replace("@EXTRA@", if create { ",final,maxValue" } else { "" });
        }
        if key.starts_with("SUPPLY") || matches!(key, "PRESET" | "MARK" | "EMPTY_TRANSFER") {
            claims.push(format!("``{proof}.table"));
            if matches!(key, "SUPPLY_WRITE" | "SUPPLY_PRESET") {
                claims.push(format!("``{proof}.code"));
            }
        }
        if key == "ASSET" {
            if name == "mint" {
                out.push_str(
                    &include_str!("../../../../lean/ManagerGateView.lean.in")
                        .replace("@AUTH_FN@", "f_manager_auth"),
                );
                out.push_str(include_str!("../../../../lean/AssetView.lean.in"));
                claims.push("``AssetView.codes".to_owned());
            }
            let flag = name == "set_authorized";
            body = body
                .replace("@METHOD@", if flag { "authorize" } else { name })
                .replace("@TYPE@", if flag { "Bool" } else { "Int" })
                .replace("@HOOK_NAME@", &name.replace('_', "ₘ"))
                .replace(
                    "@VAL@",
                    if flag {
                        ".boolean b"
                    } else {
                        ".number \"i128\" b"
                    },
                )
                .replace(
                    "@RANGE@",
                    if flag {
                        ""
                    } else {
                        "(fit : inRange 128 true b = true)"
                    },
                )
                .replace("@FIT@", if flag { "" } else { ",fit" })
                .replace("@ARG@", if flag { "" } else { "fit" });
        }
        if key.starts_with("ASSET") {
            claims.push(format!("``{proof}.table"));
            if key != "ASSET" {
                claims.push(format!("``{proof}.code"));
            }
        }
        if matches!(key, "SCOPED_CHANGE" | "BATCH") {
            let adding = matches!(name, "allow_user" | "batch_allow_users");
            body = body
                .replace("@ADD@", &adding.to_string())
                .replace("@STEP@", if adding { "allow" } else { "disallow" })
                .replace(
                    "@SINGLE@",
                    if adding {
                        "AllowUserView"
                    } else {
                        "DisallowUserView"
                    },
                )
                .replace("@EFFECT@", if adding { "add" } else { "delist" });
        }
        if let Family::Country(restricted) = family(ir) {
            if key == "COUNTRY" {
                let relation = include_str!("../../../../lean/RelationView.lean.in")
                    .replace(
                        "@RELATION@",
                        &checked::export(ir, "on_created").map_err(err)?,
                    )
                    .replace("@RESTRICT@", &restricted.to_string());
                writeln!(out, "{relation}").unwrap();
                for helper in [
                    include_str!("../../../../lean/LookupView.lean.in"),
                    include_str!("../../../../lean/RegistryFoldView.lean.in"),
                    include_str!("../../../../lean/ReceiveView.lean.in"),
                ] {
                    body.push('\n');
                    body.push_str(helper);
                }
                for view in [
                    "RelationView",
                    "LookupView",
                    "RegistryFoldView",
                    "ReceiveView",
                ] {
                    for theorem in ["finishes", "agrees", "composed"] {
                        claims.push(format!("``{view}.{theorem}"));
                    }
                }
                for claim in [
                    "RelationView.table",
                    "RelationView.receiveTable",
                    "RelationView.representation",
                    "LookupView.fields",
                    "LookupView.preserves",
                ] {
                    claims.push(format!("``{claim}"));
                }
            }
            if key == "COUNTRY_CHANGE" {
                body = country_change(body, name, restricted);
            }
            if key.starts_with("COUNTRY")
                || matches!(key, "REGISTRY" | "CONTROLLER" | "WRITE_CONTROLLER" | "HOOK")
            {
                claims.push(format!("``{proof}.table"));
            }
            if matches!(key, "CONTROLLER" | "WRITE_CONTROLLER") {
                claims.push(format!("``{proof}.code"));
                body = body
                    .replace("@SLOT@", "$countries_controllers")
                    .replace("@FIELD@", "ₘcountries_controllers")
                    .replace("@AUX@", ",f_ₘcountries_set_controller");
            }
            if key == "REGISTRY" {
                body = body
                    .replace("@FIELD@", "ₘcountries_registries")
                    .replace("@AUX@", ",f_ₘcountries_set_registry");
            }
            body = body
                .replace("@RESTRICT@", &restricted.to_string())
                .replace("@FIELD@", if restricted { "restricted" } else { "allowed" })
                .replace("@COMPANION@", ",f_ₘcountries___constructor");
        } else if matches!(key, "CONTROLLER" | "WRITE_CONTROLLER") {
            body = body
                .replace("@SLOT@", "controllers")
                .replace("@FIELD@", "controllers")
                .replace("@AUX@", "");
        }
        if key == "REGISTER" {
            let point = include_str!("../../../../lean/PointView.lean.in")
                .replace("@REGISTER@", &entry)
                .replace("@ROTATE@", &checked::export(ir, "rotate_key").map_err(err)?);
            writeln!(out, "{point}").unwrap();
            for theorem in ["table", "codes", "finishes", "agrees", "composed"] {
                claims.push(format!("``PointView.{theorem}"));
            }
            claims.push("``PointRuntime.assembled".to_owned());
        }
        if matches!(key, "REGISTER" | "ROTATE") {
            body = body
                .replace("@ROT@", &(key == "ROTATE").to_string())
                .replace("@ENTRY@", name.trim_end_matches("_key"));
            claims.push(format!("``{proof}.codes"));
        }
        if key == "MANAGERSEEDS" {
            body = body.replace("@COMPANION@", "");
        }
        if key == "CHANGE" {
            let adding = name == "allow";
            body = body
                .replace("@ADD@", &adding.to_string())
                .replace("@EFFECT@", if adding { "add" } else { "erase_listing" });
        }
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
