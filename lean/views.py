"""Replay selected exports, or build exhaustive evidence for a registered module."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

if __package__:
    from . import evidence, execution, translation
else:
    import evidence
    import execution
    import translation


def metadata(data):
    """Take the reference tail at a section boundary, never by name search."""
    pos = 8
    for section in (1, 2, 3, 5, 7, 10, 11):
        if data[pos] != section:
            raise ValueError(f"expected WASM section {section}")
        pos += 1
        size = 0
        for shift in range(0, 35, 7):
            byte = data[pos]
            pos += 1
            size |= (byte & 127) << shift
            if byte < 128:
                break
        else:
            raise ValueError("invalid section length")
        pos += size
    if data[pos] != 0:
        raise ValueError("missing custom sections")
    return data[pos:]


EXPORTS = {
    "get_admin": ("AdminView", "@ENTRY@"),
    "get_role_admin": ("RoleView", "@ROLE@"),
    "has_role": ("RankView", "@RANK@"),
    "get_role_member_count": ("CountView", "@COUNT@"),
    "get_existing_roles": ("GroupView", "@GROUP@"),
    "get_role_member": ("MemberView", "@MEMBER@"),
    "set_role_admin": ("SetterView", None),
    "renounce_admin": ("RenounceView", None),
    "transfer_admin_role": ("TransferView", None),
    "accept_admin_transfer": ("AcceptView", "@ACCEPT@"),
    "revoke_role": ("RevokeView", "@REVOKE@"),
    "renounce_role": ("RenounceRoleView", "@SELF@"),
    "grant_role": ("GrantView", "@GRANT@"),
}


ADMIN_CALLERS = {
    "set_role_admin": "SET",
    "transfer_admin_role": "TRANSFER",
    "renounce_admin": "RENOUNCE",
}


def only_admin(model, namespace, entries):
    body = Path("lean/OnlyAdmin.lean.in").read_text().replace("@MODEL@", namespace)
    for name, key in ADMIN_CALLERS.items():
        entry = entries[name]
        # Supply the untouched model suffix as a witness. Lean must prove
        # that reattaching it to the checked prefix yields the original entry.
        fn = model.split(f"\ndef f_{name} ", 1)[1].split("\ndef ", 1)[0]
        rest = fn.splitlines()[3:]
        if not rest:
            raise ValueError(f"missing continuation for {name}")
        body = body.replace(f"@{key}@", entry).replace(f"@{key}_REST@", "\n".join(rest))
    return body


def selected(checked):
    entries = EXPORTS.copy()
    public = {name for name, _, _ in checked["exports"]}
    if {"mint", "clawback", "set_authorized", "set_admin"} <= public:
        entries["mint"] = ("MintView", "@ASSET@")
        entries["clawback"] = ("ClawbackView", "@ASSET@")
        entries["set_authorized"] = ("SetAuthorizedView", "@ASSET@")
        entries["set_admin"] = ("AssetAdminView", "@ASSET_ADMIN@")
        entries["__constructor"] = ("AssetInitView", "@ASSET_INIT@")
    if {"is_user_allowed", "batch_allow_users"} <= public:
        entries["is_user_allowed"] = ("ScopedView", "@SCOPED@")
        entries["allow_user"] = ("AllowUserView", "@SCOPED_CHANGE@")
        entries["disallow_user"] = ("DisallowUserView", "@SCOPED_CHANGE@")
        entries["batch_allow_users"] = ("BatchAllowView", "@BATCH@")
        entries["batch_disallow_users"] = ("BatchDisallowView", "@BATCH@")
        entries["on_transfer"] = ("TransferHookView", "@TRANSFER_HOOK@")
    if {"get_key", "register_key", "rotate_key"} <= public:
        entries["get_key"] = ("FixedView", "@FIXED@")
        entries["register_key"] = ("RegisterView", "@REGISTER@")
        entries["rotate_key"] = ("RotateView", "@ROTATE@")
    if {"allowed", "is_authorized"} <= public:
        entries["allowed"] = ("ListedView", "@LISTED@")
        entries["is_authorized"] = ("PolicyView", "@POLICY@")
        entries["allow"] = ("AllowView", "@CHANGE@")
        entries["disallow"] = ("DisallowView", "@CHANGE@")
    if {"name", "get_compliance_address"} <= public:
        entries["name"] = ("LiteralView", "@LITERAL@")
        entries["get_compliance_address"] = ("ControllerView", "@CONTROLLER@")
        entries["set_compliance_address"] = ("ControllerWriteView", "@WRITE_CONTROLLER@")
        if "set_identity_registry_storage" in public:
            entries["set_identity_registry_storage"] = ("RegistryView", "@REGISTRY@")
        for query in ("is_country_allowed", "is_country_restricted"):
            if query in public:
                entries[query] = ("CountryView", "@COUNTRY@")
                restricted = query == "is_country_restricted"
                changes = (["add_country_restriction", "remove_country_restriction",
                            "batch_restrict_countries", "batch_unrestrict_countries"] if restricted else
                           ["add_allowed_country", "remove_allowed_country",
                            "batch_allow_countries", "batch_disallow_countries"])
                for method in changes:
                    if method in public:
                        entries[method] = (method.title().replace("_", "") + "View", "@COUNTRY_CHANGE@")
        if "is_preset_completed" in public:
            entries["is_preset_completed"] = ("PresetView", "@PRESET@")
            entries["mark_preset_completed"] = ("PresetMarkView", "@MARK@")
        if "get_lockup_period" in public:
            entries["get_lockup_period"] = ("PeriodView", "@PERIOD@")
            entries["set_lockup_period"] = ("PeriodWriteView", "@PERIOD_WRITE@")
            entries["get_locked_details"] = ("LockDetailsView", "@LOCK_DETAILS@")
            entries["preset_locks"] = ("LockPresetView", "@LOCK_PRESET@")
        if "get_max_balance" in public:
            entries["get_max_balance"] = ("MaxBalanceView", "@SUPPLY@")
            entries["set_max_balance"] = ("MaxWriteView", "@SUPPLY_WRITE@")
            entries["get_id_balance"] = ("IdBalanceView", "@ID_BALANCE@")
            entries["preset_id_balance"] = ("IdPresetView", "@ID_PRESET@")
            entries["batch_preset_id_balances"] = ("IdBatchView", "@ID_BATCH@")
            entries["on_destroyed"] = ("DestroyedView", "@BALANCE_HOOK@")
            entries["on_created"] = ("CreatedView", "@BALANCE_HOOK@")
            entries["on_transfer"] = ("BalanceTransferView", "@BALANCE_TRANSFER@")
        if {"get_supply_count", "get_supply_limit"} <= public:
            entries["on_transfer"] = ("EmptyTransferView", "@EMPTY_TRANSFER@")
            entries["get_supply_count"] = ("SupplyCountView", "@SUPPLY@")
            entries["get_supply_limit"] = ("SupplyLimitView", "@SUPPLY@")
            entries["set_supply_limit"] = ("SupplyWriteView", "@SUPPLY_WRITE@")
            entries["preset_supply_count"] = ("SupplyPresetView", "@SUPPLY_PRESET@")
            entries["on_created"] = ("CreatedView", "@SUPPLY_HOOK@")
            entries["on_destroyed"] = ("DestroyedView", "@SUPPLY_HOOK@")
        if public & {"is_user_allowed", "get_time_transfer_limits"}:
            entries["on_created"] = ("CreatedView", "@HOOK@")
        if public & {"is_user_allowed", "get_time_transfer_limits", "is_country_allowed", "is_country_restricted"}:
            entries["on_destroyed"] = ("DestroyedView", "@HOOK@")
        if public & {"is_country_allowed", "is_country_restricted"}:
            entries["on_created"] = ("CreatedView", "@COUNTRY_CREATED@")
            entries["on_transfer"] = ("CountryTransferView", "@COUNTRY_TRANSFER@")
    if ("is_authorized" in entries or "get_compliance_address" in entries or
            public & {"register_key", "get_trusted_issuer_claim_topics", "linked_tokens"}):
        entries["__constructor"] = ("ManagerSeedsView", "@MANAGERSEEDS@")
    if any(name == "upgrade" for name, _, _ in checked["exports"]):
        entries["upgrade"] = ("ManagerView", "@UPGRADE@")
    if any(name == "set_score" and arity == 3 for name, _, arity in checked["exports"]):
        entries["set_score"] = ("ScoreView", "@SCORE@")
        entries["get_score"] = ("MigrationView", "@READ@")
    elif any(name == "set_score" and arity == 2 for name, _, arity in checked["exports"]):
        entries["__constructor"] = ("SeedsView", "@SEEDS@")
        entries["set_score"] = ("LegacyWriteView", "@LEGACYWRITE@")
        entries["get_score"] = ("LegacyReadView", "@LEGACYREAD@")
    return entries


def admin(soro, source, artifact, checked):
    model = execution.shared(soro, source)
    namespace = re.search(r"^namespace (Soro_\w+)$", model, re.MULTILINE)[1]
    bodies = []
    exports = selected(checked)
    entries = {
        name: subprocess.check_output([soro, "emit-lean", source, "--checked-export", name],
                                      text=True)
        for name in exports
    }
    for name, (view, marker) in exports.items():
        if view in ("MintView", "RegistryView") or (
                view == "PresetMarkView" and "set_identity_registry_storage" not in exports):
            bodies.append(Path("lean/ManagerGateView.lean.in").read_text()
                          .replace("@MODEL@", namespace)
                          .replace("@AUTH_FN@", "f_manager_auth" if view == "MintView" else "f_authorize"))
        if marker == "@ASSET@":
            if name == "mint":
                bodies.append(Path("lean/AssetView.lean.in").read_text().replace("@MODEL@", namespace))
            flag = name == "set_authorized"
            template = (Path("lean/AssetMethodView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@METHOD@", "authorize" if flag else name)
                        .replace("@TYPE@", "Bool" if flag else "Int")
                        .replace("@HOOK_NAME@", name.replace("_", "ₘ"))
                        .replace("@VAL@", ".boolean b" if flag else '.number "i128" b')
                        .replace("@RANGE@", "" if flag else "(fit : inRange 128 true b = true)")
                        .replace("@FIT@", "" if flag else ",fit")
                        .replace("@ARG@", "" if flag else "fit"))
        elif marker == "@BATCH@":
            adding = name == "batch_allow_users"
            template = (Path("lean/ScopedBatchView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@SINGLE@", "AllowUserView" if adding else "DisallowUserView")
                        .replace("@ADD@", str(adding).lower()).replace("@STEP@", "allow" if adding else "disallow"))
        elif marker == "@SCOPED_CHANGE@":
            adding = name == "allow_user"
            template = (Path("lean/ScopedChangeView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@ADD@", str(adding).lower()).replace("@STEP@", name.removesuffix("_user"))
                        .replace("@EFFECT@", "add" if adding else "delist"))
        elif marker in ("@REGISTER@", "@ROTATE@"):
            if marker == "@REGISTER@":
                bodies.append(Path("lean/PointView.lean.in").read_text().replace("@MODEL@", namespace)
                              .replace("@REGISTER@", entries["register_key"])
                              .replace("@ROTATE@", entries["rotate_key"]))
            template = (Path("lean/KeyView.lean.in").read_text().replace("@VIEW@", view)
                        .replace("@FN@", name).replace("@ROT@", str(name == "rotate_key").lower())
                        .replace("@ENTRY@", name.removesuffix("_key")))
        elif marker == "@CHANGE@":
            adding = name == "allow"
            template = (Path("lean/ListedWriteView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@ADD@", str(adding).lower())
                        .replace("@EFFECT@", "add" if adding else "erase_listing"))
        elif marker == "@COUNTRY_CHANGE@":
            restricted = "restrict" in name
            batch = name.startswith("batch_")
            add = name.startswith(("add_", "batch_allow_", "batch_restrict_"))
            op = ("restrict" if add else "unrestrict") if restricted else ("allow" if add else "disallow")
            effect = ("block" if add else "unblock") if restricted else ("add" if add else "drop_allowed")
            template = (Path("lean/CountryChangeView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@FIELD@", "restricted" if restricted else "allowed")
                        .replace("@OP@", op).replace("@EFFECT@", effect)
                        .replace("@MODE@", f"⟨{restricted},{add},{batch}⟩".lower())
                        .replace("@TYPE@", "List U" if batch else "U")
                        .replace("@LIST@", "ns" if batch else "[ns]")
                        .replace("@WORD@", "v" if batch else "pack ns.val")
                        .replace("@V@", "v" if batch else "_v")
                        .replace("@ARG@", "(values ns)" if batch else "ns.val")
                        .replace("@VAL@", '.vector ((values ns).map (.number "u32" ·))'
                                 if batch else '.number "u32" ns.val')
                        .replace("@CHECK@", "" if batch else "  have fit := fits ns\n")
                        .replace("@FIT@", "" if batch else ",fit"))
        elif marker == "@COUNTRY@":
            bodies.append(Path("lean/RelationView.lean.in").read_text()
                          .replace("@RELATION@", entries["on_created"]).replace("@MODEL@", namespace)
                          .replace("@RESTRICT@", str(name == "is_country_restricted").lower()))
            template = (Path("lean/CountryView.lean.in").read_text()
                        .replace("@FN@", name).replace("@FIELD@", name.removeprefix("is_country_"))
                        .replace("@RESTRICT@", str(name == "is_country_restricted").lower()))
        elif marker in ("@COUNTRY_CREATED@", "@COUNTRY_TRANSFER@"):
            hook = "CountryCreated" if name == "on_created" else "CountryTransferView"
            template = (Path(f"lean/{hook}.lean.in").read_text()
                        .replace("@RESTRICT@", str("is_country_restricted" in exports).lower()))
        elif marker == "@SUPPLY@":
            field, key = {"get_supply_count": ("counts", "SupplyCount"),
                          "get_supply_limit": ("limits", "SupplyLimit"),
                          "get_max_balance": ("limits", "MaxBalance")}[name]
            template = (Path("lean/SupplyView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@FIELD@", field).replace("@KEY@", key))
        elif marker == "@SUPPLY_WRITE@":
            maximum = name == "set_max_balance"
            template = (Path("lean/SupplyWriteView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@MODE@", ".balance" if maximum else ".supply")
                        .replace("@KEY@", "MaxBalance" if maximum else "SupplyLimit")
                        .replace("@TOPIC@", "max_balance_set" if maximum else "supply_limit_set")
                        .replace("@FIELD@", "max" if maximum else "limit"))
        elif marker == "@BALANCE_HOOK@":
            create = name == "on_created"
            template = (Path("lean/BalanceEntryView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@ENTRY@", name.removeprefix("on_"))
                        .replace("@CREATE@", str(create).lower()).replace("@SIDE@", "1" if create else "2")
                        .replace("@EFFECT@", "credit" if create else "debit")
                        .replace("@FLAG@", " false" if create else "")
                        .replace("@BOUND@", " x false" if create else "")
                        .replace("@OP@", "Credit" if create else "Debit")
                        .replace("@MATCH@", "([],[85],4),[t,y,w,0]" if create else "([],[86],3),[t,y,w]"))
        elif marker == "@SUPPLY_HOOK@":
            if name == "on_created":
                for lib in ("SupplyActions", "SupplyCalls"):
                    bodies.append(Path(f"lean/{lib}.lean.in").read_text().replace("@MODEL@", namespace))
            template = (Path("lean/SupplyHookView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name)
                        .replace("@EXTRA@", ",final,maxValue" if name == "on_created" else "")
                        .replace("@CREATE@", str(name == "on_created").lower()))
        elif marker == "@HOOK@":
            template = (Path("lean/EmptyHookView.lean.in").read_text()
                        .replace("@VIEW@", view).replace("@FN@", name))
        else:
            template = Path(f"lean/{view}.lean.in").read_text()
        template = template.replace("@MODEL@", namespace)
        if view == "ManagerSeedsView":
            companion = next((f",f_ₘ{module}___constructor" for module in ("binder", "countries")
                              if f'"${module}___constructor"' in entries[name]), "")
            template = template.replace("@COMPANION@", companion)
        if name == "set_role_admin":
            bodies.append(only_admin(model, namespace, entries))
        if marker:
            template = template.replace(marker, entries[name])
        if view == "RegistryView":
            imported = '"$countries_registries"' in entries[name]
            template = (template.replace("@FIELD@", "ₘcountries_registries" if imported else "registries")
                        .replace("@AUX@", ",f_ₘcountries_set_registry" if imported else ""))
        if view in ("ControllerView", "ControllerWriteView"):
            imported = '"$countries_controllers"' in entries["get_compliance_address"]
            template = (template.replace("@SLOT@", "$countries_controllers" if imported else "controllers")
                        .replace("@AUX@", ",f_ₘcountries_set_controller" if imported else "")
                        .replace("@FIELD@", "ₘcountries_controllers" if imported else "controllers"))
        bodies.append(template)
        if marker == "@LOCK_DETAILS@":
            bodies.append(Path("lean/LockSumView.lean.in").read_text()
                          .replace("@MODEL@", namespace).replace("@LOCK_SUM@", entries["preset_locks"]))
            bodies.append(Path("lean/LockFoldView.lean.in").read_text().replace("@MODEL@", namespace))
            amount = subprocess.check_output(
                [soro, "emit-lean", source, "--checked-export", "get_locked_amount"], text=True)
            bodies.append(Path("lean/LockExpiryView.lean.in").read_text()
                          .replace("@MODEL@", namespace).replace("@EXPIRY@", amount))
        if marker == "@ID_BATCH@":
            registry = Path("lean/BalanceRegistryView.lean.in").read_text()
            for hook in ("created", "destroyed"):
                projection = entries["on_" + hook]
                registry = registry.replace(f"@{hook.upper()}@", projection)
            bodies.append(registry.replace("@MODEL@", namespace))
            bodies.append(Path("lean/DebitView.lean.in").read_text().replace("@MODEL@", namespace))
            bodies.append(Path("lean/CreditView.lean.in").read_text().replace("@MODEL@", namespace))
            bodies.append(Path("lean/RecoveryView.lean.in").read_text()
                          .replace("@MODEL@", namespace).replace("@TRANSFER@", entries["on_transfer"]))
            bodies.append(Path("lean/MoveView.lean.in").read_text().replace("@MODEL@", namespace))
        if marker == "@COUNTRY@":
            for helper in ("LookupView", "RegistryFoldView", "ReceiveView"):
                bodies.append(Path(f"lean/{helper}.lean.in").read_text()
                              .replace("@MODEL@", namespace)
                              .replace("@RESTRICT@", str(name == "is_country_restricted").lower()))
    public = [f"({list(name.encode())},{index},{arity})"
              for name, index, arity in checked["exports"]]
    bodies[0] = (bodies[0].replace("@WASM@", str(list(artifact)))
                 .replace("@METADATA@", str(checked["metadata"]))
                 .replace("@ARITIES@", str(checked["arities"]))
                 .replace("@PUBLIC@", "[" + ",".join(public) + "]"))

    def claims(theorem):
        return " ".join(f"{view}.{theorem}" for view, _ in exports.values())

    country = bool({"is_country_allowed", "is_country_restricted"} & exports.keys())
    audit = evidence.Evidence(
        admin, claims("finishes") + " AdminView.interfaceBound WasmKeyMemory.checked OnlyAdmin.finishes OnlyAdmin.sameHelper"
        " OnlyAdmin.transferCaller OnlyAdmin.transferTTL"
        + (" RelationView.finishes LookupView.finishes RegistryFoldView.finishes ReceiveView.finishes" if country else "")
        + (" BalanceRegistryView.finishes DebitView.finishes CreditView.finishes RecoveryView.finishes MoveView.finishes"
           if "get_max_balance" in exports else "")
        + (" LockSumView.finishes LockFoldView.finishes LockMath.subtract_ends LockExpiryView.finishes"
           if "get_locked_details" in exports else "")
        + (" PointView.finishes" if "get_key" in exports else ""),
        claims("agrees") + " MemberView.fields SetterView.fields TransferView.fields AcceptView.fields"
        " OnlyAdmin.agrees OnlyAdmin.sourceCall RevokeView.fields RevokeView.siblings GrantView.code"
        + (" ManagerView.error ManagerView.table" if "upgrade" in exports else "")
        + (" ManagerGateView.code" if {"set_identity_registry_storage", "mark_preset_completed"} & exports.keys() else "")
        + (" RegistryView.table" if "set_identity_registry_storage" in exports else "")
        + (" CountryView.table RelationView.table RelationView.receiveTable RelationView.representation RelationView.agrees"
           " LookupView.fields LookupView.agrees LookupView.preserves RegistryFoldView.agrees ReceiveView.agrees"
           " CountryTransferView.table" if country else "")
        + "".join(f" {view}.table" for view, marker in exports.values() if marker == "@COUNTRY_CHANGE@")
        + (" PresetView.table PresetMarkView.table" if "is_preset_completed" in exports else "")
        + (" PeriodView.table PeriodView.local_eq PeriodWriteView.table LockDetailsView.table LockDetailsView.local_eq"
           " LockSumView.table LockSumView.codes LockSumView.agrees LockFoldView.agrees LockPresetView.table"
           " LockExpiryView.table LockExpiryView.agrees"
           if "get_lockup_period" in exports else "")
        + (" MaxBalanceView.table MaxWriteView.table MaxWriteView.code IdBalanceView.table"
           " IdPresetView.table IdPresetView.code IdPresetView.local_eq"
           " IdBatchView.table IdBatchView.code IdBatchView.local_eq"
           " BalanceRegistryView.table BalanceRegistryView.codes BalanceRegistryView.agrees DebitView.agrees"
           " CreditView.agrees RecoveryView.table RecoveryView.agrees MoveView.agrees"
           if "get_max_balance" in exports else "")
        + (" EmptyTransferView.table SupplyCountView.table SupplyLimitView.table"
           " SupplyWriteView.table SupplyWriteView.code SupplyPresetView.table SupplyPresetView.code"
           " SupplyActions.codes SupplyActions.linked"
           if "get_supply_count" in exports else "")
        + (" AssetView.codes MintView.table ClawbackView.table SetAuthorizedView.table"
           " AssetAdminView.table AssetAdminView.code AssetInitView.table AssetInitView.code"
           if "set_authorized" in exports else "")
        + (" ScopedView.table AllowUserView.table DisallowUserView.table AllowUserView.code"
           " BatchAllowView.table BatchDisallowView.table TransferHookView.table TransferHookView.code"
           if "is_user_allowed" in exports else "")
        + (" FixedView.table FixedView.code PointView.table PointView.codes PointView.agrees"
           " PointRuntime.assembled RegisterView.codes RotateView.codes" if "get_key" in exports else "")
        + (" ControllerView.table ControllerView.code ControllerWriteView.table ControllerWriteView.code"
           if "get_compliance_address" in exports else "")
        + (" CreatedView.table" if "on_created" in exports else "")
        + (" ListedView.table PolicyView.table AllowView.table DisallowView.table AllowView.error"
           if "allowed" in exports else "")
        + (" DestroyedView.table" if "on_destroyed" in exports else "")
        + (" ScoreView.table ScoreView.fields ScoreView.nested MigrationView.table"
           if "get_score" in exports and "__constructor" not in exports else "")
        + (" ManagerSeedsView.table ManagerSeedsView.code"
           if "ManagerSeedsView" in (v for v, _ in exports.values()) else "")
        + (" SeedsView.table SeedsView.code LegacyWriteView.table LegacyWriteView.fields"
           " LegacyReadView.table" if "get_score" in exports and "__constructor" in exports else ""),
        claims("composed") + " OnlyAdmin.through OnlyAdmin.rejected OnlyAdmin.composeSuffix"
        + (" RelationView.composed LookupView.composed RegistryFoldView.composed ReceiveView.composed" if country else "")
        + (" BalanceRegistryView.composed DebitView.composed CreditView.composed CreditView.local_eq"
           " RecoveryView.composed MoveView.composed"
           if "get_max_balance" in exports else "")
        + (" LockSumView.composed LockFoldView.composed LockMath.subtract_eq LockExpiryView.composed"
           if "get_locked_details" in exports else "")
        + (" PointView.composed" if "get_key" in exports else ""),
        True).audit()
    return "\n".join(["import Lean", "import IndexedImage", "import RankImage", "import CountImage",
                      "import GroupImage", "import MemberImage", "import AdminImage",
                      "import SetterImage", "import RenounceImage", "import CheckedTransfer",
                      "import CheckedAccept", "import GrantAgreement", "import ManagerUpgrade",
                      "import ScoreSource", "import ScoreRuntime", "import RoleSeeds", "import LegacyScore",
                      "import LiteralExport", "import RenewRequired", "import EmptyHook", "import ControllerWrite",
                      "import ListedRuntime", "import SeedRuntime", "import FixedRuntime",
                      "import KeyRuntime", "import ScopedBatch", "import TransferHook", "import AssetAdmin",
                      "import AssetInit", "import PresetMark", "import EmptyTransfer", "import SupplyRead",
                      "import SupplyHookRuntime", "import SupplyHookFrames", "import CountryRuntime",
                      "import CountryTransfer", "import IdBatchRuntime", "import BalanceEntry", "import CreditRuntime",
                      "import BalanceCaller", "import PeriodRead", "import PeriodWrite", "import LockRuntime",
                      "import LockEffects", "import LockSubtract", "import LockExpiry", "import SoroHost",
                      model, *bodies, audit])


LIBRARIES = ("WasmTarget", "WasmDecode", "WasmExpr", "WasmExecution",
                 "WasmIncrement", "ExportSlice", "CheckedView", "WasmKeyMemory",
                 "IndexedFrames", "CheckedRole", "IndexedImage", "RankFrames", "CheckedRank",
                 "RankImage", "CountFrames", "CheckedCount", "CountImage", "GroupFrames",
                 "CheckedGroups", "GroupImage", "MemberFrames", "CheckedMember", "MemberImage",
                 "CheckedAdmin", "AdminFrames", "AdminImage", "SetterFrames", "CheckedSetter",
                 "SetterImage", "RenounceFrames", "CheckedRenounce", "RenounceImage",
                 "TransferFrames", "TransferImage", "TransferBranches", "TransferLocals",
                 "CheckedTransfer", "RequiredRead", "AcceptFrames", "AcceptImage", "CheckedAccept",
                 "RemovalEffects", "RemovalMove", "RemovalErase", "RemovalFrames", "RemovalCallers",
                 "RemovalImage", "CheckedRemoval", "RemovalRuntime", "RemovalAgreement", "RemovalGate",
                 "GrantFrames", "GrantAppend", "GrantImage", "CheckedGrant", "GrantRuntime", "GrantAgreement",
                 "ManagerUpgrade", "ScoreWrite", "ScoreSource", "ScoreRead", "ScoreRuntime",
                 "WasmFrames", "EmptySeeds", "RoleSeeds", "LegacyScore", "LiteralExport", "RenewRequired",
                 "EmptyHook", "ControllerWrite", "ListedRead", "ListedWrite", "ListedRuntime",
                 "SingletonSeeds", "ManagerSeeds", "SeedRuntime", "FixedRead", "FixedRuntime",
                 "WideCompare", "PointGuards", "PointBody", "PointRuntime", "PointSource",
                 "KeyUpdate", "KeyRuntime", "ScopedRead", "ScopedChange", "ScopedRuntime",
                 "AddressFold", "ScopedBatch", "UnionTag", "TransferKind", "TransferMatch",
                 "TransferFields", "TransferCases", "TransferDispatch", "TransferHook",
                 "AssetCall", "AssetRuntime", "AssetAdmin", "AssetInit", "RegistryWrite", "RegistryRuntime",
                 "PresetRead", "PresetMark", "EmptyTransfer", "SignedLimbs", "SupplyRead",
                 "Nonnegative", "SupplyEffect", "SupplyWrite", "SupplyRuntime",
                 "SupplyPreset", "SupplyPresetRuntime", "SupplyLimbs", "SupplyHook",
                  "SupplyHookFrames", "SupplyNumbers", "SupplyHookRuntime", "CountryRead",
                  "CountryFold", "CountryChange", "CountryFrames", "CountryRuntime",
                  "LongUnionTag", "RelationPayload", "RelationCases", "RelationCode", "RelationImage",
                  "RelationValues", "RelationSource", "LookupFrames", "LookupImage", "LookupRuntime",
                  "RegistrySource", "RegistryFold", "RegistryLoop", "RegistryImage", "RegistryReceive", "ReceiveRuntime",
                  "CountryHook", "CountryTransfer", "IdBalance", "IdPreset", "IdPresetRuntime",
                  "IdBatch", "IdBatchRuntime", "BalanceRegistry", "BalanceHook", "BalanceMath", "BalanceRuntime",
                  "BalanceEntry", "BalanceCredit", "CreditRuntime", "BalanceTransfer", "BalanceRecovery",
                  "BalanceMove", "BalanceCaller", "PeriodRead", "PeriodWrite", "LockDetails", "LockRuntime",
                  "LockMath", "LockSum", "LockFold", "LockSave", "LockPreset", "LockEffects", "LockSubtract",
                  "LockExpiry")


def whole(soro, source, artifact):
    data = artifact.read_bytes()
    checked = translation.interface(soro, source, artifact, data)
    exports = selected(checked)
    public = [name for name, _, _ in checked["exports"]]
    if len(public) != len(exports) or set(public) != set(exports):
        raise ValueError("proofs do not cover the complete public directory")
    # Construct from source and bytes independently, never execute a supplied
    # Lean file. Only the reviewed libraries are inlined in place of imports.
    proof = admin(soro, source, data, checked).split("import SoroHost\n", 1)[1]
    complete = Path("lean/CompleteViews.lean.in").read_text()
    names = ",".join(str(list(name.encode())) for name in exports)
    claims = ",".join("``" + view + ".composed" for view, _ in exports.values())
    return "\n".join(["import Lean", subprocess.check_output([soro, "lean-host"], text=True),
                      *(execution.library(name) for name in LIBRARIES), proof,
                      complete.replace("@NAMES@", names).replace("@CLAIMS@", claims)])


def prepare(soro, root):
    env = dict(os.environ, LEAN_PATH=str(root))
    (root / "SoroHost.lean").write_bytes(subprocess.check_output([soro, "lean-host"]))
    for name in ("SoroHost", *LIBRARIES):
        path = name + ".lean"
        if name != "SoroHost":
            (root / path).write_bytes((Path("lean") / path).read_bytes())
        subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", path],
                       cwd=root, env=env, check=True)
    return env


def replay(soro, source, env, supplied=None):
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "plain.wasm"
        subprocess.run([soro, "build", source, "--protocol", "30", "--out", plain],
                       check=True, stdout=subprocess.DEVNULL)
        data = plain.read_bytes()
        artifact = supplied.read_bytes() if supplied else data
        checked = translation.interface(soro, source, supplied or plain, artifact)
        proof = admin(soro, source, artifact, checked)
        subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=proof,
                       text=True, env=env, check=True)
        if data != artifact:
            raise ValueError("supplied bytes differ from the original build")
        exports = selected(checked)
        print(f"{source}: {' '.join(exports)}; "
              f"{len(data)} bytes {sha256(data).hexdigest()}", flush=True)
        return len(exports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--soro", default=translation.SORO)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--artifact", type=Path)
    args = parser.parse_args()
    if args.artifact and not args.source:
        parser.error("--artifact requires --source")
    original = translation.original_sources(Path("examples").rglob("*.soro"))
    paths = Path("lean/admin-views.txt").read_text().splitlines()
    if not paths or len(set(paths)) != len(paths) or not set(paths) <= original:
        raise ValueError("expected distinct original paths")
    with tempfile.TemporaryDirectory() as tmp:
        env = prepare(args.soro, Path(tmp))
        if args.source:
            replay(args.soro, args.source, env, args.artifact)
            return
        count = sum(replay(args.soro, Path(source), env) for source in paths)
    print(f"{count} individual exports in {len(paths)} modules; "
          "no whole-contract credit")


if __name__ == "__main__":
    main()
