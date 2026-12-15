use super::{Expr, Kind, Stmt, Typed, quoted};

// Preorder with explicit arities preserves tree boundaries, including
// evaluation order within the short-circuit check and the event.
fn expression(e: &Expr, out: &mut Vec<String>) -> Option<()> {
    let kind = match e.kind() {
        Kind::Value => "value",
        Kind::Read => "read",
        Kind::Default => "default",
        Kind::Require => "require",
        Kind::Builtin(_) => "builtin",
        Kind::Logic => "logic",
        Kind::Compare => "compare",
        Kind::Checked => "checked",
        Kind::Field => "field",
        Kind::Construct => "construct",
        Kind::LocalCall => "call",
        Kind::Call => "external",
        Kind::TryCall => "attempt",
        Kind::Branch => "branch",
        Kind::Match => "match",
        _ => return None,
    };
    out.push(format!(
        "({},{},{},{})",
        quoted(kind),
        quoted(&e.op),
        quoted(e.ty().as_str()),
        e.args.len()
    ));
    for arg in &e.args {
        expression(arg, out)?;
    }
    Some(())
}

fn body(stmts: &[Stmt]) -> Option<String> {
    let mut out = Vec::new();
    for s in stmts {
        out.push(format!(
            "(\"stmt\",{},{},{})",
            quoted(&s.op),
            quoted(&s.name),
            s.args.len()
        ));
        for arg in &s.args {
            expression(arg, &mut out)?;
        }
    }
    Some(format!("[{}]", out.join(",")))
}

fn private_call(ir: &Typed, name: &str, output: &str) -> Option<String> {
    let (j, g) = ir
        .contract
        .functions
        .iter()
        .enumerate()
        .find(|(_, g)| g.name == name)?;
    if g.public || g.view || g.output != output {
        return None;
    }
    Some(format!(
        "({j},{},{},{})",
        quoted(&g.name),
        pairs(&g.params),
        body(&g.body)?
    ))
}

fn pairs(xs: &[(String, String)]) -> String {
    let rows = xs
        .iter()
        .map(|(k, v)| format!("({},{})", quoted(k), quoted(v)))
        .collect::<Vec<_>>();
    format!("[{}]", rows.join(","))
}

pub(super) fn asset_call(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if f.view
        || f.output != "void"
        || !matches!(
            f.name.as_str(),
            "mint" | "clawback" | "set_authorized" | "set_admin"
        )
    {
        return None;
    }
    let c = &ir.contract;
    let asset = c.storage.get("asset")?;
    if asset.ty != "Address" || !asset.indices.is_empty() {
        return None;
    }
    let [call] = f.body.last()?.args.as_slice() else {
        return None;
    };
    let interface = c.interfaces.get(&call.op)?;
    if call.kind() != Kind::Call || interface.output != "void" {
        return None;
    }
    let (index, helper) = c
        .functions
        .iter()
        .enumerate()
        .find(|(_, g)| g.name == "manager_auth")?;
    if helper.public || helper.view || helper.output != "void" {
        return None;
    }
    Some(format!(
        "(⟨({},{},{}),{index},({},{},{}),{},{},{},{},{},{}⟩ : AssetCall.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        quoted(&helper.name),
        pairs(&helper.params),
        body(&helper.body)?,
        pairs(&interface.params),
        asset.class,
        quoted(&asset.key),
        c.errors.get("SACNotSet")?,
        c.errors.get("UnauthorizedRole")?,
        c.errors.get("AdminNotSet")?
    ))
}

fn variants(ir: &Typed, name: &str) -> Option<String> {
    let crate::syntax::Schema::Union(cases) = ir.contract.schemas.get(name)? else {
        return None;
    };
    Some(
        cases
            .iter()
            .map(|(name, payload)| {
                let fields = payload
                    .iter()
                    .map(|ty| quoted(ty))
                    .collect::<Vec<_>>()
                    .join(",");
                format!("({},[{fields}])", quoted(name))
            })
            .collect::<Vec<_>>()
            .join(","),
    )
}

pub(super) fn listing(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if f.name == "on_transfer" && !f.view && f.output == "void" {
        let c = &ir.contract;
        let variants = variants(ir, "TransferKind")?;
        let fields = pairs(c.records.get("AccountSnapshot")?);
        if c.functions.iter().any(|g| g.name == "move_balance") {
            return Some(format!(
                "(⟨({},{},{}),{},{},{},{fields},[{variants}]⟩ : BalanceTransfer.Entry)",
                quoted(&f.name),
                pairs(&f.params),
                body(&f.body)?,
                private_call(ir, "registry", "Address")?,
                private_call(ir, "recovered", "Address")?,
                private_call(ir, "move_balance", "void")?
            ));
        }
        if let Some((index, helper)) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "$countries_transfer")
        {
            if helper.public || helper.view || helper.output != "void" {
                return None;
            }
            return Some(format!(
                "(⟨({},{},{}),{index},({},{},{}),{fields},[{variants}]⟩ : CountryTransfer.Entry)",
                quoted(&f.name),
                pairs(&f.params),
                body(&f.body)?,
                quoted(&helper.name),
                pairs(&helper.params),
                body(&helper.body)?
            ));
        }
        if f.body.is_empty() {
            return Some(format!(
                "(⟨({},{},[]),{fields},[{variants}]⟩ : EmptyTransfer.Entry)",
                quoted(&f.name),
                pairs(&f.params)
            ));
        }
        let (index, helper) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "permitted")?;
        if helper.public || helper.view || helper.output != "bool" {
            return None;
        }
        return Some(format!(
            "(⟨({},{},{}),{index},({},{},{}),{},[{variants}],{}⟩ : TransferKind.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            quoted(&helper.name),
            pairs(&helper.params),
            body(&helper.body)?,
            fields,
            c.errors.get("UserNotAllowed")?
        ));
    }
    if matches!(
        f.name.as_str(),
        "batch_allow_users" | "batch_disallow_users"
    ) && !f.view
        && f.output == "void"
    {
        return Some(format!(
            "(({},{},{}) : CheckedRemoval.Function)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?
        ));
    }
    let country = match f.name.as_str() {
        "add_allowed_country" | "batch_allow_countries" => Some(("allow", "add")),
        "remove_allowed_country" | "batch_disallow_countries" => Some(("disallow", "drop_allowed")),
        "add_country_restriction" | "batch_restrict_countries" => Some(("restrict", "block")),
        "remove_country_restriction" | "batch_unrestrict_countries" => {
            Some(("unrestrict", "unblock"))
        }
        _ => None,
    };
    if (country.is_some()
        || matches!(
            f.name.as_str(),
            "allow" | "disallow" | "allow_user" | "disallow_user" | "batch_preset_id_balances"
        ))
        && !f.view
        && f.output == "void"
    {
        let c = &ir.contract;
        let local = |name: &str, output: &str| private_call(ir, name, output);
        if f.name == "batch_preset_id_balances" {
            return Some(format!(
                "(⟨({},{},{}),{},{},{}⟩ : IdBatch.Entry)",
                quoted(&f.name),
                pairs(&f.params),
                body(&f.body)?,
                local("apply_one", "Batch")?,
                pairs(c.records.get("Batch")?),
                c.errors.get("BatchSizeMismatch")?
            ));
        }
        if let Some((operation, effect)) = country {
            return Some(format!(
                "(⟨({},{},{}),{},{},{},{},{},{}⟩ : CountryChange.Entry)",
                quoted(&f.name),
                pairs(&f.params),
                body(&f.body)?,
                local("authorize", "void")?,
                local(&format!("$countries_{operation}"), "void")?,
                local(&format!("$countries_{operation}_one"), "Address")?,
                local(&format!("$countries_{effect}"), "void")?,
                pairs(c.records.get("CountryChange")?),
                c.errors.get("UnauthorizedRole")?
            ));
        }
        if f.name.ends_with("_user") {
            let cell = c.storage.get("allowed")?;
            if cell.ty != "Unit" || cell.indices != ["Address", "Address"] {
                return None;
            }
            let add = f.name == "allow_user";
            return Some(format!(
                "(⟨({},{},{}),{},{},{},{},{},{},{}⟩ : ScopedChange.Entry)",
                quoted(&f.name),
                pairs(&f.params),
                body(&f.body)?,
                local("authorize", "void")?,
                local(if add { "allow" } else { "disallow" }, "Address")?,
                local(if add { "add" } else { "delist" }, "void")?,
                cell.class,
                quoted(&cell.key),
                pairs(c.records.get("Membership")?),
                c.errors.get("UnauthorizedRole")?
            ));
        }
        let cell = c.storage.get("listed")?;
        if cell.ty != "Unit" || cell.indices != ["Address"] {
            return None;
        }
        return Some(format!(
            "(⟨({},{},{}),{},{},{},{},{}⟩ : ListedWrite.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            local("authorize", "void")?,
            local(
                if f.name == "allow" {
                    "add"
                } else {
                    "erase_listing"
                },
                "void"
            )?,
            cell.class,
            quoted(&cell.key),
            c.errors.get("UnauthorizedRole")?
        ));
    }
    if !matches!(
        f.name.as_str(),
        "allowed" | "is_authorized" | "is_user_allowed"
    ) || f.view
        || f.output != "bool"
    {
        return None;
    }
    let entry = format!(
        "({},{},{})",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?
    );
    if f.name == "is_authorized" {
        return Some(format!("({entry} : CheckedRemoval.Function)"));
    }
    let (index, helper) = ir
        .contract
        .functions
        .iter()
        .enumerate()
        .find(|(_, g)| g.name == "renew")?;
    let [extend, _] = helper.body.as_slice() else {
        return None;
    };
    let cell = ir.contract.storage.get(&extend.name)?;
    let indices: &[&str] = if f.name == "is_user_allowed" {
        &["Address", "Address"]
    } else {
        &["Address"]
    };
    if helper.public
        || helper.view
        || helper.output != "bool"
        || cell.ty != "Unit"
        || cell.indices != indices
    {
        return None;
    }
    Some(format!(
        "(⟨{entry},{index},({},{},{}),{},{}⟩ : ListedRead.Entry)",
        quoted(&helper.name),
        pairs(&helper.params),
        body(&helper.body)?,
        cell.class,
        quoted(&cell.key)
    ))
}

pub(super) fn empty_hook(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if matches!(f.name.as_str(), "on_created" | "on_destroyed")
        && !f.view
        && f.output == "void"
        && ir.contract.storage.contains_key("holdings")
    {
        let c = &ir.contract;
        let slot = c.storage.get("registries")?;
        if slot.indices != ["Address"] || slot.ty != "Address" {
            return None;
        }
        let effect = if f.name == "on_created" {
            "credit"
        } else {
            "debit"
        };
        return Some(format!(
            "(⟨({},{},{}),{},{},{},{},{},{},{},{},{},{}⟩ : BalanceHook.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            private_call(ir, "registry", "Address")?,
            private_call(ir, effect, "void")?,
            pairs(c.records.get("AccountSnapshot")?),
            slot.class,
            quoted(&slot.key),
            c.errors.get("InvalidAmount")?,
            c.errors.get("IdentityRegistryNotSet")?,
            c.errors.get("MathOverflow")?,
            c.errors.get("MathUnderflow")?,
            c.errors.get("MaxBalanceExceeded")?
        ));
    }
    if f.name == "on_created"
        && !f.view
        && f.output == "void"
        && !f.body.is_empty()
        && ir.contract.schemas.contains_key("CountryRelation")
    {
        let (index, helper) = ir
            .contract
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "$countries_code")?;
        let (step_index, step) = ir
            .contract
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "$countries_lookup")?;
        if helper.public
            || !helper.view
            || helper.output != "u32"
            || step.public
            || step.view
            || step.output != "Lookup"
        {
            return None;
        }
        let query = |name: &str| {
            ir.contract.functions.iter().position(|g| {
                !g.view
                    && g.output == "bool"
                    && if g.public {
                        g.name == name
                    } else {
                        g.name == format!("$countries_{name}")
                    }
            })
        };
        let nested = format!(
            "(⟨({},{},{}),{index},({},{},{}),[{}],[{}],[{}],{step_index},({},{},{}),{},{},({}, {})⟩ : RelationSource.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            quoted(&helper.name),
            pairs(&helper.params),
            body(&helper.body)?,
            variants(ir, "CountryRelation")?,
            variants(ir, "IndividualCountryRelation")?,
            variants(ir, "OrganizationCountryRelation")?,
            quoted(&step.name),
            pairs(&step.params),
            body(&step.body)?,
            pairs(ir.contract.records.get("Lookup")?),
            pairs(ir.contract.records.get("CountryData")?),
            query("is_country_allowed")?,
            query("is_country_restricted")?
        );
        let c = &ir.contract;
        let (receive_index, receive) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "$countries_receive")?;
        let storage = c.storage.get("$countries_registries")?;
        if receive.public
            || receive.view
            || receive.output != "void"
            || storage.indices != ["Address"]
            || storage.ty != "Address"
        {
            return None;
        }
        return Some(format!(
            "(⟨{nested},{receive_index},({},{},{}),{},{},{},{},{}⟩ : RegistrySource.Entry)",
            quoted(&receive.name),
            pairs(&receive.params),
            body(&receive.body)?,
            storage.class,
            quoted(&storage.key),
            c.errors.get("IdentityRegistryNotSet")?,
            c.errors.get("CountryNotAllowed")?,
            c.errors.get("CountryRestricted")?
        ));
    }
    if matches!(f.name.as_str(), "on_created" | "on_destroyed")
        && !f.body.is_empty()
        && !f.view
        && f.output == "void"
        && ir.contract.storage.contains_key("counts")
    {
        let c = &ir.contract;
        return Some(format!(
            "(⟨({},{},{}),{},{},{},{},{}⟩ : SupplyHook.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            pairs(c.records.get("AccountSnapshot")?),
            c.errors.get("InvalidAmount")?,
            c.errors.get("MathOverflow")?,
            c.errors.get("MathUnderflow")?,
            c.errors.get("SupplyLimitExceeded")?
        ));
    }
    if !f.body.is_empty() || f.view || f.output != "void" {
        return None;
    }
    let [(.., record), (_, amount), (_, token)] = f.params.as_slice() else {
        return None;
    };
    Some(format!(
        "(⟨{},[{},{},{}],{}⟩ : EmptyHook.Entry)",
        quoted(&f.name),
        quoted(record),
        quoted(amount),
        quoted(token),
        pairs(ir.contract.records.get(record)?)
    ))
}

pub(super) fn controller(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if !f.view && f.name == "get_locked_amount" && f.output == "i128" {
        let c = &ir.contract;
        let (j, expired) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "expired")?;
        if expired.public || !expired.view || expired.output != "i128" {
            return None;
        }
        return Some(format!(
            "(⟨({},{},{}),({j},{},{},{})⟩ : LockExpiry.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            quoted(&expired.name),
            pairs(&expired.params),
            body(&expired.body)?
        ));
    }
    if !f.view && f.name == "get_locked_details" && f.output == "LockedDetails" {
        let c = &ir.contract;
        let cell = c.storage.get("schedules")?;
        let (index, empty) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "empty_details")?;
        if cell.indices != ["Address", "Address"]
            || cell.ty != f.output
            || empty.public
            || !empty.view
            || empty.output != f.output
        {
            return None;
        }
        return Some(format!(
            "(⟨⟨({},{},{}),{},{}⟩,({index},{},{},{}),{},{}⟩ : LockDetails.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            cell.class,
            quoted(&cell.key),
            quoted(&empty.name),
            pairs(&empty.params),
            body(&empty.body)?,
            pairs(c.records.get("LockedDetails")?),
            pairs(c.records.get("LockedTokens")?)
        ));
    }
    if !f.view && (f.output == "i128" || (f.name == "get_lockup_period" && f.output == "u32")) {
        let (slot, indices): (_, &[&str]) = match f.name.as_str() {
            "get_lockup_period" if f.output == "u32" => ("periods", &["Address"]),
            "get_supply_count" => ("counts", &["Address"]),
            "get_supply_limit" | "get_max_balance" => ("limits", &["Address"]),
            "get_id_balance" => ("holdings", &["Address", "Address"]),
            _ => return None,
        };
        let cell = ir.contract.storage.get(slot)?;
        if cell.indices != indices || cell.ty != f.output {
            return None;
        }
        return Some(format!(
            "(⟨({},{},{}),{},{}⟩ : SupplyRead.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            cell.class,
            quoted(&cell.key)
        ));
    }
    let limit = matches!(f.name.as_str(), "set_supply_limit" | "set_max_balance");
    let preset = matches!(f.name.as_str(), "preset_supply_count" | "preset_id_balance");
    let period = f.name == "set_lockup_period";
    let locks = f.name == "preset_locks";
    if (limit || preset || period || locks || f.name == "mark_preset_completed")
        && !f.view
        && f.output == "void"
    {
        let c = &ir.contract;
        let slot = match f.name.as_str() {
            "set_supply_limit" | "set_max_balance" => "limits",
            "preset_supply_count" => "counts",
            "preset_id_balance" => "holdings",
            "set_lockup_period" => "periods",
            "preset_locks" => "schedules",
            _ => "finalized",
        };
        let cell = c.storage.get(slot)?;
        let (index, auth) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "authorize")?;
        let identity = f.name == "preset_id_balance";
        let indices: &[&str] = if identity || locks {
            &["Address", "Address"]
        } else {
            &["Address"]
        };
        let value = if locks {
            "LockedDetails"
        } else if period {
            "u32"
        } else if limit || preset {
            "i128"
        } else {
            "Unit"
        };
        if cell.indices != indices
            || cell.ty != value
            || auth.public
            || auth.view
            || auth.output != "void"
        {
            return None;
        }
        let entry = format!(
            "(⟨(⟨({},{},{}),{},{}⟩ : PresetRead.Entry),({index},{},{},{}),{}⟩ : PresetMark.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            cell.class,
            quoted(&cell.key),
            quoted(&auth.name),
            pairs(&auth.params),
            body(&auth.body)?,
            c.errors.get("UnauthorizedRole")?
        );
        if locks {
            let (j, sum) = c
                .functions
                .iter()
                .enumerate()
                .find(|(_, g)| g.name == "sum")?;
            if sum.public || !sum.view || sum.output != "i128" {
                return None;
            }
            return Some(format!(
                "(⟨{entry},({j},{},{},{}),{},{},{},{},{},{},{}⟩ : LockSum.Entry)",
                quoted(&sum.name),
                pairs(&sum.params),
                body(&sum.body)?,
                pairs(c.records.get("LockedTokens")?),
                pairs(c.records.get("LockedDetails")?),
                pairs(c.records.get("LockupStatePreset")?),
                c.errors.get("InvalidAmount")?,
                c.errors.get("MathOverflow")?,
                c.errors.get("LockBoundExceeded")?,
                c.errors.get("PresetAlreadyCompleted")?
            ));
        }
        if period {
            let fields = pairs(c.records.get("LockupPeriodSet")?);
            return Some(format!("(⟨{entry},{fields}⟩ : PeriodWrite.Entry)"));
        }
        if preset {
            let (helper, record) = if identity {
                ("preset", "IdBalancePreset")
            } else {
                ("update", "SupplyCountUpdated")
            };
            let (id, update) = c
                .functions
                .iter()
                .enumerate()
                .find(|(_, g)| g.name == helper)?;
            if update.public || update.view || update.output != "void" {
                return None;
            }
            return Some(format!(
                "(⟨{entry},({id},{},{},{}),{},{},{}⟩ : SupplyPreset.Entry)",
                quoted(&update.name),
                pairs(&update.params),
                body(&update.body)?,
                c.errors.get("InvalidAmount")?,
                c.errors.get("PresetAlreadyCompleted")?,
                pairs(c.records.get(record)?)
            ));
        }
        if limit {
            return Some(format!(
                "(⟨{entry},{},{}⟩ : SupplyWrite.Entry)",
                c.errors.get("InvalidAmount")?,
                pairs(c.records.get(if f.name == "set_max_balance" {
                    "MaxBalanceSet"
                } else {
                    "SupplyLimitSet"
                })?)
            ));
        }
        return Some(entry);
    }
    if !f.view && f.output == "bool" {
        let (field, indices): (_, &[&str]) = match f.name.as_str() {
            "is_preset_completed" => ("finalized", &["Address"]),
            "is_country_allowed" => ("$countries_allowed", &["Address", "u32"]),
            "is_country_restricted" => ("$countries_restricted", &["Address", "u32"]),
            _ => return None,
        };
        let cell = ir.contract.storage.get(field)?;
        if cell.indices != indices || cell.ty != "Unit" {
            return None;
        }
        return Some(format!(
            "(⟨({},{},{}),{},{}⟩ : PresetRead.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            cell.class,
            quoted(&cell.key)
        ));
    }
    let registry = f.name == "set_identity_registry_storage";
    if (registry || f.name == "set_compliance_address") && !f.view && f.output == "void" {
        let c = &ir.contract;
        let (aux, slot) = match f.body.last()?.op.as_str() {
            "write" => ("none".to_owned(), f.body.last()?.name.as_str()),
            "do" => {
                let (index, helper) = c.functions.iter().enumerate().find(|(_, g)| {
                    g.name
                        == if registry {
                            "$countries_set_registry"
                        } else {
                            "$countries_set_controller"
                        }
                })?;
                if helper.public || helper.view || helper.output != "void" {
                    return None;
                }
                let [write] = helper.body.as_slice() else {
                    return None;
                };
                (
                    format!(
                        "some ({index},{},{},{})",
                        quoted(&helper.name),
                        pairs(&helper.params),
                        body(&helper.body)?
                    ),
                    write.name.as_str(),
                )
            }
            _ => return None,
        };
        let cell = c.storage.get(slot)?;
        if cell.indices != ["Address"] || cell.ty != "Address" {
            return None;
        }
        let write = format!(
            "(⟨({},{},{}),{},{},{},{}⟩ : ControllerWrite.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            aux,
            cell.class,
            quoted(&cell.key),
            c.errors.get(if registry {
                "UnauthorizedRole"
            } else {
                "AdminNotSet"
            })?
        );
        if !registry {
            return Some(write);
        }
        let (index, auth) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == "authorize")?;
        if auth.public || auth.view || auth.output != "void" {
            return None;
        }
        return Some(format!(
            "(⟨{write},{index},{},{},{}⟩ : RegistryWrite.Entry)",
            quoted(&auth.name),
            pairs(&auth.params),
            body(&auth.body)?
        ));
    }
    let (index, output, missing) = match f.name.as_str() {
        "get_compliance_address" => ("Address", "Address", "ComplianceNotSet"),
        "get_key" => ("u32", "Bytes64", "AuditorNotRegistered"),
        _ => return None,
    };
    let [_, extend, _] = f.body.as_slice() else {
        return None;
    };
    let cell = ir.contract.storage.get(&extend.name)?;
    if cell.indices != [index] || cell.ty != output || f.output != output {
        return None;
    }
    Some(format!(
        "(⟨({},{},{}),{},{},{},{}⟩ : RenewRequired.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        f.view,
        cell.class,
        quoted(&cell.key),
        ir.contract.errors.get(missing)?
    ))
}

pub(super) fn auditor(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if !matches!(f.name.as_str(), "register_key" | "rotate_key") || f.view || f.output != "void" {
        return None;
    }
    let c = &ir.contract;
    let (idx, check) = c
        .functions
        .iter()
        .enumerate()
        .find(|(_, g)| g.name == "validate")?;
    if check.public || !check.view || check.output != "void" {
        return None;
    }
    let (gate, auth) = c
        .functions
        .iter()
        .enumerate()
        .find(|(_, g)| g.name == "authorize")?;
    let cell = c.storage.get("entries")?;
    if auth.public
        || auth.view
        || auth.output != "void"
        || cell.ty != "Bytes64"
        || cell.indices != ["u32"]
    {
        return None;
    }
    Some(format!(
        "(⟨({},{},{}),{idx},({},{},{}),{},{},({gate},{},{},{}),{},{},{},{},{},{},{}⟩ : PointSource.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        quoted(&check.name),
        pairs(&check.params),
        body(&check.body)?,
        c.errors.get("IdentityPoint")?,
        c.errors.get("PointNotOnCurve")?,
        quoted(&auth.name),
        pairs(&auth.params),
        body(&auth.body)?,
        cell.class,
        quoted(&cell.key),
        pairs(c.records.get("Registered")?),
        pairs(c.records.get("Rotated")?),
        c.errors.get("UnauthorizedRole")?,
        c.errors.get("AuditorAlreadyRegistered")?,
        c.errors.get("AuditorNotRegistered")?
    ))
}

pub(super) fn upgrade(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if f.name != "upgrade" || f.view || f.output != "void" {
        return None;
    }
    Some(format!(
        "(⟨({},{},{}),{}⟩ : ManagerUpgrade.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        ir.contract.errors.get("UnauthorizedRole")?
    ))
}

pub(super) fn seeds(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if f.name != "__constructor" || f.view || f.output != "void" {
        return None;
    }
    let c = &ir.contract;
    let init = c
        .functions
        .iter()
        .find(|g| g.name == "$roles___constructor")?;
    let admin = c.storage.get("$roles_chief")?;
    if init.public || init.view || init.output != "void" || !admin.indices.is_empty() {
        return None;
    }
    let entry = format!(
        "(⟨({},{},{}),({},{},{}),{},{},{},{}⟩ : RoleSeeds.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        quoted(&init.name),
        pairs(&init.params),
        body(&init.body)?,
        admin.class,
        quoted(&admin.key),
        quoted(&admin.ty),
        c.errors.get("AdminAlreadySet")?
    );
    let asset = (f.params.len() == 3)
        .then(|| c.storage.get("asset"))
        .flatten();
    if f.params.len() != 2 && asset.is_none() {
        return Some(entry);
    }
    let helper = |name: &str, output: &str| {
        let (j, g) = c
            .functions
            .iter()
            .enumerate()
            .find(|(_, g)| g.name == name)?;
        if g.public || g.view || g.output != output {
            return None;
        }
        Some(format!(
            "({j},{},{},{})",
            quoted(&g.name),
            pairs(&g.params),
            body(&g.body)?
        ))
    };
    let index = c.functions.iter().position(|g| g.name == init.name)?;
    let companion = match f.body.len() {
        2 if asset.is_some() => "none".to_owned(),
        1 => "none".to_owned(),
        2 => {
            let name = ["$binder___constructor", "$countries___constructor"]
                .into_iter()
                .find(|name| c.functions.iter().any(|g| g.name == *name))?;
            format!("some {}", helper(name, "void")?)
        }
        _ => return None,
    };
    let manager = format!(
        "(⟨{entry},{index},{},{},{},{companion}⟩ : ManagerSeeds.Entry)",
        helper("$roles_seed_account", "Vec<Symbol>")?,
        helper("$roles_seed_role", "Address")?,
        c.errors.get("AdminNotSet")?
    );
    if let Some(cell) = asset {
        if !cell.indices.is_empty() || cell.ty != "Address" {
            return None;
        }
        return Some(format!(
            "(⟨{manager},{},{}⟩ : AssetInit.Entry)",
            cell.class,
            quoted(&cell.key)
        ));
    }
    Some(manager)
}

pub(super) fn score(ir: &Typed, f: &crate::syntax::Func) -> Option<String> {
    if f.name == "get_score" && !f.view && f.output == "Score" {
        let migrate = ir.contract.functions.iter().find(|g| g.name == "migrate")?;
        if migrate.public || migrate.view || migrate.output != "Score" {
            return None;
        }
        return Some(format!(
            "((({},{},{}),({},{},{})) : ScoreRead.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            quoted(&migrate.name),
            pairs(&migrate.params),
            body(&migrate.body)?
        ));
    }
    let slot = |name: &str| {
        let cell = ir.contract.storage.get(name)?;
        if cell.indices != ["Address"] {
            return None;
        }
        Some(format!(
            "({},{},{},{})",
            quoted(name),
            cell.class,
            quoted(&cell.key),
            quoted(&cell.ty)
        ))
    };
    let setter = f.name == "set_score" && !f.view && f.output == "void";
    if (setter && f.params.len() == 2) || (f.name == "get_score" && f.view && f.output == "u32") {
        return Some(format!(
            "(⟨({},{},{}),{},{}⟩ : LegacyScore.Entry)",
            quoted(&f.name),
            pairs(&f.params),
            body(&f.body)?,
            slot("scores")?,
            pairs(ir.contract.records.get("Score")?)
        ));
    }
    if !setter {
        return None;
    }
    Some(format!(
        "(⟨({},{},{}),{},{},{}⟩ : ScoreWrite.Entry)",
        quoted(&f.name),
        pairs(&f.params),
        body(&f.body)?,
        slot("versions")?,
        slot("scores")?,
        pairs(ir.contract.records.get("Score")?)
    ))
}

pub(super) fn accept(ir: &Typed, name: &str, stmts: &[Stmt]) -> Option<String> {
    let c = &ir.contract;
    let admin = c.storage.get("$roles_chief")?;
    let pending = c.storage.get("$roles_pending")?;
    if !admin.indices.is_empty() || !pending.indices.is_empty() {
        return None;
    }
    Some(format!(
        "(⟨{},{},{},{},{},{},{},{},{},{},{},{},{}⟩ : CheckedAccept.Entry)",
        quoted(name),
        body(stmts)?,
        admin.class,
        quoted(&admin.key),
        quoted(&admin.ty),
        pending.class,
        quoted(&pending.key),
        quoted(&pending.ty),
        pairs(c.records.get(&pending.ty)?),
        pairs(c.records.get("Accepted")?),
        c.errors.get("AdminNotSet")?,
        c.errors.get("NoPendingTransfer")?,
        c.errors.get("TransferExpired")?
    ))
}

pub(super) fn membership(ir: &Typed, name: &str) -> Option<String> {
    if !matches!(name, "renounce_role" | "revoke_role" | "grant_role") {
        return None;
    }
    let c = &ir.contract;
    let function = |key: &str| {
        let f = c.functions.iter().find(|f| f.name == key)?;
        if f.public != (key == name) || f.view || f.output != "void" {
            return None;
        }
        Some(format!(
            "({},{},{})",
            quoted(key),
            pairs(&f.params),
            body(&f.body)?
        ))
    };
    let gate = if name != "renounce_role" {
        format!("some {}", function("$roles_authorize")?)
    } else {
        "none".to_owned()
    };
    let slots = ["members", "ranks", "sizes", "groups", "chief"]
        .into_iter()
        .map(|k| {
            let field = format!("$roles_{k}");
            let s = c.storage.get(&field)?;
            let indices = s
                .indices
                .iter()
                .map(|t| quoted(t))
                .collect::<Vec<_>>()
                .join(",");
            Some(format!(
                "({},{},{},{},[{indices}])",
                quoted(&field),
                s.class,
                quoted(&s.key),
                quoted(&s.ty)
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    let storage = format!(
        "[{}],{},{},{}",
        slots.join(","),
        pairs(c.records.get("RoleAccountKey")?),
        pairs(c.records.get("RoleChange")?),
        c.errors.get("UnauthorizedRole")?
    );
    if name == "grant_role" {
        return Some(format!(
            "(⟨{},{gate},{},{},{},{storage},{}⟩ : CheckedGrant.Entry)",
            function(name)?,
            function("$roles_grant")?,
            function("$roles_append")?,
            function("$roles_new_group")?,
            c.errors.get("MaxRolesExceeded")?
        ));
    }
    Some(format!(
        "(⟨{},{gate},{},{},{},{storage},{},{}⟩ : CheckedRemoval.Entry)",
        function(name)?,
        function("$roles_revoke")?,
        function("$roles_move_last")?,
        function("$roles_erase_group")?,
        c.errors.get("RoleNotHeld")?,
        c.errors.get("RoleIsEmpty")?
    ))
}

pub(super) fn entry(ir: &Typed, gate: &str, suffix: &[Stmt]) -> Option<String> {
    let c = &ir.contract;
    let [branch] = suffix.first()?.args.as_slice() else {
        return None;
    };
    let [_, yes, no] = branch.args.as_slice() else {
        return None;
    };
    let resolve = |e: &Expr| {
        let name = e.op.strip_prefix('@')?;
        let f = c.functions.iter().find(|f| f.name == name)?;
        if e.kind() != Kind::LocalCall || f.public || f.view || f.output != "void" {
            return None;
        }
        Some(format!(
            "({},{},{})",
            quoted(name),
            pairs(&f.params),
            body(&f.body)?
        ))
    };
    let slot = c.storage.get("$roles_pending")?;
    if !slot.indices.is_empty() {
        return None;
    }
    let errors = [
        "NoPendingTransfer",
        "InvalidPendingAccount",
        "InvalidTransferDeadline",
    ]
    .into_iter()
    .map(|k| Some(format!("({},{})", quoted(k), c.errors.get(k)?)))
    .collect::<Option<Vec<_>>>()?;
    Some(format!(
        "(⟨{gate},{},{},{},{},{},{},{},{},[{}]⟩ : CheckedTransfer.Entry)",
        body(suffix)?,
        resolve(yes)?,
        resolve(no)?,
        slot.class,
        quoted(&slot.key),
        quoted(&slot.ty),
        pairs(c.records.get(&slot.ty)?),
        pairs(c.records.get("Nomination")?),
        errors.join(",")
    ))
}
