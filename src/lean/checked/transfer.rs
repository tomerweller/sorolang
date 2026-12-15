use super::{Expr, Kind, Stmt, Typed, quoted};

// Preorder with explicit arities preserves tree boundaries, including
// evaluation order within the short-circuit check and the event.
fn expression(e: &Expr, out: &mut Vec<String>) -> Option<()> {
    let kind = match e.kind() {
        Kind::Value => "value",
        Kind::Read => "read",
        Kind::Require => "require",
        Kind::Builtin(_) => "builtin",
        Kind::Logic => "logic",
        Kind::Compare => "compare",
        Kind::Checked => "checked",
        Kind::Field => "field",
        Kind::Construct => "construct",
        Kind::LocalCall => "call",
        Kind::Branch => "branch",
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

fn pairs(xs: &[(String, String)]) -> String {
    let rows = xs
        .iter()
        .map(|(k, v)| format!("({},{})", quoted(k), quoted(v)))
        .collect::<Vec<_>>();
    format!("[{}]", rows.join(","))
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
