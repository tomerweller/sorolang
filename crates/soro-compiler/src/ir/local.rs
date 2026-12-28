//! Invocation-local records are WASM pointers, never host Vals. Check both
//! declarations and inferred types; in particular, forbid serialization,
//! equality, raw events, auth arguments and polymorphic container operations.
use super::*;

fn contains(c: &Contract, ty: &Type) -> bool {
    c.is_local(ty) || ty.children().any(|child| contains(c, child))
}

fn expression(c: &Contract, e: &Expr, allowed: bool) -> Result<()> {
    let local = c.is_local(&e.ty);
    let producer = matches!(
        e.kind,
        Kind::Construct
            | Kind::LocalCall(_)
            | Kind::Callback(_)
            | Kind::Match
            | Kind::Arm { .. }
            | Kind::Field(_)
            | Kind::Branch
            | Kind::Local(_)
            | Kind::Fail(_)
            | Kind::Builtin(
                Op::Bind(_) | Op::Fold | Op::Repeat | Op::RepeatWhile | Op::BufferedRange
            )
    );
    if contains(c, &e.ty) && (!allowed || !local || !producer) {
        return Err((e.at, "local record cannot cross a host boundary".into()));
    }
    for (i, a) in e.args.iter().enumerate() {
        let internal = match e.kind {
            Kind::LocalCall(_)
            | Kind::Arm { .. }
            | Kind::Branch
            | Kind::Field(_)
            | Kind::Builtin(Op::Bind(_)) => true,
            Kind::Construct => local,
            Kind::Match
            | Kind::Builtin(Op::Fold | Op::Repeat | Op::RepeatWhile | Op::BufferedRange) => i > 0,
            _ => false,
        };
        expression(c, a, internal)?;
    }
    Ok(())
}

pub(super) fn check(c: &Contract) -> Result<()> {
    if c.local_records.is_empty() {
        return Ok(());
    }
    let wire = |t: &Type| !contains(c, t);
    let internal = |t: &Type| wire(t) || c.is_local(t);
    let invalid = |at| (at, "local record in a wire type or container".into());
    for s in c.storage.values() {
        if !wire(&s.ty) || s.indices.iter().any(|t| !wire(t)) {
            return Err(invalid(s.at));
        }
    }
    for (name, schema) in &c.schemas {
        if schema.types().iter().any(|t| !wire(t)) {
            return Err(invalid(c.type_positions[name]));
        }
    }
    for e in c.events.values() {
        if e.fields.iter().any(|(_, t)| !wire(t)) {
            return Err(invalid(e.at));
        }
    }
    for (name, fields) in &c.records {
        let local = c.local_records.contains(name);
        if local && !(1..=32).contains(&fields.len()) {
            return Err((
                c.type_positions[name],
                "local record must have 1 to 32 fields".into(),
            ));
        }
        if fields
            .iter()
            .any(|(_, t)| if local { !internal(t) } else { !wire(t) })
        {
            return Err(invalid(c.type_positions[name]));
        }
    }
    for (f, exported) in c
        .functions
        .iter()
        .map(|f| (f, f.public))
        .chain(c.interfaces.values().map(|f| (f, true)))
    {
        let valid = |t: &Type| if exported { wire(t) } else { internal(t) };
        if !valid(&f.output) || f.params.iter().any(|(_, t)| !valid(t)) {
            return Err((
                f.at,
                "local record in an external signature or container".into(),
            ));
        }
        for s in statements(&f.body) {
            let allowed = matches!(
                s.kind,
                StmtKind::Let { .. } | StmtKind::Discard(_) | StmtKind::Return(_)
            );
            for e in s.expressions() {
                expression(c, e, allowed)?;
            }
        }
    }
    Ok(())
}

/// Records that never cross a host boundary, declared or not. They follow
/// exactly the rules for `local struct`, so an ordinary struct used only as
/// an intermediate value needs no annotation. Adding a container can admit
/// the records inside it, so repeat until nothing changes.
pub(crate) fn infer(c: &Contract, constructed: impl Fn(&str) -> bool) -> Option<Contract> {
    let candidates = c
        .records
        .keys()
        .filter(|name| !name.starts_with('$') && !c.local_records.contains(*name));
    // Only a constructed record can change the emitted code. Still consider
    // enclosing declarations: an unused outer struct can constrain an inner one.
    if !candidates.clone().any(|name| constructed(name)) {
        return None;
    }
    let mut trial = c.clone();
    loop {
        let before = trial.local_records.len();
        for name in candidates.clone() {
            if trial.local_records.insert(name.clone()) && check(&trial).is_err() {
                trial.local_records.remove(name);
            }
        }
        if trial.local_records.len() == before {
            return trial
                .local_records
                .difference(&c.local_records)
                .any(|name| constructed(name))
                .then_some(trial);
        }
    }
}
