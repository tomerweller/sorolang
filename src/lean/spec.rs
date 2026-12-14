//! Emit propositions separately from their proofs. Neither is an axiom.
use super::*;
use crate::spec::Term;
pub(crate) mod infer;
mod profiles;

fn term(e: &Term) -> String {
    match e {
        Term::Literal(n) if n == "true" || n == "false" => n.clone(),
        Term::Literal(n) => format!("({n} : Int)"),
        Term::Param(name) => format!("v_{}", id(name)),
        Term::Result => "result".into(),
        Term::Read {
            old,
            name,
            keys,
            default,
            ..
        } => {
            let state = if *old { "s" } else { "t" };
            let mut read = format!("{state}.s_{}", id(name));
            for key in keys {
                write!(read, " {}", term(key)).unwrap();
            }
            match default {
                Some(x) => format!("(({read}).getD {})", term(x)),
                None => format!("({read})"),
            }
        }
        Term::Authorized(who, optional) => {
            let check = if *optional { "some a.1" } else { "a.1" };
            format!(
                "((t.auth.drop s.auth.length).any fun a => {check} == {})",
                term(who)
            )
        }
        Term::Unary(op, x) => format!("({}{})", if op == "!" { "!" } else { "-" }, term(x)),
        Term::Binary(op, x, y) => {
            let (x, y) = (term(x), term(y));
            match op.as_str() {
                ">" | "<" | ">=" | "<=" => format!("(decide ({x} {op} {y}))"),
                _ => format!("({x} {op} {y})"),
            }
        }
    }
}

fn clauses(xs: &[Term]) -> String {
    xs.iter()
        .map(|x| format!("{} = true", term(x)))
        .collect::<Vec<_>>()
        .join(" ∧\n    ")
}

fn params(c: &Contract, f: &Func) -> Result<(String, String)> {
    let mut binders = String::new();
    let mut args = String::new();
    for (name, t) in &f.params {
        write!(binders, " (v_{} : {})", id(name), ty(c, t)?).unwrap();
        write!(args, " v_{}", id(name)).unwrap();
    }
    Ok((binders, args))
}

pub(super) fn declarations(ir: &Typed, out: &mut String) -> Result<()> {
    let c = &ir.contract;
    if c.spec.is_none()
        && !ir.spec.fungible
        && !c
            .functions
            .iter()
            .any(|f| profiles::select(ir, f).is_some())
    {
        return Ok(());
    }
    let inv = !ir.spec.invariants.is_empty();
    if c.spec.is_some() {
        writeln!(out, "\n-- explicit Soro spec").unwrap();
    }
    writeln!(out, "\nnamespace Native").unwrap();
    if inv {
        writeln!(
            out,
            "def invariant (t : State) : Prop :=\n    {}",
            clauses(&ir.spec.invariants)
        )
        .unwrap();
        if let Some(init) = c.functions.iter().find(|f| f.name == "__constructor") {
            let (p, a) = params(c, init)?;
            let forall = if p.is_empty() {
                String::new()
            } else {
                format!("∀{p}, ")
            };
            writeln!(out,"def initial : Prop := {forall}Proof.Ensures {{}} (entry___constructor{a}) (fun _ t => invariant t)").unwrap();
        } else {
            writeln!(out, "def initial : Prop := invariant {{}}").unwrap();
        }
    }
    for f in c
        .functions
        .iter()
        .filter(|f| f.public && f.name != "__constructor")
    {
        let name = id(&f.name);
        let (p, a) = params(c, f)?;
        let pre = format!("∀ (s : State){p}, s.linked = false →");
        let run = format!("Proof.Ensures s (entry_{name}{a})");
        if let Some(profile) = profiles::select(ir, f) {
            writeln!(
                out,
                "def profile_{name} : Prop := {pre}\n  {run} fun result t =>\n    {}",
                profile
                    .facts
                    .iter()
                    .map(|(_, p)| p.as_str())
                    .collect::<Vec<_>>()
                    .join(" ∧\n    ")
            )
            .unwrap();
        }
        if let Some(xs) = ir.spec.methods.get(&f.name) {
            writeln!(
                out,
                "def post_{name} : Prop := {pre}\n  {run} fun result t =>\n    {}",
                clauses(xs)
            )
            .unwrap();
        }
        if inv {
            writeln!(
                out,
                "def keep_{name} : Prop := {pre} invariant s →\n  {run} (fun _ t => invariant t)"
            )
            .unwrap();
        }
    }
    writeln!(out, "end Native").unwrap();
    Ok(())
}

// The generated checker deliberately uses a fresh theorem for each public
// entry, including views. Adding an entry creates a new proof obligation.
pub(crate) fn proofs(ir: &Typed) -> Result<String> {
    let c = &ir.contract;
    let ns = format!("Soro_{}", c.name);
    let mut out = format!("open Soro Soro.Proof {ns}\nnamespace {ns}.Checked\n");
    out += include_str!("../../lean/Native.lean");
    let inv = !ir.spec.invariants.is_empty();
    let mut defs = ir
        .order
        .iter()
        .map(|f| format!("f_{}", id(f)))
        .collect::<Vec<_>>();
    defs.extend(
        [
            "checked",
            "chooseM",
            "modifyLog",
            "recordObs",
            "renewInstance",
            "upgradeCode",
            "Network.install",
        ]
        .map(String::from),
    );
    infer::emit(ir, &defs.join(", "), &mut out)?;
    if inv {
        defs.push("Native.invariant".into())
    }
    let mut goal = |name: &str, entry: Option<&str>| {
        writeln!(out,"\ntheorem {name} : {ns}.Native.{name} := by\n  first\n  | exact {ns}.Native.prove_{name}\n  | unfold {ns}.Native.{name}").unwrap();
        if let Some(entry) = entry {
            writeln!(
                out,
                "    simp only [entry_{entry}, {}]\n    native_steps",
                defs.join(", ")
            )
            .unwrap();
        } else {
            writeln!(out, "    unfold Native.invariant\n    decide").unwrap();
        }
        writeln!(out, "#eval checkNative ``{ns}.Checked.{name}").unwrap();
    };
    if inv {
        goal(
            "initial",
            c.functions
                .iter()
                .find(|f| f.name == "__constructor")
                .map(|f| f.name.as_str()),
        );
    }
    for f in c
        .functions
        .iter()
        .filter(|f| f.public && f.name != "__constructor")
    {
        let name = id(&f.name);
        if profiles::select(ir, f).is_some() {
            goal(&format!("profile_{name}"), Some(&name));
        }
        if ir.spec.methods.contains_key(&f.name) {
            goal(&format!("post_{name}"), Some(&name));
        }
        if inv {
            goal(&format!("keep_{name}"), Some(&name));
        }
    }
    writeln!(out, "end {ns}.Checked").unwrap();
    Ok(out)
}
