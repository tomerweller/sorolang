use super::*;
use crate::ir::{byte_length, element, map_types};
use std::collections::BTreeSet;

pub(super) fn ty(c: &Contract, t: &str) -> Result<String> {
    Ok(match t {
        "Unit" | "void" => "Unit".into(),
        _ if crate::ir::integer(t) => "Int".into(),
        "Address" | "Val" | "Bytes" => t.into(),
        "bool" => "Bool".into(),
        "Symbol" => "String".into(),
        "String" => "Bytes".into(),
        "MuxedAddress" => "Muxed".into(),
        "Outcome" if c.enums.contains_key(t) => "Receipt".into(),
        _ if byte_length(t).is_some() => "Bytes".into(),
        _ if let Some(inner) = element(t) => format!("(List {})", ty(c, inner)?),
        _ if let Some(inner) = option_inner(t) => {
            format!("(Option {})", ty(c, inner)?)
        }
        _ if let Some((k, v)) = map_types(t) => format!("(List ({} × {}))", ty(c, k)?, ty(c, v)?),
        _ if let Some(parts) = tuple_fields(t) => {
            let fields = parts.map(|p| ty(c, p)).collect::<Result<Vec<_>>>()?;
            format!(
                "({})",
                if fields.is_empty() {
                    "Unit".into()
                } else {
                    fields.join(" × ")
                }
            )
        }
        _ if c.records.contains_key(t) || c.enums.contains_key(t) || c.schemas.contains_key(t) => {
            format!("R_{}", id(t))
        }
        _ => return Err((0, format!("unsupported Lean model type {t}"))),
    })
}

// The source permits forward references, whereas Lean elaborates in order.
pub(super) fn declarations(c: &Contract, out: &mut String) -> Result<()> {
    out.push_str("\ninductive ContractError where\n");
    if c.errors.is_empty() {
        out.push_str("  | noDeclaredErrors\n");
    }
    for name in c.errors.keys() {
        writeln!(out, "  | err_{}", id(name)).unwrap();
    }
    out.push_str("  deriving Repr, DecidableEq\n\ndef errorCode : ContractError → Nat\n");
    if c.errors.is_empty() {
        out.push_str("  | .noDeclaredErrors => 0\n");
    }
    for (name, code) in &c.errors {
        writeln!(out, "  | .err_{} => {code}", id(name)).unwrap();
    }
    let all: Vec<&str> = c
        .records
        .keys()
        .chain(c.schemas.keys())
        .chain(c.enums.keys())
        .map(String::as_str)
        .filter(|k| *k != "Outcome")
        .collect();
    let all_set: BTreeSet<&str> = all.iter().copied().collect();
    let deps_of = |n: &str| -> BTreeSet<&str> {
        let fields = if let Some(fields) = c.records.get(n) {
            fields.iter().map(|p| p.1.as_str()).collect()
        } else {
            c.schemas.get(n).map(Schema::types).unwrap_or_default()
        };
        fields
            .iter()
            .flat_map(|t| t.split(['<', '>', ',']))
            .filter(|p| all_set.contains(p))
            .collect()
    };
    let deps: BTreeMap<&str, BTreeSet<&str>> = all.iter().map(|&n| (n, deps_of(n))).collect();

    // Tarjan's SCC emits components in reverse topological order (dependencies first).
    struct Tarjan<'a> {
        deps: &'a BTreeMap<&'a str, BTreeSet<&'a str>>,
        next: usize,
        index: BTreeMap<&'a str, usize>,
        low: BTreeMap<&'a str, usize>,
        stack: Vec<&'a str>,
        on_stack: BTreeSet<&'a str>,
        sccs: Vec<Vec<&'a str>>,
    }
    impl<'a> Tarjan<'a> {
        fn visit(&mut self, v: &'a str) {
            let idx = self.next;
            self.next += 1;
            self.index.insert(v, idx);
            self.low.insert(v, idx);
            self.stack.push(v);
            self.on_stack.insert(v);
            for &w in &self.deps[v] {
                if !self.index.contains_key(w) {
                    self.visit(w);
                    let lw = self.low[w];
                    let lv = self.low.get_mut(v).unwrap();
                    if lw < *lv {
                        *lv = lw;
                    }
                } else if self.on_stack.contains(w) {
                    let iw = self.index[w];
                    let lv = self.low.get_mut(v).unwrap();
                    if iw < *lv {
                        *lv = iw;
                    }
                }
            }
            if self.low[v] == self.index[v] {
                let mut scc = vec![];
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(w);
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort_unstable();
                self.sccs.push(scc);
            }
        }
    }
    let mut tarjan = Tarjan {
        deps: &deps,
        next: 0,
        index: BTreeMap::new(),
        low: BTreeMap::new(),
        stack: vec![],
        on_stack: BTreeSet::new(),
        sccs: vec![],
    };
    for &n in &all {
        if !tarjan.index.contains_key(n) {
            tarjan.visit(n);
        }
    }
    let mut beq_only: BTreeSet<&str> = BTreeSet::new();
    for scc in tarjan.sccs {
        let cyclic = scc.len() > 1 || deps[scc[0]].contains(scc[0]);
        let needs_beq = cyclic
            || scc
                .iter()
                .any(|n| deps[n].iter().any(|d| beq_only.contains(d)));
        if needs_beq {
            beq_only.extend(scc.iter().copied());
        }
        if cyclic {
            out.push_str("\nmutual\n");
        }
        for &n in &scc {
            let name = id(n);
            if let Some(fields) = c.records.get(n) {
                writeln!(out, "\nstructure R_{name} where").unwrap();
                for (key, t) in fields {
                    writeln!(out, "  f_{} : {}", id(key), ty(c, t)?).unwrap();
                }
            } else if let Some(Schema::Tuple(fields)) = c.schemas.get(n) {
                writeln!(out, "\nstructure R_{name} where").unwrap();
                for (i, t) in fields.iter().enumerate() {
                    writeln!(out, "  f_{i} : {}", ty(c, t)?).unwrap();
                }
            } else {
                writeln!(out, "\ninductive R_{name} where").unwrap();
                match c.schemas.get(n) {
                    Some(Schema::Union(cases)) => {
                        for (case, ts) in cases {
                            write!(out, "  | c_{}", id(case)).unwrap();
                            for (i, t) in ts.iter().enumerate() {
                                write!(out, " (p{i} : {})", ty(c, t)?).unwrap();
                            }
                            out.push('\n');
                        }
                    }
                    Some(Schema::Numeric(cases)) => {
                        for (case, _) in cases {
                            writeln!(out, "  | c_{}", id(case)).unwrap();
                        }
                    }
                    _ => {
                        for case in &c.enums[n] {
                            writeln!(out, "  | c_{}", id(case)).unwrap();
                        }
                    }
                }
            }
            if needs_beq {
                out.push_str("  deriving Repr, BEq\n");
            } else {
                out.push_str("  deriving Repr, DecidableEq\n");
            }
            if !cyclic {
                codec::encoder(c, n, out);
            }
            if let Some(Schema::Numeric(cases)) = c.schemas.get(n) {
                writeln!(out, "def R_{name}.number : R_{name} → Int").unwrap();
                for (case, v) in cases {
                    writeln!(out, "  | .c_{} => {v}", id(case)).unwrap();
                }
            }
        }
        if cyclic {
            out.push_str("end\n");
            for &n in &scc {
                let name = id(n);
                writeln!(
                    out,
                    "def R_{name}.toVal (x : R_{name}) : Val := observe {} x",
                    quoted(n)
                )
                .unwrap();
            }
        }
    }
    Ok(())
}
