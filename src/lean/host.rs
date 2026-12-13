use super::*;

pub(super) fn inline(ns: &str) -> String {
    let mut out = include_str!("../../lean/SoroHost.lean").replacen(
        "import Std",
        &format!("import Std\nnamespace {ns}"),
        1,
    );
    for source in [
        include_str!("../../lean/Wire.lean"),
        include_str!("../../lean/Hashes.lean"),
        include_str!("../../lean/Fields.lean"),
        include_str!("../../lean/Authorization.lean"),
        include_str!("../../lean/Assets.lean"),
        include_str!("../../lean/Network.lean"),
    ] {
        out.push('\n');
        out.push_str(source);
    }
    for (name, bytes) in [
        (
            "bls_mds3",
            include_bytes!("../../stdlib/poseidon-mds.xdr").as_slice(),
        ),
        (
            "bls_rounds3",
            include_bytes!("../../stdlib/poseidon-rc.xdr").as_slice(),
        ),
        (
            "bn_diag4",
            include_bytes!("../../stdlib/poseidon2-mat_diag.xdr").as_slice(),
        ),
        (
            "bn_rounds4",
            include_bytes!("../../stdlib/poseidon2-rc.xdr").as_slice(),
        ),
    ] {
        write!(out, "\ndef Field.{name} := Field.table \"").unwrap();
        for b in bytes {
            write!(out, "{b:02x}").unwrap();
        }
        out.push_str("\"\n");
    }
    out
}

/// Assemble the shared Lean host module imported by generated contract models.
pub fn runtime() -> String {
    inline("Soro") + "\nend Soro\n"
}

impl Emitter<'_> {
    // Assemble each exported adapter separately to keep large protocols
    // below the elaborator's per-declaration limits.
    pub(super) fn adapter(&mut self) -> Result<String> {
        let mut out = String::new();
        let mut cases = String::new();
        for f in self
            .c
            .functions
            .iter()
            .filter(|f| f.public && f.name != "__check_auth")
        {
            let n = id(&f.name);
            let mut args = vec![];
            let mut steps = String::new();
            let mut missing = false;
            for (i, (_, t)) in f.params.iter().enumerate() {
                let Some(parse) = codec::decoder(self.c, t, &format!("arg{i}"), &mut vec![]) else {
                    missing = true;
                    break;
                };
                writeln!(
                    steps,
                    "    let some p{i} := ({parse} : Option {}) | return .invocation",
                    ty(self.c, t)?
                )
                .unwrap();
                args.push(format!("p{i}"));
            }
            if missing {
                self.assumptions.insert(format!(
                    "custom linked argument decoder required: {}",
                    f.name
                ));
                writeln!(cases, "  | {} => .unmodeled", quoted(&f.name)).unwrap();
                continue;
            }
            let pattern = (0..args.len())
                .map(|i| format!("arg{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let encoded = observe(self.c, &f.output, "result");
            writeln!(out,"\ndef linked_{n} (s : State) : Reply Val := Id.run do\n  match s.scope with\n  | [{pattern}] => do\n{steps}    return runLinked s (entry_{n} {}) (fun result => {encoded})\n  | _ => return .invocation",args.join(" ")).unwrap();
            writeln!(cases, "  | {} => linked_{n} s", quoted(&f.name)).unwrap();
        }
        if !self.c.functions.iter().any(|f| f.name == "__constructor") {
            cases.push_str("  | \"__constructor\" => if frame.scope.isEmpty then .ok .unit frame.toWorld else .invocation\n");
        }
        writeln!(out,"\ndef contractWith (hooks : Hooks) : Contract := fun route frame =>\n  let s : State := {{toFrame := frame, route := route, hooks := hooks}}\n  match frame.entry with\n{cases}  | _ => .invocation\n\ndef contractModel := contractWith {{}}").unwrap();
        Ok(out)
    }

    pub(super) fn interpretation(&mut self, e: &Expr, ret: &str) -> String {
        let op = &e.op;
        let params = (0..e.args.len())
            .map(|i| format!("p{i}"))
            .collect::<Vec<_>>();
        let args = observations(self.c, &e.args, &params);
        let name = op.trim_start_matches('@');
        let convert = |raw: String| {
            if ret == "void" {
                return format!(
                    "({raw}).convert (fun v => if v == Val.unit then some () else none)"
                );
            }
            codec::decoder(self.c, ret, "v", &mut vec![]).map_or(".unmodeled".into(), |d| {
                format!("({raw}).convert (fun v => {d})")
            })
        };
        let body = if let Some((_, method)) =
            op.split_once(':').and_then(|(_, n)| n.split_once('.'))
        {
            self.assumptions.insert(format!(
                "external: {} (bind by address to a contract, asset model, or explicit hook)",
                op.split_once(':').unwrap().1
            ));
            let call_args = observations(self.c, &e.args[1..], &params[1..]);
            convert(format!("s.invoke p0 {} {call_args}", quoted(method)))
        } else {
            match name {
                "deploy" => {
                    self.assumptions.insert("lifecycle: uploaded code, network ID, deployer StrKey and constructor model".into());
                    let vs = observe(self.c, typ(&e.args[2]), "p2");
                    format!(
                        "match {vs}.elements with | some xs => Network.deploy s p0 p1 xs | _ => .unmodeled"
                    )
                }
                "invoke" => {
                    self.assumptions
                        .insert("external: runtime invocation, bind destination by address".into());
                    "s.invoke p0 p1 p2".into()
                }
                "verify_ed25519" | "verify_secp256r1" | "verify_ml_dsa_65" => {
                    self.assumptions.insert(format!(
                        "crypto: {name} (explicit true/false signature fact)"
                    ));
                    format!("s.signature {} {args}", quoted(name))
                }
                _ if name.starts_with("decode$") => {
                    self.assumptions
                        .insert(format!("custom decoder required: {name}"));
                    ".unmodeled".into()
                }
                _ => {
                    self.assumptions
                        .insert(format!("crypto: {name} (explicit result fact)"));
                    convert(format!("s.fact {} {args}", quoted(name)))
                }
            }
        };
        if body == ".unmodeled" {
            self.assumptions
                .insert(format!("explicit interpretation required: {op}"));
        }
        format!("fun s {} => {body}", params.join(" "))
    }
}
