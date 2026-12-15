//! Translation certificates for checked IR and a separate two-program screen.
//! The template screen is independent of the compiler. The Lean certificate
//! additionally checks the generated model against the serialized bytes.
use super::{Result, digest, err, hex_hash};
use crate::{
    ir::Kind,
    syntax::{Contract, Expr, Func},
};
use soroban_env_common::{
    meta,
    xdr::{Limits, ReadXdr, ScSpecEntry, ScSpecTypeDef},
};
use wasmparser::{Parser, Payload, Validator};
mod data;
mod delegates;
mod effects;
mod key_fold;
mod memory;
mod record;
mod settlement;
mod views;

const ADD: &str = "contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }";
const SUB: &str = "contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a - b } }";

pub(super) fn validate(source: &str, wasm: &[u8]) -> Result<Option<&'static str>> {
    let op = match source.trim() {
        ADD => "add",
        SUB => "sub",
        _ => return Ok(None),
    };
    if !accepts(source.trim(), wasm) {
        return Err("arithmetic translation validation failed".into());
    }
    Ok(Some(op))
}

// The emitter of this witness is untrusted. Lean checks both its denotation
// against the entry model and its complete binary encoding against `wasm`.
fn comparison(e: &Expr) -> Option<&'static str> {
    if e.kind() != Kind::Compare {
        return None;
    }
    Some(match e.op.as_str() {
        "==" => ".eq",
        "!=" => ".ne",
        "<" => ".lt",
        "<=" => ".le",
        ">" => ".gt",
        ">=" => ".ge",
        _ => return None,
    })
}

fn arithmetic(e: &Expr) -> Option<&'static str> {
    Some(match e.op.as_str() {
        "+" => ".add",
        "-" => ".sub",
        "*" => ".mul",
        "/" => ".div",
        "%" => ".rem",
        _ => return None,
    })
}

fn bitwise(e: &Expr) -> Option<&'static str> {
    use crate::ir::Op;
    match e.kind() {
        Kind::Builtin(Op::BitAnd) => Some(".band"),
        Kind::Builtin(Op::BitOr) => Some(".bor"),
        Kind::Builtin(Op::BitXor) => Some(".bxor"),
        _ => None,
    }
}

fn wide(t: &str) -> bool {
    matches!(t, "u64" | "i64" | "u128" | "i128" | "u256" | "i256")
}

fn expression(c: &Contract, f: &Func, e: &Expr, ops: &mut Vec<&'static str>) -> Option<String> {
    if e.ty().as_str() != f.output {
        return None;
    }
    match (e.kind(), e.args.as_slice()) {
        (Kind::Value, []) if e.op == f.params[0].0 => Some(".first".into()),
        (Kind::Value, []) if e.op == f.params[1].0 => Some(".second".into()),
        (Kind::Value, []) if wide(&f.output) => {
            let n = e.op.strip_suffix(&f.output)?.parse::<i64>().ok()?;
            let bits = if f.output.starts_with('i') { 55 } else { 56 };
            if !(-(1i64 << bits)..(1i64 << bits)).contains(&n) {
                return None;
            }
            Some(format!("(.lit ({n}))"))
        }
        (Kind::Value, []) if f.output == "i32" => {
            let n = e.op.strip_suffix("i32")?.parse::<i32>().ok()?;
            Some(format!("(.lit ⟨({n}), by unfold Fits; decide⟩)"))
        }
        (Kind::Value, []) => Some(format!("(.lit ⟨{}, by decide⟩)", e.op.parse::<u32>().ok()?)),
        (Kind::Builtin(_), [l, r]) if f.output == "u32" => {
            let op = bitwise(e)?;
            let l = expression(c, f, l, ops)?;
            let r = expression(c, f, r, ops)?;
            Some(format!("(.bits {op} {l} {r})"))
        }
        (Kind::Checked, [l, r]) => {
            let op = arithmetic(e)?;
            let l = expression(c, f, l, ops)?;
            let r = expression(c, f, r, ops)?;
            ops.push(op);
            Some(format!("(.bin {op} {l} {r})"))
        }
        (Kind::Branch, [test, yes, no]) if f.output == "u32" => {
            let [l, r] = test.args.as_slice() else {
                return None;
            };
            let cmp = comparison(test)?;
            let l = expression(c, f, l, ops)?;
            let r = expression(c, f, r, ops)?;
            let yes = expression(c, f, yes, ops)?;
            let no = expression(c, f, no, ops)?;
            Some(format!("(.branch {cmp} {l} {r} {yes} {no})"))
        }
        (Kind::LocalCall, [l, r]) if f.output == "u32" => {
            let index = c
                .functions
                .iter()
                .position(|g| !g.public && g.name == e.op[1..])?;
            let l = expression(c, f, l, ops)?;
            let r = expression(c, f, r, ops)?;
            Some(format!("(.applyFn {index} {l} {r} expr{index})"))
        }
        _ => None,
    }
}

fn shared_ops(ops: &[&'static str]) -> Vec<&'static str> {
    let mut helpers = vec![];
    for (i, &op) in ops.iter().enumerate() {
        if !helpers.contains(&op) && ops[i + 1..].contains(&op) {
            helpers.push(op);
        }
    }
    helpers
}

enum Machine {
    Memory,
    Expression,
    Signed,
    Loop,
    Wide,
    Data,
}

// Serialize source references directly. Unlike the lowering witness, a
// local call contains no copy of the callee's body.
fn source_term(c: &Contract, f: &Func, e: &Expr) -> Option<String> {
    let child = |arg| source_term(c, f, arg);
    Some(match (e.kind(), e.args.as_slice()) {
        (Kind::Value, []) => match f.params.iter().position(|(n, _)| *n == e.op) {
            Some(0) => ".first".into(),
            Some(1) => ".second".into(),
            None => format!("(.lit ⟨{}, by decide⟩)", e.op.parse::<u32>().ok()?),
            _ => return None,
        },
        (Kind::Checked, [l, r]) => format!("(.bin {} {} {})", arithmetic(e)?, child(l)?, child(r)?),
        (Kind::Builtin(_), [l, r]) => {
            format!("(.bits {} {} {})", bitwise(e)?, child(l)?, child(r)?)
        }
        (Kind::Builtin(crate::ir::Op::Repeat), [limit, init, step])
            if child(limit)? == ".first" && child(init)? == ".second" =>
        {
            let index = c.functions.iter().position(|g| g.name == step.op)?;
            format!("(.repeatCall {index})")
        }
        (Kind::LocalCall, [l, r]) => {
            let name = e.op.get(1..)?;
            let index = c.functions.iter().position(|g| g.name == name)?;
            format!("(.call {index} {} {})", child(l)?, child(r)?)
        }
        (Kind::Branch, [test, yes, no]) => {
            let [l, r] = test.args.as_slice() else {
                return None;
            };
            format!(
                "(.branch {} {} {} {} {})",
                comparison(test)?,
                child(l)?,
                child(r)?,
                child(yes)?,
                child(no)?
            )
        }
        _ => return None,
    })
}

fn witness(ir: &crate::ir::Typed, wasm: &[u8]) -> Option<(Machine, String)> {
    let c = &ir.contract;
    if !c.docs.is_empty()
        || !c.errors.is_empty()
        || !c.events.is_empty()
        || !c.storage.is_empty()
        || !c.modules.is_empty()
        || !crate::syntax::valid_symbol(&c.name)
    {
        return None;
    }
    if let Some(bridge) = memory::witness(c, wasm) {
        return Some((Machine::Memory, bridge));
    }
    if let Some(bridge) = data::witness(c, wasm) {
        return Some((Machine::Data, bridge));
    }
    let mut ops = Vec::new();
    let mut bodies = Vec::new();
    let mut names = Vec::new();
    let mut unfold = Vec::new();
    let mut entry = None;
    let mut callback = None;
    for (i, f) in c.functions.iter().enumerate() {
        let [ret] = f.body.as_slice() else {
            return None;
        };
        let [e] = ret.args.as_slice() else {
            return None;
        };
        if f.imported
            || f.params.len() != 2
            || f.params.iter().any(|(_, t)| t != &f.output)
            || !(f.output == "u32"
                || ((f.output == "i32" || wide(&f.output)) && c.functions.len() == 1))
            || ret.op != "return"
            || !crate::syntax::valid_symbol(&f.name)
        {
            return None;
        }
        if f.public && entry.replace(i).is_some() {
            return None;
        }
        if f.public && f.output == "u32" && e.kind() == Kind::Builtin(crate::ir::Op::Repeat) {
            let [limit, init, step] = e.args.as_slice() else {
                return None;
            };
            if limit.kind() != Kind::Value
                || init.kind() != Kind::Value
                || limit.op != f.params[0].0
                || init.op != f.params[1].0
            {
                return None;
            }
            let j = c
                .functions
                .iter()
                .position(|g| !g.public && g.name == step.op)?;
            callback = Some((j, &step.op));
            names.push(format!("expr{j}"));
            bodies.push(String::new());
            continue;
        }
        let expr = expression(c, f, e, &mut ops)?;
        if f.public && wide(&f.output) {
            if ops.is_empty()
                || (f.output == "i128"
                    && ops
                        .iter()
                        .any(|op| *op != ".rem" && ops.iter().filter(|x| *x == op).count() >= 8))
            {
                return None;
            }
            return Some((
                Machine::Wide,
                include_str!("../../../lean/WideCertificate.lean.in")
                    .replace("@CONTRACT@", &c.name)
                    .replace("@FUNCTION@", &f.name)
                    .replace("@TREE@", &expr)
                    .replace("@TYPE@", &f.output)
                    .replace("@BITS@", &f.output[1..])
                    .replace("@SIGNED@", &f.output.starts_with('i').to_string())
                    .replace("@BYTES@", &format!("{wasm:?}"))
                    .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
                    .replace("@ARG_A@", &format!("{:?}", f.params[0].0.as_bytes()))
                    .replace("@ARG_B@", &format!("{:?}", f.params[1].0.as_bytes())),
            ));
        }
        if f.output == "i32" && f.public {
            return Some((
                Machine::Signed,
                include_str!("../../../lean/SignedCertificate.lean.in")
                    .replace("@CONTRACT@", &c.name)
                    .replace("@FUNCTION@", &f.name)
                    .replace("@EXPR@", &expr)
                    .replace("@BYTES@", &format!("{wasm:?}"))
                    .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
                    .replace("@ARG_A@", &format!("{:?}", f.params[0].0.as_bytes()))
                    .replace("@ARG_B@", &format!("{:?}", f.params[1].0.as_bytes())),
            ));
        }
        names.push(format!("expr{i}"));
        bodies.push(format!("def expr{i} : Expr := {expr}\n"));
        unfold.push(format!("expr{i}, f_{}", f.name));
    }
    let index = entry?;
    let f = &c.functions[index];
    let a = &f.params[0].0;
    let b = &f.params[1].0;
    // Lean definitions precede their users. WASM indices and helper
    // discovery instead use declaration order.
    let mut definitions = String::new();
    for name in &ir.order {
        let i = c.functions.iter().position(|g| &g.name == name)?;
        definitions.push_str(&bodies[i]);
    }
    // Repeated operators become helpers in order of first use, postorder.
    let helpers = shared_ops(&ops);
    let (common, tail) =
        include_str!("../../../lean/ExprCertificate.lean.in").split_once("@BEGIN_EXPRESSION@")?;
    let (proof, end) = tail.split_once("@END_EXPRESSION@")?;
    let proof = match callback {
        Some((j, name)) => include_str!("../../../lean/LoopCertificate.lean.in")
            .replace("@CALLBACK_INDEX@", &j.to_string())
            .replace("@CALLBACK@", name),
        None => proof.to_string(),
    };
    let terms = c
        .functions
        .iter()
        .map(|g| source_term(c, g, &g.body[0].args[0]))
        .collect::<Option<Vec<_>>>()?;
    Some((
        if callback.is_some() {
            Machine::Loop
        } else {
            Machine::Expression
        },
        format!("{common}{proof}{end}")
            .replace("@TERMS@", &format!("[{}]", terms.join(",")))
            .replace("@CONTRACT@", &c.name)
            .replace("@FUNCTION@", &f.name)
            .replace("@EXPR@", &names[index])
            .replace("@DEFINITIONS@", &definitions)
            .replace("@UNFOLD@", &unfold.join(", "))
            .replace("@BEFORE@", &format!("[{}]", names[..index].join(", ")))
            .replace("@AFTER@", &format!("[{}]", names[index + 1..].join(", ")))
            .replace("@HELPERS@", &format!("[{}]", helpers.join(", ")))
            .replace("@BYTES@", &format!("{wasm:?}"))
            .replace("@EXPORT@", &format!("{:?}", f.name.as_bytes()))
            .replace("@ARG_A@", &format!("{:?}", a.as_bytes()))
            .replace("@ARG_B@", &format!("{:?}", b.as_bytes())),
    ))
}

fn prove(
    protocol: u32,
    source: &str,
    wasm: &[u8],
    model: &str,
    semantics: &str,
    bridge: &str,
    supplied: Option<&str>,
) -> Result<String> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    // One replayable file, without project imports or proof companions.
    let model_hash = hex_hash(&digest(model.as_bytes()));
    let model = model
        .strip_prefix("import SoroHost\n")
        .ok_or("unexpected shared model header")?;
    let semantics = semantics
        .trim_start_matches("import Std\n")
        .replacen(
            "import WasmDecode\n",
            include_str!("../../../lean/WasmDecode.lean").trim_start_matches("import Std\n"),
            1,
        )
        .replacen(
            "import WasmTarget\n",
            &format!("def WasmTarget.protocol : UInt8 := {protocol}\n"),
            1,
        );
    let proof = format!(
        "-- Soro translation: protocol {protocol}\n-- source-sha256: {}\n-- shared-model-sha256: {model_hash}\n-- wasm-sha256: {}\nimport Lean\n{}\n{semantics}\n{model}\n{bridge}",
        hex_hash(&digest(source.as_bytes())),
        hex_hash(&digest(wasm)),
        crate::lean_host()
    );
    // Lean files can execute commands. Only the locally reconstructed
    // certificate is ever sent to Lean, after exact comparison.
    if supplied.is_some_and(|s| s != proof) {
        return Err("certificate does not match source, WASM or checker revision".into());
    }
    let mut lean = Command::new("lean")
        .args(["-DwarningAsError=true", "--stdin"])
        .stdin(Stdio::piped())
        .spawn()
        .map_err(err)?;
    let input = lean.stdin.take().unwrap().write_all(proof.as_bytes());
    let status = lean.wait().map_err(err)?;
    input.map_err(err)?;
    if !status.success() {
        return Err("WASM preservation proof failed".into());
    }
    Ok(proof)
}

pub(super) fn certificate(
    ir: &crate::ir::Typed,
    protocol: u32,
    wasm: &[u8],
    source: &str,
    supplied: Option<&str>,
) -> Result<Option<String>> {
    // The original raw-byte interpreter is specific to protocol 30.
    // On 28 use the general expression derivation for those two programs.
    let template = match protocol {
        30 => validate(source, wasm)?,
        28 => None,
        _ => return Err("unsupported translation protocol".into()),
    };
    let combined;
    if protocol == 30 && views::covers(ir) {
        let model = crate::lean::shared(ir).map_err(err)?;
        let bridge = views::bridge(ir, wasm, &model)?;
        return prove(
            protocol,
            source,
            wasm,
            &model,
            &views::semantics(ir),
            &bridge,
            supplied,
        )
        .map(Some);
    }
    let (semantics, bridge) = if let Some(op) = template {
        let bridge = include_str!("../../../lean/CalcCertificate.lean.in")
            .replace("@OP@", op)
            .replace("@BYTES@", &format!("{wasm:?}"));
        (include_str!("../../../lean/WasmCalc.lean"), bridge)
    } else if let Some((kind, bridge)) = witness(ir, wasm) {
        if protocol == 28 && matches!(kind, Machine::Wide | Machine::Data | Machine::Memory) {
            return Ok(None);
        }
        let expr = include_str!("../../../lean/WasmExpr.lean");
        let machine = match kind {
            Machine::Memory => include_str!("../../../lean/WasmMemory.lean"),
            Machine::Signed => include_str!("../../../lean/WasmSigned.lean"),
            Machine::Wide => include_str!("../../../lean/WasmWide.lean"),
            Machine::Data => include_str!("../../../lean/WasmData.lean"),
            _ => include_str!("../../../lean/WasmControl.lean"),
        };
        let source_semantics = if matches!(kind, Machine::Expression | Machine::Loop) {
            include_str!("../../../lean/CheckedCalls.lean").trim_start_matches("import WasmExpr\n")
        } else {
            ""
        };
        let execution = if matches!(kind, Machine::Memory) {
            include_str!("../../../lean/WasmMemoryCall.lean")
                .trim_start_matches("import WasmMemory\n")
        } else if matches!(kind, Machine::Expression | Machine::Loop) {
            include_str!("../../../lean/WasmExecute.lean")
                .trim_start_matches("import WasmControl\n")
        } else {
            ""
        };
        let extension = if matches!(kind, Machine::Memory) {
            include_str!("../../../lean/WasmAuthorization.lean")
                .trim_start_matches("import WasmMemoryCall\n")
                .to_owned()
        } else if matches!(kind, Machine::Loop) {
            format!(
                "{}\n{}",
                include_str!("../../../lean/WasmLoop.lean")
                    .trim_start_matches("import WasmControl\n"),
                include_str!("../../../lean/WasmRepeatExecute.lean")
                    .trim_start_matches("import WasmLoop\nimport WasmExecute\n")
            )
        } else {
            String::new()
        };
        combined = format!(
            "{expr}\n{}\n{source_semantics}\n{execution}\n{extension}",
            machine.trim_start_matches("import WasmExpr\n")
        );
        (combined.as_str(), bridge)
    } else if protocol == 30
        && let Some(bridge) = settlement::witness(&ir.contract, wasm)
    {
        combined = format!(
            "{}\n{}\n{}\n{}",
            include_str!("../../../lean/WasmExpr.lean"),
            include_str!("../../../lean/WasmHost.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmWide.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmSettlement.lean")
                .trim_start_matches("import WasmHost\nimport WasmWide\n")
        );
        (combined.as_str(), bridge)
    } else if protocol == 30
        && let Some(bridge) = key_fold::witness(&ir.contract, wasm)
            .or_else(|| delegates::witness(&ir.contract, wasm))
            .or_else(|| delegates::signers(&ir.contract, wasm))
    {
        combined = format!(
            "{}\n{}\n{}\n{}\n{}\n{}",
            include_str!("../../../lean/WasmExpr.lean"),
            include_str!("../../../lean/WasmHost.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmKeyFold.lean").trim_start_matches("import WasmHost\n"),
            include_str!("../../../lean/WasmDelegates.lean")
                .trim_start_matches("import WasmKeyFold\n"),
            include_str!("../../../lean/WasmMemory.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmSigners.lean")
                .trim_start_matches("import WasmDelegates\nimport WasmMemory\n")
        );
        (
            combined.as_str(),
            bridge.replace("@WALK@", include_str!("../../../lean/EffectWalk.lean.in")),
        )
    } else if protocol == 30
        && let Some(bridge) = record::indexed(&ir.contract, wasm)
    {
        combined = format!(
            "{}\n{}\n{}",
            include_str!("../../../lean/WasmExpr.lean"),
            include_str!("../../../lean/WasmHost.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmEnumRecord.lean")
                .trim_start_matches("import WasmHost\n")
        );
        (combined.as_str(), bridge)
    } else if protocol == 30
        && let Some(bridge) =
            effects::witness(&ir.contract, wasm).or_else(|| record::witness(&ir.contract, wasm))
    {
        combined = format!(
            "{}\n{}\n{}\n{}\n{}",
            include_str!("../../../lean/WasmExpr.lean"),
            include_str!("../../../lean/WasmHost.lean").trim_start_matches("import WasmExpr\n"),
            include_str!("../../../lean/WasmHostSound.lean")
                .trim_start_matches("import WasmHost\n"),
            include_str!("../../../lean/WasmGuards.lean").trim_start_matches("import WasmHost\n"),
            include_str!("../../../lean/WasmRecord.lean").trim_start_matches("import WasmHost\n")
        );
        (combined.as_str(), bridge)
    } else {
        return Ok(None);
    };
    upload(protocol, wasm)?;
    let model = crate::lean::shared(ir).map_err(err)?;
    let bridge = bridge.replace(
        "@ARITHMETIC@",
        include_str!("../../../lean/ArithmeticBridge.lean.in"),
    );
    prove(protocol, source, wasm, &model, semantics, &bridge, supplied).map(Some)
}

pub(super) fn upload(protocol: u32, wasm: &[u8]) -> Result<()> {
    // WASM validation alone does not resolve imports. Instantiate through
    // the pinned Soroban upload path, including imports never called.
    use soroban_env_host::{Env as _, EnvBase as _};
    // The pinned host runs ledger 30. The supported protocol-28 subset
    // has an empty import environment; reject even unused imports there.
    if protocol == 28 {
        for section in Parser::new(0).parse_all(wasm) {
            if let Payload::ImportSection(imports) = section.map_err(err)?
                && imports.count() != 0
            {
                return Err("protocol 28 translation requires an import-free module".into());
            }
        }
    }
    let host = super::fresh()?;
    host.with_mut_ledger_info(|info| info.protocol_version = 30)
        .map_err(err)?;
    host.upload_wasm(host.bytes_new_from_slice(wasm).map_err(err)?)
        .map_err(|e| format!("Soroban protocol {protocol} upload rejected: {e:?}"))?;
    Ok(())
}

fn accepts(source: &str, wasm: &[u8]) -> bool {
    let op = match source {
        ADD => 0x7c,
        SUB => 0x7d,
        _ => return false,
    };
    if Validator::new().validate_all(wasm).is_err() {
        return false;
    }
    // Exactly two i64 parameters and one result, no capabilities, one export.
    let mut prefix = b"\0asm\x01\0\0\0\x01\x07\x01\x60\x02\x7e\x7e\x01\x7e\x02\x01\x00\x03\x02\x01\x00\x07\x08\x01\x04calc\x00\x00".to_vec();
    let mut body = vec![1, 1, 0x7e]; // one i64 temporary, local 2
    for arg in [0, 1] {
        // local.get; i32.wrap_i64; i32.const 4; i32.ne; if; unreachable; end
        body.extend([0x20, arg, 0xa7, 0x41, 4, 0x47, 0x04, 0x40, 0, 0x0b]);
    }
    for arg in [0, 1] {
        body.extend([0x20, arg, 0x42, 32, 0x88]); // logical right shift by 32
    }
    // add/sub; local.tee 2; i64.const 4294967295; gt_u; trap on overflow
    body.extend([
        op, 0x22, 2, 0x42, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x56, 4, 0x40, 0, 0x0b,
    ]);
    // local.get 2; shift left; bitwise OR with type tag; end
    body.extend([0x20, 2, 0x42, 32, 0x86, 0x42, 4, 0x84, 0x0b]);
    prefix.extend([10, body.len() as u8 + 2, 1, body.len() as u8]);
    prefix.extend(body);
    if !wasm.starts_with(&prefix) {
        return false;
    }
    let mut custom = 0;
    for payload in Parser::new(0).parse_all(wasm) {
        let Ok(payload) = payload else { return false };
        match payload {
            Payload::CustomSection(section) => {
                custom += 1;
                match (custom, section.name()) {
                    (1, "contractenvmetav0") if section.data() == meta::XDR => (),
                    (2, "contractspecv0") => {
                        let Ok(ScSpecEntry::FunctionV0(f)) =
                            ScSpecEntry::from_xdr(section.data(), Limits::none())
                        else {
                            return false;
                        };
                        if !f.doc.is_empty()
                            || f.name.0.as_slice() != b"calc"
                            || f.outputs.as_slice() != [ScSpecTypeDef::U32]
                            || f.inputs.len() != 2
                            || f.inputs.iter().zip([b"a", b"b"]).any(|(p, name)| {
                                !p.doc.is_empty()
                                    || p.name.as_slice() != name
                                    || p.type_ != ScSpecTypeDef::U32
                            })
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
            Payload::Version { .. }
            | Payload::TypeSection(_)
            | Payload::ImportSection(_)
            | Payload::FunctionSection(_)
            | Payload::ExportSection(_)
            | Payload::CodeSectionStart { .. }
            | Payload::CodeSectionEntry(_)
            | Payload::End(_) => (),
            _ => return false,
        }
    }
    custom == 2
}

#[test]
fn translation() {
    for src in [ADD, SUB] {
        let mut wasm = crate::compile(src).unwrap();
        assert!(accepts(src, &wasm), "{wasm:02x?}");
        assert!(!accepts(if src == ADD { SUB } else { ADD }, &wasm));
        for i in 0..wasm.len() {
            for bit in 0..8 {
                wasm[i] ^= 1 << bit;
                assert!(!accepts(src, &wasm), "byte {i} bit {bit}");
                wasm[i] ^= 1 << bit;
            }
        }
    }
}
