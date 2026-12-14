//! Fail-closed translation checker for a two-program source grammar.
//! The template screen is independent of the compiler. The Lean certificate
//! additionally checks the generated model against the serialized bytes.
use super::{Result, Source, err};
use soroban_env_common::{
    meta,
    xdr::{Limits, ReadXdr, ScSpecEntry, ScSpecTypeDef},
};
use wasmparser::{Parser, Payload, Validator};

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

pub(super) fn prove(source: &Source<'_>, op: &str, wasm: &[u8]) -> Result<String> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    // One replayable file, without project imports or proof companions.
    let model = source.emit_shared_lean()?;
    let model = model
        .strip_prefix("import SoroHost\n")
        .ok_or("unexpected shared model header")?;
    let bridge = include_str!("../../../lean/CalcCertificate.lean.in")
        .replace("@OP@", op)
        .replace("@BYTES@", &format!("{wasm:?}"));
    let semantics = include_str!("../../../lean/WasmCalc.lean").trim_start_matches("import Std\n");
    let proof = format!(
        "import Lean\n{}\n{semantics}\n{model}\n{bridge}",
        crate::lean_host()
    );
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
