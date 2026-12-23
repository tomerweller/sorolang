//! Fail-closed translation checker for a two-program source grammar.
//! Independent of Soro's parser, IR, emitter and wasm-encoder.
use soroban_env_common::{
    meta,
    xdr::{Limits, ReadXdr, ScSpecEntry, ScSpecTypeDef},
};
use wasmparser::{Parser, Payload, Validator};

const ADD: &str = "contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a + b } }";
const SUB: &str = "contract Arithmetic { pub fn calc(a: u32, b: u32) -> u32 { return a - b } }";

pub(super) fn validate(source: &str, wasm: &[u8]) -> Option<bool> {
    let source = source.trim();
    matches!(source, ADD | SUB).then(|| accepts(source, wasm))
}

fn accepts(source: &str, wasm: &[u8]) -> bool {
    // Addition wrapped if the result is below the left operand, subtraction
    // if it is above: i64.lt_u or i64.gt_u.
    let (op, wrapped) = match source {
        ADD => (0x7c, 0x54),
        SUB => (0x7d, 0x56),
        _ => return false,
    };
    if Validator::new().validate_all(wasm).is_err() {
        return false;
    }
    // Exactly two i64 parameters and one result, no capabilities, one export.
    let mut prefix = b"\0asm\x01\0\0\0\x01\x07\x01\x60\x02\x7e\x7e\x01\x7e\x02\x01\x00\x03\x02\x01\x00\x07\x08\x01\x04calc\x00\x00".to_vec();
    let mut body = vec![0, 0x02, 0x40]; // no locals; every trap leaves this block
    for arg in [0, 1] {
        // local.get; i32.wrap_i64; i32.const 4; i32.ne; br_if 0
        body.extend([0x20, arg, 0xa7, 0x41, 4, 0x47, 0x0d, 0]);
    }
    // A u32 Val is n * 2^32 + 4. Clear the right tag, so the left one survives:
    // local.get 0; local.get 1; i64.const 4; i64.xor; add/sub; local.tee 1
    body.extend([0x20, 0, 0x20, 1, 0x42, 4, 0x85, op, 0x22, 1]);
    // local.get 0; lt_u/gt_u; br_if 0; local.get 1; return; end; unreachable; end
    body.extend([0x20, 0, wrapped, 0x0d, 0, 0x20, 1, 0x0f, 0x0b, 0, 0x0b]);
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
