//! Source-derived interface checks, independent of instruction lowering.
use super::{Json, Result, Source, digest, err, hex_hash, json, translation};
use crate::backend::spec;
use soroban_env_common::meta;
use wasm_encoder::{CustomSection, Section};
use wasmparser::{ExternalKind, Parser, Payload, ValType, Validator};

/// Validate and upload the supplied protocol-30 module. Bind its complete
/// custom sections and function directory to checked IR. This deliberately
/// says nothing about the implementation of an exported function.
pub fn check_interface(source: &Source<'_>, wasm: &[u8]) -> Result<Json> {
    source.process(|ir| checked(ir, wasm).map_err(|e| (0, e)))
}

pub(super) fn checked(ir: &crate::ir::Typed, wasm: &[u8]) -> Result<Json> {
    Validator::new().validate_all(wasm).map_err(err)?;
    let mut types = Vec::new();
    let mut imports = 0;
    let mut locals = Vec::new();
    let mut exports = Vec::new();
    let mut memory = false;
    let needs_arena = !ir.contract.local_records.is_empty();
    let mut arena = false;
    let mut custom = 0;
    let mut boundary = 8;
    for section in Parser::new(0).parse_all(wasm) {
        let section = section.map_err(err)?;
        if let Some((id, range)) = section.as_section()
            && id != 0
        {
            boundary = range.end as usize;
        }
        match section {
            Payload::TypeSection(ts) => {
                for t in ts.into_iter_err_on_gc_types() {
                    let t = t.map_err(err)?;
                    if t.results() != [ValType::I64]
                        || t.params().iter().any(|v| *v != ValType::I64)
                    {
                        return Err("expected a Soroban function signature".into());
                    }
                    types.push(t.params().len());
                }
            }
            Payload::ImportSection(is) => {
                for import in is.into_imports() {
                    if !matches!(import.map_err(err)?.ty, wasmparser::TypeRef::Func(_)) {
                        return Err("expected only function imports".into());
                    }
                    imports += 1;
                }
            }
            Payload::FunctionSection(fs) => {
                for id in fs {
                    locals.push(types[id.map_err(err)? as usize]);
                }
            }
            Payload::MemorySection(ms) if ms.count() == 1 => memory = true,
            Payload::GlobalSection(gs) if needs_arena && memory && gs.count() == 1 => {
                // Local records use one private, mutable i32 arena pointer.
                let global = gs.into_iter().next().unwrap().map_err(err)?;
                let mut init = global.init_expr.get_operators_reader();
                if global.ty.content_type != ValType::I32
                    || !global.ty.mutable
                    || global.ty.shared
                    || !matches!(init.read().map_err(err)?, wasmparser::Operator::I32Const { value } if value >= 0 && value % 8 == 0)
                    || !matches!(init.read().map_err(err)?, wasmparser::Operator::End)
                {
                    return Err("invalid local record arena global".into());
                }
                arena = true;
            }
            Payload::ExportSection(es) => {
                for export in es {
                    let e = export.map_err(err)?;
                    exports.push((e.name, e.kind, e.index as usize));
                }
            }
            Payload::CustomSection(_) => custom += 1,
            Payload::Version { .. }
            | Payload::CodeSectionStart { .. }
            | Payload::CodeSectionEntry(_)
            | Payload::DataSection(_)
            | Payload::End(_) => {}
            _ => return Err("unexpected module section".into()),
        }
    }
    if needs_arena && !arena {
        return Err("missing local record arena global".into());
    }
    let c = &ir.contract;
    let mut abi = spec::definitions(c).map_err(err)?;
    let mut expected = Vec::new();
    let mut public = Vec::new();
    for (i, f) in c.functions.iter().enumerate() {
        if locals.get(i) != Some(&f.params.len()) {
            return Err(format!("wrong function arity for {}", f.name));
        }
        if f.public {
            expected.push((f.name.as_str(), ExternalKind::Func, imports + i));
            public.push((&f.name, i, f.params.len()));
            abi.extend(spec::function(c, f).map_err(err)?);
        }
    }
    if memory {
        expected.push(("memory", ExternalKind::Memory, 0));
    }
    if exports != expected {
        return Err("export directory differs from checked IR".into());
    }
    let mut metadata = Vec::new();
    for (name, data) in [
        (meta::ENV_META_V0_SECTION_NAME, meta::XDR.as_slice()),
        ("contractspecv0", abi.as_slice()),
    ] {
        CustomSection {
            name: name.into(),
            data: data.into(),
        }
        .append_to(&mut metadata);
    }
    // Anchor at a parsed section boundary, never a suffix inside XDR.
    if custom != 2 || wasm.get(boundary..) != Some(metadata.as_slice()) {
        return Err("custom sections differ from checked IR".into());
    }
    translation::upload(30, wasm)?;
    Ok(
        json!({"protocol":30, "sha256":hex_hash(&digest(wasm)), "metadata":metadata,
            "exports":public, "arities":c.functions.iter().map(|f| f.params.len()).collect::<Vec<_>>() }),
    )
}
