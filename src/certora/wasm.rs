//! Decode, relocate and check preservation of release code and memory.
use super::{RULE_DATA_BASE, RULE_SCRATCH};
use std::collections::BTreeMap;
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, CustomSection, DataSection, EntityType, ExportKind,
    ExportSection, Function, FunctionSection, GlobalSection, GlobalType, Instruction as I, MemArg,
    MemArgTarget, MemorySection, MemoryType, Module, TypeSection, ValType,
};
use wasmparser::{ExternalKind, Operator, Parser, Payload, Validator};

type WasmBody = (Vec<(u32, ValType)>, Vec<Operator<'static>>);

pub(super) struct ParsedModule {
    pub(super) types: Vec<(Vec<ValType>, Vec<ValType>)>,
    pub(super) imports: Vec<(String, String, u32)>,
    func_types: Vec<u32>,
    memories: Vec<(u64, Option<u64>)>,
    globals: Vec<(ValType, bool, i32)>,
    pub(super) exports: Vec<(String, ExternalKind, u32)>,
    bodies: Vec<WasmBody>,
    data: Vec<(u32, i32, Vec<u8>)>,
    custom: Vec<(String, Vec<u8>)>,
}

fn convert_valtype(ty: wasmparser::ValType) -> std::result::Result<ValType, String> {
    match ty {
        wasmparser::ValType::I32 => Ok(ValType::I32),
        wasmparser::ValType::I64 => Ok(ValType::I64),
        wasmparser::ValType::F32 => Ok(ValType::F32),
        wasmparser::ValType::F64 => Ok(ValType::F64),
        other => Err(format!(
            "unsupported WASM valtype in release module: {other:?}"
        )),
    }
}

pub(super) fn parse_module(bytes: &[u8]) -> std::result::Result<ParsedModule, String> {
    let mut parsed = ParsedModule {
        types: vec![],
        imports: vec![],
        func_types: vec![],
        memories: vec![],
        globals: vec![],
        exports: vec![],
        bodies: vec![],
        data: vec![],
        custom: vec![],
    };
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::TypeSection(reader) => {
                for group in reader {
                    for ty in group.map_err(|e| e.to_string())?.into_types() {
                        match ty.composite_type.inner {
                            wasmparser::CompositeInnerType::Func(func) => {
                                let params = func
                                    .params()
                                    .iter()
                                    .copied()
                                    .map(convert_valtype)
                                    .collect::<std::result::Result<Vec<_>, _>>()?;
                                let results = func
                                    .results()
                                    .iter()
                                    .copied()
                                    .map(convert_valtype)
                                    .collect::<std::result::Result<Vec<_>, _>>()?;
                                parsed.types.push((params, results));
                            }
                            other => {
                                return Err(format!("unsupported composite type: {other:?}"));
                            }
                        }
                    }
                }
            }
            Payload::ImportSection(reader) => {
                for import in reader.into_imports() {
                    let import = import.map_err(|e| e.to_string())?;
                    match import.ty {
                        wasmparser::TypeRef::Func(idx) => {
                            parsed
                                .imports
                                .push((import.module.into(), import.name.into(), idx));
                        }
                        other => return Err(format!("unsupported import kind: {other:?}")),
                    }
                }
            }
            Payload::FunctionSection(reader) => {
                for idx in reader {
                    parsed.func_types.push(idx.map_err(|e| e.to_string())?);
                }
            }
            Payload::MemorySection(reader) => {
                for mem in reader {
                    let mem = mem.map_err(|e| e.to_string())?;
                    parsed.memories.push((mem.initial, mem.maximum));
                }
            }
            Payload::GlobalSection(reader) => {
                for g in reader {
                    let g = g.map_err(|e| e.to_string())?;
                    let ty = convert_valtype(g.ty.content_type)?;
                    let mut init = g.init_expr.get_operators_reader();
                    let val = match init.read().map_err(|e| e.to_string())? {
                        Operator::I32Const { value } => value,
                        other => return Err(format!("unsupported global init: {other:?}")),
                    };
                    parsed.globals.push((ty, g.ty.mutable, val));
                }
            }
            Payload::ExportSection(reader) => {
                for exp in reader {
                    let exp = exp.map_err(|e| e.to_string())?;
                    parsed.exports.push((exp.name.into(), exp.kind, exp.index));
                }
            }
            Payload::CodeSectionEntry(body) => {
                let mut locals = vec![];
                for local in body.get_locals_reader().map_err(|e| e.to_string())? {
                    let (count, ty) = local.map_err(|e| e.to_string())?;
                    locals.push((count, convert_valtype(ty)?));
                }
                let mut ops = vec![];
                for op in body.get_operators_reader().map_err(|e| e.to_string())? {
                    let op = op.map_err(|e| e.to_string())?;
                    // Soro emits no branch tables or references; assert none sneak in.
                    ops.push(clone_static_op(&op)?);
                }
                parsed.bodies.push((locals, ops));
            }
            Payload::DataSection(reader) => {
                for seg in reader {
                    let seg = seg.map_err(|e| e.to_string())?;
                    match seg.kind {
                        wasmparser::DataKind::Active {
                            memory_index,
                            offset_expr,
                        } => {
                            let mut ops = offset_expr.get_operators_reader();
                            let off = match ops.read().map_err(|e| e.to_string())? {
                                Operator::I32Const { value } => value,
                                other => return Err(format!("unsupported data offset: {other:?}")),
                            };
                            parsed.data.push((memory_index, off, seg.data.to_vec()));
                        }
                        wasmparser::DataKind::Passive => {
                            return Err("passive data segments are unsupported".into());
                        }
                    }
                }
            }
            Payload::CustomSection(sec) => {
                parsed.custom.push((sec.name().into(), sec.data().to_vec()));
            }
            Payload::Version { .. } | Payload::CodeSectionStart { .. } | Payload::End(_) => {}
            other => return Err(format!("unsupported WASM section: {other:?}")),
        }
    }
    Ok(parsed)
}

fn clone_static_op(op: &Operator<'_>) -> std::result::Result<Operator<'static>, String> {
    macro_rules! copy_ops {
        ($($pat:pat => $out:expr),* $(,)?) => {
            match *op {
                $($pat => Ok($out),)*
                ref other => Err(format!("unsupported WASM operator during instrumentation: {other:?}")),
            }
        };
    }
    copy_ops! {
        Operator::Unreachable => Operator::Unreachable,
        Operator::Nop => Operator::Nop,
        Operator::Block { blockty } => Operator::Block { blockty },
        Operator::Loop { blockty } => Operator::Loop { blockty },
        Operator::If { blockty } => Operator::If { blockty },
        Operator::Else => Operator::Else,
        Operator::End => Operator::End,
        Operator::Br { relative_depth } => Operator::Br { relative_depth },
        Operator::BrIf { relative_depth } => Operator::BrIf { relative_depth },
        Operator::Return => Operator::Return,
        Operator::Call { function_index } => Operator::Call { function_index },
        Operator::Drop => Operator::Drop,
        Operator::Select => Operator::Select,
        Operator::LocalGet { local_index } => Operator::LocalGet { local_index },
        Operator::LocalSet { local_index } => Operator::LocalSet { local_index },
        Operator::LocalTee { local_index } => Operator::LocalTee { local_index },
        Operator::GlobalGet { global_index } => Operator::GlobalGet { global_index },
        Operator::GlobalSet { global_index } => Operator::GlobalSet { global_index },
        Operator::I32Load { memarg } => Operator::I32Load { memarg },
        Operator::I64Load { memarg } => Operator::I64Load { memarg },
        Operator::I32Load8U { memarg } => Operator::I32Load8U { memarg },
        Operator::I32Load8S { memarg } => Operator::I32Load8S { memarg },
        Operator::I32Load16U { memarg } => Operator::I32Load16U { memarg },
        Operator::I32Load16S { memarg } => Operator::I32Load16S { memarg },
        Operator::I64Load8U { memarg } => Operator::I64Load8U { memarg },
        Operator::I64Load8S { memarg } => Operator::I64Load8S { memarg },
        Operator::I64Load16U { memarg } => Operator::I64Load16U { memarg },
        Operator::I64Load16S { memarg } => Operator::I64Load16S { memarg },
        Operator::I64Load32U { memarg } => Operator::I64Load32U { memarg },
        Operator::I64Load32S { memarg } => Operator::I64Load32S { memarg },
        Operator::I32Store { memarg } => Operator::I32Store { memarg },
        Operator::I64Store { memarg } => Operator::I64Store { memarg },
        Operator::I32Store8 { memarg } => Operator::I32Store8 { memarg },
        Operator::I32Store16 { memarg } => Operator::I32Store16 { memarg },
        Operator::I64Store8 { memarg } => Operator::I64Store8 { memarg },
        Operator::I64Store16 { memarg } => Operator::I64Store16 { memarg },
        Operator::I64Store32 { memarg } => Operator::I64Store32 { memarg },
        Operator::MemorySize { mem } => Operator::MemorySize { mem },
        Operator::MemoryGrow { mem } => Operator::MemoryGrow { mem },
        Operator::MemoryCopy { dst_mem, src_mem } => Operator::MemoryCopy { dst_mem, src_mem },
        Operator::MemoryFill { mem } => Operator::MemoryFill { mem },
        Operator::I32Const { value } => Operator::I32Const { value },
        Operator::I64Const { value } => Operator::I64Const { value },
        Operator::I32Eqz => Operator::I32Eqz,
        Operator::I32Eq => Operator::I32Eq,
        Operator::I32Ne => Operator::I32Ne,
        Operator::I32LtS => Operator::I32LtS,
        Operator::I32LtU => Operator::I32LtU,
        Operator::I32GtS => Operator::I32GtS,
        Operator::I32GtU => Operator::I32GtU,
        Operator::I32LeS => Operator::I32LeS,
        Operator::I32LeU => Operator::I32LeU,
        Operator::I32GeS => Operator::I32GeS,
        Operator::I32GeU => Operator::I32GeU,
        Operator::I64Eqz => Operator::I64Eqz,
        Operator::I64Eq => Operator::I64Eq,
        Operator::I64Ne => Operator::I64Ne,
        Operator::I64LtS => Operator::I64LtS,
        Operator::I64LtU => Operator::I64LtU,
        Operator::I64GtS => Operator::I64GtS,
        Operator::I64GtU => Operator::I64GtU,
        Operator::I64LeS => Operator::I64LeS,
        Operator::I64LeU => Operator::I64LeU,
        Operator::I64GeS => Operator::I64GeS,
        Operator::I64GeU => Operator::I64GeU,
        Operator::I32Clz => Operator::I32Clz,
        Operator::I32Ctz => Operator::I32Ctz,
        Operator::I32Popcnt => Operator::I32Popcnt,
        Operator::I32Add => Operator::I32Add,
        Operator::I32Sub => Operator::I32Sub,
        Operator::I32Mul => Operator::I32Mul,
        Operator::I32DivS => Operator::I32DivS,
        Operator::I32DivU => Operator::I32DivU,
        Operator::I32RemS => Operator::I32RemS,
        Operator::I32RemU => Operator::I32RemU,
        Operator::I32And => Operator::I32And,
        Operator::I32Or => Operator::I32Or,
        Operator::I32Xor => Operator::I32Xor,
        Operator::I32Shl => Operator::I32Shl,
        Operator::I32ShrS => Operator::I32ShrS,
        Operator::I32ShrU => Operator::I32ShrU,
        Operator::I32Rotl => Operator::I32Rotl,
        Operator::I32Rotr => Operator::I32Rotr,
        Operator::I64Clz => Operator::I64Clz,
        Operator::I64Ctz => Operator::I64Ctz,
        Operator::I64Popcnt => Operator::I64Popcnt,
        Operator::I64Add => Operator::I64Add,
        Operator::I64Sub => Operator::I64Sub,
        Operator::I64Mul => Operator::I64Mul,
        Operator::I64DivS => Operator::I64DivS,
        Operator::I64DivU => Operator::I64DivU,
        Operator::I64RemS => Operator::I64RemS,
        Operator::I64RemU => Operator::I64RemU,
        Operator::I64And => Operator::I64And,
        Operator::I64Or => Operator::I64Or,
        Operator::I64Xor => Operator::I64Xor,
        Operator::I64Shl => Operator::I64Shl,
        Operator::I64ShrS => Operator::I64ShrS,
        Operator::I64ShrU => Operator::I64ShrU,
        Operator::I64Rotl => Operator::I64Rotl,
        Operator::I64Rotr => Operator::I64Rotr,
        Operator::I32WrapI64 => Operator::I32WrapI64,
        Operator::I64ExtendI32S => Operator::I64ExtendI32S,
        Operator::I64ExtendI32U => Operator::I64ExtendI32U,
    }
}

fn memarg(m: wasmparser::MemArg) -> std::result::Result<MemArg, String> {
    let target = match m.target {
        wasmparser::MemArgTarget::Memory(i) => MemArgTarget::Memory(i),
        other => return Err(format!("unsupported memarg target: {other:?}")),
    };
    Ok(MemArg {
        offset: m.offset,
        align: m.align as u32,
        target,
        ordering: None,
    })
}

fn block_type(bt: wasmparser::BlockType) -> std::result::Result<BlockType, String> {
    match bt {
        wasmparser::BlockType::Empty => Ok(BlockType::Empty),
        wasmparser::BlockType::Type(ty) => Ok(BlockType::Result(convert_valtype(ty)?)),
        wasmparser::BlockType::FuncType(i) => Ok(BlockType::FunctionType(i)),
    }
}

fn encode_op(
    op: &Operator<'static>,
    orig_imports: u32,
    shift: u32,
) -> std::result::Result<I<'static>, String> {
    Ok(match *op {
        Operator::Unreachable => I::Unreachable,
        Operator::Nop => I::Nop,
        Operator::Block { blockty } => I::Block(block_type(blockty)?),
        Operator::Loop { blockty } => I::Loop(block_type(blockty)?),
        Operator::If { blockty } => I::If(block_type(blockty)?),
        Operator::Else => I::Else,
        Operator::End => I::End,
        Operator::Br { relative_depth } => I::Br(relative_depth),
        Operator::BrIf { relative_depth } => I::BrIf(relative_depth),
        Operator::Return => I::Return,
        Operator::Call { function_index } => {
            let idx = if function_index < orig_imports {
                function_index
            } else {
                function_index + shift
            };
            I::Call(idx)
        }
        Operator::Drop => I::Drop,
        Operator::Select => I::Select,
        Operator::LocalGet { local_index } => I::LocalGet(local_index),
        Operator::LocalSet { local_index } => I::LocalSet(local_index),
        Operator::LocalTee { local_index } => I::LocalTee(local_index),
        Operator::GlobalGet { global_index } => I::GlobalGet(global_index),
        Operator::GlobalSet { global_index } => I::GlobalSet(global_index),
        Operator::I32Load { memarg: m } => I::I32Load(memarg(m)?),
        Operator::I64Load { memarg: m } => I::I64Load(memarg(m)?),
        Operator::I32Load8U { memarg: m } => I::I32Load8U(memarg(m)?),
        Operator::I32Load8S { memarg: m } => I::I32Load8S(memarg(m)?),
        Operator::I32Load16U { memarg: m } => I::I32Load16U(memarg(m)?),
        Operator::I32Load16S { memarg: m } => I::I32Load16S(memarg(m)?),
        Operator::I64Load8U { memarg: m } => I::I64Load8U(memarg(m)?),
        Operator::I64Load8S { memarg: m } => I::I64Load8S(memarg(m)?),
        Operator::I64Load16U { memarg: m } => I::I64Load16U(memarg(m)?),
        Operator::I64Load16S { memarg: m } => I::I64Load16S(memarg(m)?),
        Operator::I64Load32U { memarg: m } => I::I64Load32U(memarg(m)?),
        Operator::I64Load32S { memarg: m } => I::I64Load32S(memarg(m)?),
        Operator::I32Store { memarg: m } => I::I32Store(memarg(m)?),
        Operator::I64Store { memarg: m } => I::I64Store(memarg(m)?),
        Operator::I32Store8 { memarg: m } => I::I32Store8(memarg(m)?),
        Operator::I32Store16 { memarg: m } => I::I32Store16(memarg(m)?),
        Operator::I64Store8 { memarg: m } => I::I64Store8(memarg(m)?),
        Operator::I64Store16 { memarg: m } => I::I64Store16(memarg(m)?),
        Operator::I64Store32 { memarg: m } => I::I64Store32(memarg(m)?),
        Operator::MemorySize { mem } => I::MemorySize(mem),
        Operator::MemoryGrow { mem } => I::MemoryGrow(mem),
        Operator::MemoryCopy { dst_mem, src_mem } => I::MemoryCopy { dst_mem, src_mem },
        Operator::MemoryFill { mem } => I::MemoryFill(mem),
        Operator::I32Const { value } => I::I32Const(value),
        Operator::I64Const { value } => I::I64Const(value),
        Operator::I32Eqz => I::I32Eqz,
        Operator::I32Eq => I::I32Eq,
        Operator::I32Ne => I::I32Ne,
        Operator::I32LtS => I::I32LtS,
        Operator::I32LtU => I::I32LtU,
        Operator::I32GtS => I::I32GtS,
        Operator::I32GtU => I::I32GtU,
        Operator::I32LeS => I::I32LeS,
        Operator::I32LeU => I::I32LeU,
        Operator::I32GeS => I::I32GeS,
        Operator::I32GeU => I::I32GeU,
        Operator::I64Eqz => I::I64Eqz,
        Operator::I64Eq => I::I64Eq,
        Operator::I64Ne => I::I64Ne,
        Operator::I64LtS => I::I64LtS,
        Operator::I64LtU => I::I64LtU,
        Operator::I64GtS => I::I64GtS,
        Operator::I64GtU => I::I64GtU,
        Operator::I64LeS => I::I64LeS,
        Operator::I64LeU => I::I64LeU,
        Operator::I64GeS => I::I64GeS,
        Operator::I64GeU => I::I64GeU,
        Operator::I32Clz => I::I32Clz,
        Operator::I32Ctz => I::I32Ctz,
        Operator::I32Popcnt => I::I32Popcnt,
        Operator::I32Add => I::I32Add,
        Operator::I32Sub => I::I32Sub,
        Operator::I32Mul => I::I32Mul,
        Operator::I32DivS => I::I32DivS,
        Operator::I32DivU => I::I32DivU,
        Operator::I32RemS => I::I32RemS,
        Operator::I32RemU => I::I32RemU,
        Operator::I32And => I::I32And,
        Operator::I32Or => I::I32Or,
        Operator::I32Xor => I::I32Xor,
        Operator::I32Shl => I::I32Shl,
        Operator::I32ShrS => I::I32ShrS,
        Operator::I32ShrU => I::I32ShrU,
        Operator::I32Rotl => I::I32Rotl,
        Operator::I32Rotr => I::I32Rotr,
        Operator::I64Clz => I::I64Clz,
        Operator::I64Ctz => I::I64Ctz,
        Operator::I64Popcnt => I::I64Popcnt,
        Operator::I64Add => I::I64Add,
        Operator::I64Sub => I::I64Sub,
        Operator::I64Mul => I::I64Mul,
        Operator::I64DivS => I::I64DivS,
        Operator::I64DivU => I::I64DivU,
        Operator::I64RemS => I::I64RemS,
        Operator::I64RemU => I::I64RemU,
        Operator::I64And => I::I64And,
        Operator::I64Or => I::I64Or,
        Operator::I64Xor => I::I64Xor,
        Operator::I64Shl => I::I64Shl,
        Operator::I64ShrS => I::I64ShrS,
        Operator::I64ShrU => I::I64ShrU,
        Operator::I64Rotl => I::I64Rotl,
        Operator::I64Rotr => I::I64Rotr,
        Operator::I32WrapI64 => I::I32WrapI64,
        Operator::I64ExtendI32S => I::I64ExtendI32S,
        Operator::I64ExtendI32U => I::I64ExtendI32U,
        ref other => return Err(format!("cannot reencode operator: {other:?}")),
    })
}

/// One additional verifier or Soroban function import: module, field,
/// parameter types and result types. Reused signatures must match exactly.
pub type HarnessImport = (String, String, Vec<ValType>, Vec<ValType>);

/// An exported Sunbeam rule: name, symbolic parameter types and a complete
/// WASM function body ending with `End`. Rule exports have no return values.
pub type HarnessRule = (String, Vec<ValType>, Function);

/// Attach hand-written Sunbeam harnesses to a Soro release module. The callback
/// receives relocated public entry indices and requested imports in caller order.
/// Use this for arbitrary WASM control flow, CVT nondeterminism and trace helpers.
///
/// This API validates the resulting module and checks structural preservation.
/// The caller owns harness semantics, memory use, assumptions and witnessing.
/// It returns raw WASM, never a Soro proof verdict or a specification lock.
pub fn instrument_sunbeam(
    release: &[u8],
    imports: &[HarnessImport],
    build: impl FnOnce(&BTreeMap<String, u32>, &[u32]) -> Vec<HarnessRule>,
) -> std::result::Result<Vec<u8>, String> {
    Validator::new()
        .validate_all(release)
        .map_err(|e| e.to_string())?;
    let parsed = parse_module(release)?;
    let mut functions = BTreeMap::new();
    for (i, (module, name, ty)) in parsed.imports.iter().enumerate() {
        functions.insert(
            (module, name),
            (
                i as u32,
                &parsed.types[*ty as usize].0,
                &parsed.types[*ty as usize].1,
            ),
        );
    }
    let mut added = vec![];
    let mut ids = vec![];
    for import @ (module, name, params, results) in imports {
        let key = (module, name);
        let next = (parsed.imports.len() + added.len()) as u32;
        let (id, p, r) = functions.entry(key).or_insert_with(|| {
            added.push(import.clone());
            (next, params, results)
        });
        if *p != params || *r != results {
            return Err(format!("signature mismatch for {module}.{name}"));
        }
        ids.push(*id);
    }
    let entries = parsed
        .exports
        .iter()
        .filter_map(|(name, kind, id)| {
            if *kind != ExternalKind::Func {
                return None;
            }
            let shifted = if (*id as usize) < parsed.imports.len() {
                *id
            } else {
                *id + added.len() as u32
            };
            Some((name.clone(), shifted))
        })
        .collect();
    let rules = build(&entries, &ids);
    if rules.is_empty() {
        return Err("expected at least one Sunbeam rule".into());
    }
    assemble(&parsed, &added, rules, vec![], true)
}

pub(super) fn assemble(
    parsed: &ParsedModule,
    extra_imports: &[HarnessImport],
    rule_bodies: Vec<HarnessRule>,
    rule_data: Vec<u8>,
    needs_memory: bool,
) -> std::result::Result<Vec<u8>, String> {
    let orig_import_count = parsed.imports.len() as u32;
    let shift = extra_imports.len() as u32;
    let mut module = Module::new();
    let mut types = TypeSection::new();
    let mut type_map: BTreeMap<(Vec<ValType>, Vec<ValType>), u32> = BTreeMap::new();
    for (params, results) in &parsed.types {
        let idx = types.len();
        types.ty().function(params.clone(), results.clone());
        type_map
            .entry((params.clone(), results.clone()))
            .or_insert(idx);
    }
    let mut intern_type = |params: Vec<ValType>, results: Vec<ValType>| -> u32 {
        if let Some(&idx) = type_map.get(&(params.clone(), results.clone())) {
            return idx;
        }
        let idx = types.len();
        types.ty().function(params.clone(), results.clone());
        type_map.insert((params, results), idx);
        idx
    };

    let mut imports = wasm_encoder::ImportSection::new();
    for (m, n, ty_idx) in &parsed.imports {
        imports.import(m, n, EntityType::Function(*ty_idx));
    }
    for (m, n, params, results) in extra_imports {
        let ty_idx = intern_type(params.clone(), results.clone());
        imports.import(m, n, EntityType::Function(ty_idx));
    }

    let mut functions = FunctionSection::new();
    for &ty_idx in &parsed.func_types {
        functions.function(ty_idx);
    }
    let mut rule_export_indices = vec![];
    for (name, params, _) in &rule_bodies {
        let ty_idx = intern_type(params.clone(), vec![]);
        let wasm_fn_idx = orig_import_count + shift + functions.len();
        functions.function(ty_idx);
        rule_export_indices.push((name.clone(), wasm_fn_idx));
    }

    module.section(&types).section(&imports).section(&functions);

    let emit_added_mem = parsed.memories.is_empty() && needs_memory;
    if !parsed.memories.is_empty() || emit_added_mem {
        let mut mems = MemorySection::new();
        if emit_added_mem {
            mems.memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            });
        } else {
            for &(min, max) in &parsed.memories {
                mems.memory(MemoryType {
                    minimum: min,
                    maximum: max,
                    memory64: false,
                    shared: false,
                    page_size_log2: None,
                });
            }
        }
        module.section(&mems);
    }

    if !parsed.globals.is_empty() {
        let mut globals = GlobalSection::new();
        for &(ty, mutable, val) in &parsed.globals {
            globals.global(
                GlobalType {
                    val_type: ty,
                    mutable,
                    shared: false,
                },
                &ConstExpr::i32_const(val),
            );
        }
        module.section(&globals);
    }

    let mut exports = ExportSection::new();
    for (name, kind, idx) in &parsed.exports {
        let (ek, shifted) = match kind {
            ExternalKind::Func => (
                ExportKind::Func,
                if *idx < orig_import_count {
                    *idx
                } else {
                    *idx + shift
                },
            ),
            ExternalKind::Memory => (ExportKind::Memory, *idx),
            ExternalKind::Global => (ExportKind::Global, *idx),
            ExternalKind::Table => (ExportKind::Table, *idx),
            other => return Err(format!("unsupported export kind: {other:?}")),
        };
        exports.export(name, ek, shifted);
    }
    if emit_added_mem {
        exports.export("memory", ExportKind::Memory, 0);
    }
    for (name, idx) in &rule_export_indices {
        exports.export(name, ExportKind::Func, *idx);
    }
    module.section(&exports);

    let mut code = CodeSection::new();
    for (locals, ops) in &parsed.bodies {
        let mut body = Function::new(locals.iter().copied());
        for op in ops {
            body.instruction(&encode_op(op, orig_import_count, shift)?);
        }
        code.function(&body);
    }
    for (_, _, func) in rule_bodies {
        code.function(&func);
    }
    module.section(&code);

    if !parsed.data.is_empty() || !rule_data.is_empty() {
        let mut data = DataSection::new();
        for (mem, off, bytes) in &parsed.data {
            data.active(*mem, &ConstExpr::i32_const(*off), bytes.iter().copied());
        }
        if !rule_data.is_empty() {
            data.active(0, &ConstExpr::i32_const(RULE_DATA_BASE), rule_data);
        }
        module.section(&data);
    }

    for (name, bytes) in &parsed.custom {
        module.section(&CustomSection {
            name: name.as_str().into(),
            data: bytes.as_slice().into(),
        });
    }

    let wasm = module.finish();
    Validator::new()
        .validate_all(&wasm)
        .map_err(|e| format!("generated Certora WASM failed validation: {e}"))?;
    verify_unmodified_preservation(parsed, &wasm, orig_import_count, shift)?;

    Ok(wasm)
}

// Soroban linear-memory offsets and counts are tagged U32 values, not raw
// WASM addresses. Only direct, statically bounded buffers can be certified.
#[derive(Default)]
struct MapBuffers<'a> {
    /// Address and contents of the module's only data segment.
    data: (u64, &'a [u8]),
    descriptors: Vec<std::ops::Range<u64>>,
    writes: Vec<std::ops::Range<u64>>,
}

impl MapBuffers<'_> {
    fn write(&mut self, address: u64, width: u64) {
        self.writes.push(address..address + width);
    }

    /// Key names are read through static (address, length) pairs.
    fn keys(&mut self, name: &str, start: u64, len: u64) -> std::result::Result<(), String> {
        let unknown = || format!("cannot isolate Certora rule memory from {name} buffers");
        if len == 0 {
            return Ok(());
        }
        let (base, data) = self.data;
        let first = start.checked_sub(base).ok_or_else(unknown)? as usize;
        let descriptors = data
            .get(first..first + len as usize * 8)
            .ok_or_else(unknown)?;
        for descriptor in descriptors.chunks_exact(8) {
            let offset = u32::from_le_bytes(descriptor[..4].try_into().unwrap());
            let len = u32::from_le_bytes(descriptor[4..].try_into().unwrap());
            if u64::from(offset) + u64::from(len) > RULE_DATA_BASE as u64 {
                return Err(format!("{name} key overlaps Certora rule memory"));
            }
        }
        self.descriptors.push(start..start + len * 8);
        Ok(())
    }

    fn check(&mut self, name: &str, args: &[Option<i64>]) -> std::result::Result<(), String> {
        let unknown = || format!("cannot isolate Certora rule memory from {name} buffers");
        let u32_val = |index: usize| {
            args.get(index)
                .copied()
                .flatten()
                .filter(|word| *word as u32 == 4)
                .map(|word| (word as u64) >> 32)
                .ok_or_else(unknown)
        };
        let buffer = |start, width| {
            if u32_val(start)? + u32_val(start + 1)? * width > RULE_DATA_BASE as u64 {
                return Err(format!("{name} buffer overlaps Certora rule memory"));
            }
            Ok(())
        };
        match name {
            "bytes_new_from_linear_memory"
            | "symbol_new_from_linear_memory"
            | "string_new_from_linear_memory" => buffer(0, 1),
            "bytes_copy_from_linear_memory" => buffer(2, 1),
            "bytes_copy_to_linear_memory"
            | "string_copy_to_linear_memory"
            | "symbol_copy_to_linear_memory" => {
                buffer(2, 1)?;
                self.write(u32_val(2)?, u32_val(3)?);
                Ok(())
            }
            "vec_new_from_linear_memory" => buffer(0, 8),
            "vec_unpack_to_linear_memory" => {
                buffer(1, 8)?;
                self.write(u32_val(1)?, u32_val(2)? * 8);
                Ok(())
            }
            "sparse_map_unpack_to_linear_memory" | "map_unpack_to_linear_memory" => {
                buffer(2, 8)?;
                self.write(u32_val(2)?, u32_val(3)? * 8);
                self.keys(name, u32_val(1)?, u32_val(3)?)
            }
            "map_new_from_linear_memory" | "sparse_map_new_from_linear_memory" => {
                buffer(1, 8)?;
                self.keys(name, u32_val(0)?, u32_val(2)?)
            }
            "log_from_linear_memory" => {
                buffer(0, 1)?;
                buffer(2, 8)
            }
            _ => Err(unknown()),
        }
    }

    fn finish(self) -> Result<(), String> {
        let overlap =
            |a: &std::ops::Range<u64>, b: &std::ops::Range<u64>| a.start < b.end && b.start < a.end;
        let mutable = |d| self.writes.iter().any(|w| overlap(w, d));
        if self.descriptors.iter().any(mutable) {
            return Err("cannot isolate Certora rule memory from mutable map descriptors".into());
        }
        Ok(())
    }
}

#[test]
fn host_buffers_must_end_before_rule_memory() {
    let check_host_buffers =
        |name: &str, args: &[Option<i64>]| MapBuffers::default().check(name, args);
    let val = |n: i32| Some((i64::from(n) << 32) | 4);
    let copy = |n| {
        check_host_buffers(
            "bytes_copy_to_linear_memory",
            &[None, val(0), val(RULE_DATA_BASE - 4), n],
        )
    };
    assert!(copy(val(4)).is_ok());
    assert!(copy(val(5)).is_err());
    assert!(copy(None).is_err());
    assert!(copy(Some(5)).is_err());
    assert!(
        check_host_buffers(
            "vec_new_from_linear_memory",
            &[val(RULE_DATA_BASE - 8), val(2)]
        )
        .is_err()
    );
    assert!(
        check_host_buffers(
            "log_from_linear_memory",
            &[val(0), val(1), val(RULE_DATA_BASE), val(1)]
        )
        .is_err()
    );
    // Without static key descriptors a new map cannot be certified either.
    assert!(check_host_buffers("map_new_from_linear_memory", &[val(0), val(8), val(1)]).is_err());
    let build = |base: i32, keys: i32, vals: i32, written: u64| {
        let data = [base.to_le_bytes(), 4i32.to_le_bytes()].concat();
        let mut buffers = MapBuffers {
            data: (base as u64, &data),
            ..Default::default()
        };
        buffers.write(written, 8);
        buffers.check(
            "map_new_from_linear_memory",
            &[val(keys), val(vals), val(1)],
        )?;
        buffers.finish()
    };
    assert!(build(16, 16, 0, 0).is_ok());
    assert!(
        build(16, 16, 0, 9).is_err(),
        "a store reaches the key table"
    );
    assert!(build(16, 0, 0, 0).is_err(), "keys outside static data");
    assert!(build(16, 16, RULE_DATA_BASE - 7, 0).is_err());
    let unpack = |start: i32, dest| {
        let data = [start.to_le_bytes(), 4i32.to_le_bytes()].concat();
        let mut buffers = MapBuffers {
            data: (0, &data),
            ..Default::default()
        };
        buffers.check(
            "sparse_map_unpack_to_linear_memory",
            &[None, val(0), val(dest), val(1)],
        )?;
        buffers.finish()
    };
    assert!(unpack(0, 8).is_ok());
    assert!(unpack(0, 0).is_err());
    assert!(unpack(RULE_DATA_BASE - 3, 8).is_err());
    assert!(unpack(0, RULE_DATA_BASE - 7).is_err());
}

/// Prove that no data segment or instruction in the release module can overlap
/// the Certora rule memory range `[RULE_DATA_BASE, 65536)`, or fail closed.
pub(super) fn verify_rule_memory_isolation(
    parsed: &ParsedModule,
    rule_data: &[u8],
) -> std::result::Result<(), String> {
    if (RULE_DATA_BASE as u64) + (rule_data.len() as u64) > (RULE_SCRATCH as u64) {
        return Err("Certora rule static symbol table overlaps rule scratch memory".into());
    }
    for (mem, off, bytes) in &parsed.data {
        if *mem != 0 || *off < 0 || (*off as u64) + (bytes.len() as u64) > (RULE_DATA_BASE as u64) {
            return Err(format!(
                "cannot isolate Certora rule memory: release data segment at offset {off} ({} bytes) overlaps rule region at {RULE_DATA_BASE}",
                bytes.len()
            ));
        }
    }
    if parsed.globals.iter().any(|(_, mutable, _)| *mutable) {
        return Err(
            "cannot isolate Certora rule memory from mutable release globals (arena allocator)"
                .into(),
        );
    }
    // Rely on initial key pointers only when the module has a single
    // static segment and no instruction or host call can overwrite them.
    let mut buffers = MapBuffers {
        data: match parsed.data.as_slice() {
            [(0, offset, bytes)] => (*offset as u64, bytes),
            _ => (0, &[]),
        },
        ..Default::default()
    };
    for (body_idx, (_, ops)) in parsed.bodies.iter().enumerate() {
        let mut stack: Vec<Option<i64>> = vec![];
        // Operands below a construct are out of its reach. Restore them when
        // it ends, whatever unreachable code inside appeared to consume.
        let mut open: Vec<(Vec<Option<i64>>, bool)> = vec![];
        for op in ops {
            match op {
                Operator::If { blockty }
                | Operator::Block { blockty }
                | Operator::Loop { blockty } => {
                    if matches!(op, Operator::If { .. }) {
                        stack.pop();
                    }
                    open.push((
                        stack.clone(),
                        !matches!(blockty, wasmparser::BlockType::Empty),
                    ));
                }
                Operator::Else => {
                    if let Some((below, _)) = open.last() {
                        stack.clone_from(below);
                    }
                }
                Operator::End => {
                    if let Some((below, result)) = open.pop() {
                        stack = below;
                        if result {
                            stack.push(None);
                        }
                    }
                }
                Operator::BrIf { .. } => {
                    stack.pop();
                }
                // Nothing after these runs before the construct ends.
                Operator::Br { .. } | Operator::Return | Operator::Unreachable => {}
                Operator::I32Const { value } => stack.push(Some(i64::from(*value))),
                Operator::I64Const { value } => stack.push(Some(*value)),
                Operator::LocalGet { .. }
                | Operator::GlobalGet { .. }
                | Operator::MemorySize { .. } => stack.push(None),
                Operator::LocalSet { .. } | Operator::Drop => {
                    stack.pop();
                }
                Operator::LocalTee { .. }
                | Operator::I32Eqz
                | Operator::I64Eqz
                | Operator::I32WrapI64
                | Operator::I64ExtendI32S
                | Operator::I64ExtendI32U
                | Operator::I32Clz
                | Operator::I32Ctz
                | Operator::I32Popcnt
                | Operator::I64Clz
                | Operator::I64Ctz
                | Operator::I64Popcnt => {
                    stack.pop();
                    stack.push(None);
                }
                Operator::I32Eq
                | Operator::I32Ne
                | Operator::I32LtS
                | Operator::I32LtU
                | Operator::I32GtS
                | Operator::I32GtU
                | Operator::I32LeS
                | Operator::I32LeU
                | Operator::I32GeS
                | Operator::I32GeU
                | Operator::I64Eq
                | Operator::I64Ne
                | Operator::I64LtS
                | Operator::I64LtU
                | Operator::I64GtS
                | Operator::I64GtU
                | Operator::I64LeS
                | Operator::I64LeU
                | Operator::I64GeS
                | Operator::I64GeU
                | Operator::I32Add
                | Operator::I32Sub
                | Operator::I32Mul
                | Operator::I32DivS
                | Operator::I32DivU
                | Operator::I32RemS
                | Operator::I32RemU
                | Operator::I32And
                | Operator::I32Or
                | Operator::I32Xor
                | Operator::I32Shl
                | Operator::I32ShrS
                | Operator::I32ShrU
                | Operator::I32Rotl
                | Operator::I32Rotr
                | Operator::I64Add
                | Operator::I64Sub
                | Operator::I64Mul
                | Operator::I64DivS
                | Operator::I64DivU
                | Operator::I64RemS
                | Operator::I64RemU
                | Operator::I64And
                | Operator::I64Or
                | Operator::I64Xor
                | Operator::I64Shl
                | Operator::I64ShrS
                | Operator::I64ShrU
                | Operator::I64Rotl
                | Operator::I64Rotr => {
                    stack.pop();
                    stack.pop();
                    stack.push(None);
                }
                Operator::Select => {
                    stack.pop();
                    stack.pop();
                    stack.pop();
                    stack.push(None);
                }
                Operator::Call { function_index } => {
                    let ty_idx = if (*function_index as usize) < parsed.imports.len() {
                        parsed.imports[*function_index as usize].2
                    } else {
                        parsed.func_types[*function_index as usize - parsed.imports.len()]
                    };
                    let (params, results) = &parsed.types[ty_idx as usize];
                    if let Some((module, field, _)) = parsed.imports.get(*function_index as usize) {
                        let host = crate::abi::host_name(module, field).ok_or_else(|| {
                            format!("cannot isolate Certora rule memory from unknown import {module}.{field}")
                        })?;
                        if host.contains("linear_memory") {
                            let first = stack.len().checked_sub(params.len()).ok_or_else(|| {
                                format!("cannot isolate Certora rule memory from dynamic {host} arguments")
                            })?;
                            buffers.check(host, &stack[first..])?;
                        }
                    }
                    for _ in 0..params.len() {
                        stack.pop();
                    }
                    for _ in 0..results.len() {
                        stack.push(None);
                    }
                }
                Operator::MemoryGrow { .. }
                | Operator::MemoryCopy { .. }
                | Operator::MemoryFill { .. }
                | Operator::GlobalSet { .. } => {
                    return Err(format!(
                        "cannot isolate Certora rule memory from dynamic memory/global operation {op:?} in function {body_idx}"
                    ));
                }
                Operator::I32Load { memarg }
                | Operator::I32Load8S { memarg }
                | Operator::I32Load8U { memarg }
                | Operator::I32Load16S { memarg }
                | Operator::I32Load16U { memarg }
                | Operator::I64Load { memarg }
                | Operator::I64Load8S { memarg }
                | Operator::I64Load8U { memarg }
                | Operator::I64Load16S { memarg }
                | Operator::I64Load16U { memarg }
                | Operator::I64Load32S { memarg }
                | Operator::I64Load32U { memarg } => {
                    let width = match op {
                        Operator::I32Load8S { .. }
                        | Operator::I32Load8U { .. }
                        | Operator::I64Load8S { .. }
                        | Operator::I64Load8U { .. } => 1,
                        Operator::I32Load16S { .. }
                        | Operator::I32Load16U { .. }
                        | Operator::I64Load16S { .. }
                        | Operator::I64Load16U { .. } => 2,
                        Operator::I64Load { .. } => 8,
                        _ => 4,
                    };
                    let addr = stack.pop().flatten().ok_or_else(|| format!("cannot prove Certora rule memory isolation: non-constant load in function {body_idx}"))?;
                    if addr < 0 || addr as u64 + memarg.offset + width > RULE_DATA_BASE as u64 {
                        return Err(format!(
                            "load in function {body_idx} overlaps Certora rule memory"
                        ));
                    }
                    stack.push(None);
                }
                Operator::I32Store { memarg }
                | Operator::I32Store8 { memarg }
                | Operator::I32Store16 { memarg }
                | Operator::I64Store { memarg }
                | Operator::I64Store8 { memarg }
                | Operator::I64Store16 { memarg }
                | Operator::I64Store32 { memarg } => {
                    let width: u64 = match op {
                        Operator::I32Store8 { .. } | Operator::I64Store8 { .. } => 1,
                        Operator::I32Store16 { .. } | Operator::I64Store16 { .. } => 2,
                        Operator::I32Store { .. } | Operator::I64Store32 { .. } => 4,
                        Operator::I64Store { .. } => 8,
                        _ => unreachable!(),
                    };
                    let _val = stack.pop();
                    let addr = stack.pop().flatten().ok_or_else(|| {
                        format!(
                            "cannot prove Certora rule memory isolation: non-constant store address in function {body_idx}"
                        )
                    })?;
                    if addr < 0 || (addr as u64) + memarg.offset + width > RULE_DATA_BASE as u64 {
                        return Err(format!(
                            "cannot prove Certora rule memory isolation: store to {}+{width} in function {body_idx} overlaps rule region at {RULE_DATA_BASE}",
                            addr + (memarg.offset as i64)
                        ));
                    }
                    buffers.write(addr as u64 + memarg.offset, width);
                }
                Operator::Nop => {}
                _ => {
                    // Conservative reset across control-flow boundaries.
                    stack.clear();
                }
            }
        }
    }
    buffers.finish()
}

fn verify_unmodified_preservation(
    before: &ParsedModule,
    after_wasm: &[u8],
    orig_imports: u32,
    shift: u32,
) -> std::result::Result<(), String> {
    let after = parse_module(after_wasm)?;
    if !after.func_types.starts_with(&before.func_types) {
        return Err("instrumentation changed original function signatures".into());
    }
    if after.types.len() < before.types.len()
        || after.types[..before.types.len()] != before.types[..]
    {
        return Err("instrumentation altered original WASM types".into());
    }
    if after.imports.len() != before.imports.len() + shift as usize {
        return Err("unexpected import count after instrumentation".into());
    }
    for (a, b) in before.imports.iter().zip(&after.imports) {
        if a != b {
            return Err("instrumentation altered an original import".into());
        }
    }
    if !before.memories.is_empty() && after.memories != before.memories {
        return Err("instrumentation altered original WASM memory section".into());
    }
    if after.globals != before.globals {
        return Err("instrumentation altered original WASM globals".into());
    }
    if after.exports.len() < before.exports.len() {
        return Err("instrumentation dropped original exports".into());
    }
    for (before_exp, after_exp) in before.exports.iter().zip(&after.exports) {
        let expected_idx = match before_exp.1 {
            ExternalKind::Func if before_exp.2 >= orig_imports => before_exp.2 + shift,
            _ => before_exp.2,
        };
        if before_exp.0 != after_exp.0 || before_exp.1 != after_exp.1 || expected_idx != after_exp.2
        {
            return Err(format!(
                "instrumentation altered original export `{}`",
                before_exp.0
            ));
        }
    }
    if after.data.len() < before.data.len() || after.data[..before.data.len()] != before.data[..] {
        return Err("instrumentation altered original WASM data segments".into());
    }
    if after.custom != before.custom {
        return Err("instrumentation altered original WASM custom sections".into());
    }
    if after.bodies.len() < before.bodies.len() {
        return Err("instrumentation dropped original functions".into());
    }
    for (i, ((bl, bops), (al, aops))) in before.bodies.iter().zip(&after.bodies).enumerate() {
        if bl != al || bops.len() != aops.len() {
            return Err(format!("instrumentation altered original body {i}"));
        }
        for (bo, ao) in bops.iter().zip(aops) {
            let expected = match *bo {
                Operator::Call { function_index } if function_index >= orig_imports => {
                    Operator::Call {
                        function_index: function_index + shift,
                    }
                }
                ref other => clone_static_op(other)?,
            };
            if format!("{expected:?}") != format!("{ao:?}") {
                return Err(format!(
                    "instrumentation altered instruction in original body {i}"
                ));
            }
        }
    }
    Ok(())
}
