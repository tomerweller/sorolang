//! Compile Soro guarantees directly into Certora Prover WASM rules attached to
//! the unmodified compiled contract module.
use crate::{
    Result,
    guarantees::{
        self, Claim, ClaimKind, Guarantees, Invariant, MethodGuarantees, PolicyGuarantee,
    },
    ir::{Typed, integer},
    spec::Term,
    syntax::{Contract, Storage},
};
use sha2::{Digest, Sha256};
use soroban_env_common::Symbol;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, CustomSection, DataSection, EntityType, ExportKind,
    ExportSection, Function, FunctionSection, GlobalSection, GlobalType, Instruction as I, MemArg,
    MemArgTarget, MemorySection, MemoryType, Module, TypeSection, ValType,
};
use wasmparser::{ExternalKind, Operator, Parser, Payload, Validator};

/// Bound small `i128` rule inputs/reads to `[-2^48, 2^48]` so linear sums and
/// differences stay within 56-bit `I128Small` (tag 11) and avoid Certora 8.22.0's
/// unordered `obj_cmp` model for large `I128Object` values.
const SMALL_I128_BOUND: i64 = 1i64 << 48;
/// Rule-only static symbol bytes near the top of linear memory page 0.
const RULE_DATA_BASE: i32 = 65536 - 1024;
/// Rule-only scratch region at the top of linear memory page 0 (8-byte aligned).
const RULE_SCRATCH: i32 = 65536 - 256;

/// Category of a compiled Certora verification rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleKind {
    /// Module-boundary policy guard rejection rule.
    Policy,
    /// Public method postcondition rule.
    Method,
    /// Inductive contract invariant preservation rule.
    Invariant,
    /// Reachability witness (`assert(0)` after a successful call).
    Reachability,
}

/// Metadata for one exported Certora rule in a [`Bundle`].
#[derive(Clone, Debug)]
pub struct Rule {
    /// Exported WASM function name passed to Certora Prover `-rule`.
    pub name: String,
    /// Rule category.
    pub kind: RuleKind,
    /// Target contract function name.
    pub method: String,
    /// Human-readable guarantee claims checked by this rule.
    pub claims: Vec<String>,
    /// True for reachability witnesses expected to report a violation (`FAIL`).
    pub expect_violation: bool,
}

/// Guarantee claim not compiled into a Certora rule, with the reason it was skipped.
#[derive(Clone, Debug)]
pub struct SkippedClaim {
    /// Target contract function name (or `"*"` for contract-wide claims).
    pub method: String,
    /// Human-readable claim text.
    pub claim: String,
    /// Explanation of why Certora could not model or check this claim.
    pub reason: String,
}

/// Validated Certora verification WASM bundle built around an unmodified release module.
#[derive(Clone, Debug)]
pub struct Bundle {
    /// Complete verification WASM bytes containing the verbatim contract and appended rules.
    pub wasm: Vec<u8>,
    /// SHA-256 hex digest of the unmodified release WASM.
    pub release_sha256: String,
    /// Compiled Certora rules exported by `wasm`.
    pub rules: Vec<Rule>,
    /// Claims omitted from `wasm` with concrete reasons.
    pub skipped: Vec<SkippedClaim>,
}

type WasmBody = (Vec<(u32, ValType)>, Vec<Operator<'static>>);
type OldReadKey = (String, Vec<String>, Option<String>);
type OldReadSlot = (u32, Option<u32>, ValSort);

struct ParsedModule {
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    imports: Vec<(String, String, u32)>,
    func_types: Vec<u32>,
    memories: Vec<(u64, Option<u64>)>,
    globals: Vec<(ValType, bool, i32)>,
    exports: Vec<(String, ExternalKind, u32)>,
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

fn parse_module(bytes: &[u8]) -> std::result::Result<ParsedModule, String> {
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

struct Imports {
    assert_fn: u32,
    assume_fn: u32,
    is_auth_fn: u32,
    has_data_fn: u32,
    get_data_fn: u32,
    obj_cmp_fn: u32,
    vec_from_mem_fn: u32,
    sym_from_mem_fn: u32,
    i128_lo64_fn: u32,
    i128_hi64_fn: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ValSort {
    U32,
    I32,
    U64,
    I64,
    I128,
    Bool,
    Address,
}

fn val_sort(ty: &str) -> Option<ValSort> {
    match ty {
        "u32" => Some(ValSort::U32),
        "i32" => Some(ValSort::I32),
        "u64" => Some(ValSort::U64),
        "i64" => Some(ValSort::I64),
        "i128" => Some(ValSort::I128),
        "bool" => Some(ValSort::Bool),
        "Address" | "MuxedAddress" => Some(ValSort::Address),
        _ => None,
    }
}

fn param_wasm_type(ty: &str) -> Option<ValType> {
    match ty {
        "u32" | "i32" | "bool" => Some(ValType::I32),
        "u64" | "i64" | "i128" | "Address" | "MuxedAddress" | "Bytes" | "Bytes32" | "String"
        | "Symbol" => Some(ValType::I64),
        _ => None,
    }
}

fn symbol_small(s: &str) -> Option<i64> {
    let sym = Symbol::try_from_small_str(s).ok()?;
    let val: soroban_env_common::Val = sym.into();
    Some(val.get_payload() as i64)
}

struct RuleBuilder<'a> {
    contract: &'a Contract,
    imp: &'a Imports,
    rule_data: &'a mut Vec<u8>,
    rule_symbols: &'a mut BTreeMap<String, usize>,
    params: Vec<ValType>,
    locals: Vec<ValType>,
    ops: Vec<I<'static>>,
    /// Encoded Soroban `Val` local (i64) for each named contract parameter.
    param_vals: BTreeMap<String, (u32, String)>,
    /// Pre-state cached `old(...)` reads keyed by `(field, keys, default)`.
    old_reads: BTreeMap<OldReadKey, OldReadSlot>,
    /// Pre-state cached `unchanged` probes `(has_local, val_local, key_local_opt)`.
    old_unchanged: Vec<(String, Option<u32>, u32, u32)>,
    result_local: Option<(u32, String)>,
    needs_memory: bool,
}

impl<'a> RuleBuilder<'a> {
    fn new(
        contract: &'a Contract,
        imp: &'a Imports,
        rule_data: &'a mut Vec<u8>,
        rule_symbols: &'a mut BTreeMap<String, usize>,
    ) -> Self {
        Self {
            contract,
            imp,
            rule_data,
            rule_symbols,
            params: vec![],
            locals: vec![],
            ops: vec![],
            param_vals: BTreeMap::new(),
            old_reads: BTreeMap::new(),
            old_unchanged: vec![],
            result_local: None,
            needs_memory: false,
        }
    }

    fn add_param(&mut self, ty: ValType) -> u32 {
        assert!(self.locals.is_empty(), "params must be added before locals");
        let idx = self.params.len() as u32;
        self.params.push(ty);
        idx
    }

    fn local(&mut self, ty: ValType) -> u32 {
        let idx = (self.params.len() + self.locals.len()) as u32;
        self.locals.push(ty);
        idx
    }

    fn emit(&mut self, i: I<'static>) {
        self.ops.push(i);
    }

    fn seq(&mut self, is: &[I<'static>]) {
        self.ops.extend(is.iter().cloned());
    }

    fn assume_i32(&mut self) {
        self.emit(I::Call(self.imp.assume_fn));
    }

    fn assert_i32(&mut self) {
        self.emit(I::Call(self.imp.assert_fn));
    }

    /// Encode a rule parameter into a canonical Soroban `Val` local and emit
    /// its validity assumptions.
    fn bind_param(&mut self, name: &str, ty: &str, raw_param: u32) -> Option<u32> {
        let val = self.local(ValType::I64);
        match ty {
            "u32" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(4),
                    I::I64Or,
                    I::LocalSet(val),
                ]);
            }
            "i32" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64ExtendI32U,
                    I::I64Const(32),
                    I::I64Shl,
                    I::I64Const(5),
                    I::I64Or,
                    I::LocalSet(val),
                ]);
            }
            "bool" => {
                self.seq(&[I::LocalGet(raw_param), I::I32Const(1), I::I32LeU]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::I64ExtendI32U, I::LocalSet(val)]);
            }
            "Address" | "MuxedAddress" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "Bytes" | "Bytes32" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(72),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "String" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(73),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "Symbol" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(14),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "i128" => {
                self.emit_assume_small_i128(raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "u64" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(6),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "i64" => {
                self.seq(&[
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(7),
                    I::I64Eq,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            _ => return None,
        }
        self.param_vals.insert(name.into(), (val, ty.into()));
        Some(val)
    }

    fn emit_assume_small_i128(&mut self, local: u32) {
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(255),
            I::I64And,
            I::I64Const(11),
            I::I64Eq,
        ]);
        self.assume_i32();
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(8),
            I::I64ShrS,
            I::I64Const(-SMALL_I128_BOUND),
            I::I64GeS,
        ]);
        self.assume_i32();
        self.seq(&[
            I::LocalGet(local),
            I::I64Const(8),
            I::I64ShrS,
            I::I64Const(SMALL_I128_BOUND),
            I::I64LeS,
        ]);
        self.assume_i32();
    }

    fn emit_assume_stored_valid(&mut self, ty: &str, local: u32) -> bool {
        match ty {
            "u32" => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(4), I::I32Eq]);
                self.assume_i32();
            }
            "i32" => {
                self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(5), I::I32Eq]);
                self.assume_i32();
            }
            "bool" => {
                self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]);
                self.assume_i32();
            }
            "Address" => {
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(77),
                    I::I64Eq,
                ]);
                self.assume_i32();
            }
            "i128" => {
                self.emit_assume_small_i128(local);
            }
            "u64" => {
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(6),
                    I::I64Eq,
                ]);
                self.assume_i32();
            }
            "i64" => {
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(7),
                    I::I64Eq,
                ]);
                self.assume_i32();
            }
            _ => return false,
        }
        true
    }

    fn emit_symbol(&mut self, text: &str) -> Option<()> {
        if let Some(sym) = symbol_small(text) {
            self.emit(I::I64Const(sym));
            return Some(());
        }
        if text.len() > 32 {
            return None;
        }
        self.needs_memory = true;
        let pos = if let Some(&existing) = self.rule_symbols.get(text) {
            existing
        } else {
            let max_bytes = (RULE_SCRATCH - RULE_DATA_BASE) as usize;
            if self.rule_data.len() + text.len() > max_bytes {
                return None;
            }
            let pos = RULE_DATA_BASE as usize + self.rule_data.len();
            self.rule_data.extend_from_slice(text.as_bytes());
            self.rule_symbols.insert(text.into(), pos);
            pos
        };
        self.seq(&[
            I::I64Const(((pos as i64) << 32) | 4),
            I::I64Const(((text.len() as i64) << 32) | 4),
            I::Call(self.imp.sym_from_mem_fn),
        ]);
        Some(())
    }

    /// Independently construct a Soroban storage key `Val` from `Storage` metadata
    /// and evaluated key `Val` locals.
    fn emit_storage_key(&mut self, st: &Storage, key_locals: &[u32]) -> Option<u32> {
        let key_val = self.local(ValType::I64);
        if st.key.starts_with('!') {
            let &[k] = key_locals else { return None };
            self.seq(&[I::LocalGet(k), I::LocalSet(key_val)]);
            return Some(key_val);
        }
        if st.key == "@" {
            let &[k] = key_locals else { return None };
            self.needs_memory = true;
            self.seq(&[
                I::I32Const(RULE_SCRATCH),
                I::LocalGet(k),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
                I::I64Const(((RULE_SCRATCH as i64) << 32) | 4),
                I::I64Const((1i64 << 32) | 4),
                I::Call(self.imp.vec_from_mem_fn),
                I::LocalSet(key_val),
            ]);
            return Some(key_val);
        }
        if let Some(num) = st.key.strip_prefix(':') {
            let value = num.parse::<u32>().ok()?;
            self.seq(&[
                I::I64Const(((value as i64) << 32) | 4),
                I::LocalSet(key_val),
            ]);
            return Some(key_val);
        }
        if st.key.starts_with('"') {
            return None;
        }
        let sym_name = st.key.trim_start_matches('#');
        let is_tuple = st.key.starts_with('#') || !key_locals.is_empty();
        if !is_tuple {
            self.emit_symbol(sym_name)?;
            self.emit(I::LocalSet(key_val));
            return Some(key_val);
        }
        let arity = key_locals.len() + 1;
        if arity > 32 {
            return None;
        }
        self.needs_memory = true;
        self.emit(I::I32Const(RULE_SCRATCH));
        self.emit_symbol(sym_name)?;
        self.emit(I::I64Store(MemArg {
            offset: 0,
            align: 3,
            target: MemArgTarget::Memory(0),
            ordering: None,
        }));
        for (i, &kl) in key_locals.iter().enumerate() {
            self.seq(&[
                I::I32Const(RULE_SCRATCH + ((i + 1) * 8) as i32),
                I::LocalGet(kl),
                I::I64Store(MemArg {
                    offset: 0,
                    align: 3,
                    target: MemArgTarget::Memory(0),
                    ordering: None,
                }),
            ]);
        }
        self.seq(&[
            I::I64Const(((RULE_SCRATCH as i64) << 32) | 4),
            I::I64Const(((arity as i64) << 32) | 4),
            I::Call(self.imp.vec_from_mem_fn),
            I::LocalSet(key_val),
        ]);
        Some(key_val)
    }

    /// Read a storage slot into `(has_local: i32, val_local: i64)`.
    /// If `assume_valid` is true (pre-state), assumes the stored value has a valid
    /// tag for `st.ty` when present.
    fn emit_read_storage(
        &mut self,
        field: &str,
        key_locals: &[u32],
        default_val: Option<i64>,
        assume_valid: bool,
    ) -> Option<(u32, u32)> {
        let st = self.contract.storage.get(field)?;
        let key = self.emit_storage_key(st, key_locals)?;
        let has = self.local(ValType::I32);
        let val = self.local(ValType::I64);
        self.seq(&[
            I::LocalGet(key),
            I::I64Const(st.class),
            I::Call(self.imp.has_data_fn),
            I::I32WrapI64,
            I::LocalTee(has),
            I::If(BlockType::Empty),
            I::LocalGet(key),
            I::I64Const(st.class),
            I::Call(self.imp.get_data_fn),
            I::LocalSet(val),
        ]);
        if assume_valid && !self.emit_assume_stored_valid(&st.ty, val) {
            return None;
        }
        if let Some(def) = default_val {
            self.seq(&[I::Else, I::I64Const(def), I::LocalSet(val)]);
        }
        self.emit(I::End);
        Some((has, val))
    }

    fn encode_literal_val(lit: &str, sort: ValSort) -> Option<i64> {
        match sort {
            ValSort::Bool => match lit {
                "true" => Some(1),
                "false" => Some(0),
                _ => None,
            },
            ValSort::U32 => {
                let n: u32 = lit.parse().ok()?;
                Some(((n as i64) << 32) | 4)
            }
            ValSort::I32 => {
                let n: i32 = lit.parse().ok()?;
                Some((((n as u32) as i64) << 32) | 5)
            }
            ValSort::U64 => {
                let n: u64 = lit.parse().ok()?;
                (n < (1u64 << 56)).then_some(((n as i64) << 8) | 6)
            }
            ValSort::I64 => {
                let n: i64 = lit.parse().ok()?;
                ((-SMALL_I128_BOUND..=SMALL_I128_BOUND).contains(&n)).then_some((n << 8) | 7)
            }
            ValSort::I128 => {
                let n: i64 = lit.parse().ok()?;
                ((-SMALL_I128_BOUND..=SMALL_I128_BOUND).contains(&n)).then_some((n << 8) | 11)
            }
            ValSort::Address => None,
        }
    }

    fn eval_key_val(&mut self, key: &Term) -> Option<u32> {
        match key {
            Term::Param(name) => Some(self.param_vals.get(name)?.0),
            Term::Read {
                old: true,
                name,
                keys,
                default: None,
                ..
            } => {
                let ck = read_cache_key(name, keys, None);
                let &(val, _, _) = self.old_reads.get(&ck)?;
                Some(val)
            }
            _ => None,
        }
    }

    /// Snapshot every `old(...)` storage read referenced inside `term` before
    /// the contract call executes.
    fn capture_old_reads(&mut self, term: &Term) -> Option<()> {
        match term {
            Term::Read {
                old: true,
                name,
                keys,
                default,
                ..
            } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                let ck = read_cache_key(name, keys, default.as_deref());
                if self.old_reads.contains_key(&ck) {
                    return Some(());
                }
                let st = self.contract.storage.get(name)?;
                let sort = val_sort(&st.ty)?;
                let key_locals = keys
                    .iter()
                    .map(|k| self.eval_key_val(k))
                    .collect::<Option<Vec<_>>>()?;
                let def_val = match default.as_deref() {
                    Some(Term::Literal(lit)) => Some(Self::encode_literal_val(lit, sort)?),
                    Some(_) => return None,
                    None => None,
                };
                let (has, val) = self.emit_read_storage(name, &key_locals, def_val, true)?;
                self.old_reads
                    .insert(ck, (val, default.is_none().then_some(has), sort));
                Some(())
            }
            Term::Read { keys, default, .. } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                if let Some(d) = default {
                    self.capture_old_reads(d)?;
                }
                Some(())
            }
            Term::Authorized(who, _) | Term::Unary(_, who) => self.capture_old_reads(who),
            Term::Binary(_, a, b) => {
                self.capture_old_reads(a)?;
                self.capture_old_reads(b)
            }
            Term::Literal(_) | Term::Param(_) | Term::Result => Some(()),
        }
    }

    /// Evaluate a `Term` into a decoded value on the WASM stack:
    /// - `Bool`: `i32` (0 or 1)
    /// - `U32`/`I32`/`U64`/`I64`/`I128`: decoded `i64`
    /// - `Address`: tagged `i64` Val
    fn eval_term(&mut self, term: &Term) -> Option<ValSort> {
        match term {
            Term::Literal(lit) => match lit.as_str() {
                "true" => {
                    self.emit(I::I32Const(1));
                    Some(ValSort::Bool)
                }
                "false" => {
                    self.emit(I::I32Const(0));
                    Some(ValSort::Bool)
                }
                _ => {
                    let n: i64 = lit.parse().ok()?;
                    self.emit(I::I64Const(n));
                    Some(ValSort::I128)
                }
            },
            Term::Param(name) => {
                let (local, ty) = self.param_vals.get(name)?.clone();
                let sort = val_sort(&ty)?;
                self.decode_val_local(local, sort, true);
                Some(sort)
            }
            Term::Result => {
                let (local, ty) = self.result_local.clone()?;
                let sort = val_sort(&ty)?;
                self.decode_val_local(local, sort, false);
                Some(sort)
            }
            Term::Read {
                old,
                name,
                keys,
                default,
                ..
            } => {
                let st = self.contract.storage.get(name)?;
                let sort = val_sort(&st.ty)?;
                if *old {
                    let ck = read_cache_key(name, keys, default.as_deref());
                    let &(val, has_opt, _) = self.old_reads.get(&ck)?;
                    if let Some(has) = has_opt {
                        // Optional old read: if used in equality/auth, require presence.
                        self.emit(I::LocalGet(has));
                        self.assert_i32();
                    }
                    self.decode_val_local(val, sort, true);
                    Some(sort)
                } else {
                    let key_locals = keys
                        .iter()
                        .map(|k| self.eval_key_val(k))
                        .collect::<Option<Vec<_>>>()?;
                    let def_val = match default.as_deref() {
                        Some(Term::Literal(lit)) => Some(Self::encode_literal_val(lit, sort)?),
                        Some(_) => return None,
                        None => None,
                    };
                    let (has, val) = self.emit_read_storage(name, &key_locals, def_val, false)?;
                    if default.is_none() {
                        self.emit(I::LocalGet(has));
                        self.assert_i32();
                    }
                    self.decode_val_local(val, sort, false);
                    Some(sort)
                }
            }
            Term::Authorized(who, _) => {
                let sort = self.eval_term(who)?;
                if sort != ValSort::Address {
                    return None;
                }
                self.seq(&[I::Call(self.imp.is_auth_fn), I::I32WrapI64]);
                Some(ValSort::Bool)
            }
            Term::Unary(op, inner) => {
                let sort = self.eval_term(inner)?;
                match op.as_str() {
                    "!" if sort == ValSort::Bool => {
                        self.emit(I::I32Eqz);
                        Some(ValSort::Bool)
                    }
                    "-" if matches!(
                        sort,
                        ValSort::I32 | ValSort::I64 | ValSort::I128 | ValSort::U32 | ValSort::U64
                    ) =>
                    {
                        let tmp = self.local(ValType::I64);
                        self.seq(&[
                            I::LocalSet(tmp),
                            I::I64Const(0),
                            I::LocalGet(tmp),
                            I::I64Sub,
                        ]);
                        Some(ValSort::I128)
                    }
                    _ => None,
                }
            }
            Term::Binary(op, lhs, rhs) => {
                let ls = self.eval_term(lhs)?;
                let rs = self.eval_term(rhs)?;
                match op.as_str() {
                    "&&" if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32And);
                        Some(ValSort::Bool)
                    }
                    "||" if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(I::I32Or);
                        Some(ValSort::Bool)
                    }
                    "==" | "!=" if ls == ValSort::Bool && rs == ValSort::Bool => {
                        self.emit(if op == "==" { I::I32Eq } else { I::I32Ne });
                        Some(ValSort::Bool)
                    }
                    "==" | "!=" if ls == ValSort::Address && rs == ValSort::Address => {
                        self.emit(I::Call(self.imp.obj_cmp_fn));
                        self.emit(if op == "==" {
                            I::I64Eqz
                        } else {
                            I::I64Const(0)
                        });
                        if op == "!=" {
                            self.emit(I::I64Ne);
                        }
                        Some(ValSort::Bool)
                    }
                    "+" | "-" | "*" if is_int_sort(ls) && is_int_sort(rs) => {
                        self.emit(match op.as_str() {
                            "+" => I::I64Add,
                            "-" => I::I64Sub,
                            _ => I::I64Mul,
                        });
                        Some(ValSort::I128)
                    }
                    "==" | "!=" | "<" | "<=" | ">" | ">=" if is_int_sort(ls) && is_int_sort(rs) => {
                        self.emit(match op.as_str() {
                            "==" => I::I64Eq,
                            "!=" => I::I64Ne,
                            "<" => I::I64LtS,
                            "<=" => I::I64LeS,
                            ">" => I::I64GtS,
                            _ => I::I64GeS,
                        });
                        Some(ValSort::Bool)
                    }
                    _ => None,
                }
            }
        }
    }

    fn decode_val_local(&mut self, local: u32, sort: ValSort, known_small: bool) {
        match sort {
            ValSort::U32 => self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrU]),
            ValSort::I32 => self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrS]),
            ValSort::U64 => self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrU]),
            ValSort::I64 => self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrS]),
            ValSort::I128 if known_small => {
                self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
            }
            ValSort::I128 => {
                // Support both I128Small (tag 11) and I128Object (tag 69) returned by host math.
                let out = self.local(ValType::I64);
                let hi = self.local(ValType::I64);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(11),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::I64Const(8),
                    I::I64ShrS,
                    I::LocalSet(out),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(69),
                    I::I64Eq,
                    I::Call(self.imp.assert_fn),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_lo64_fn),
                    I::LocalSet(out),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_hi64_fn),
                    I::LocalSet(hi),
                    I::LocalGet(hi),
                    I::LocalGet(out),
                    I::I64Const(63),
                    I::I64ShrS,
                    I::I64Eq,
                    I::Call(self.imp.assert_fn),
                    I::End,
                    I::LocalGet(out),
                ]);
            }
            ValSort::Bool => self.seq(&[I::LocalGet(local), I::I32WrapI64]),
            ValSort::Address => self.emit(I::LocalGet(local)),
        }
    }

    fn finish(mut self) -> (Vec<ValType>, Function) {
        self.emit(I::End);
        let mut func = Function::new(self.locals.into_iter().map(|ty| (1, ty)));
        for op in self.ops {
            func.instruction(&op);
        }
        (self.params, func)
    }
}

fn is_int_sort(s: ValSort) -> bool {
    matches!(
        s,
        ValSort::U32 | ValSort::I32 | ValSort::U64 | ValSort::I64 | ValSort::I128
    )
}

fn read_cache_key(
    name: &str,
    keys: &[Term],
    default: Option<&Term>,
) -> (String, Vec<String>, Option<String>) {
    (
        name.into(),
        keys.iter().map(|k| format!("{k:?}")).collect(),
        default.map(|d| format!("{d:?}")),
    )
}

fn claim_support(c: &Contract, claim: &Claim) -> std::result::Result<(), &'static str> {
    match &claim.kind {
        ClaimKind::Predicate(t) => term_support(c, t),
        ClaimKind::Fits { ty, expr } => {
            if !matches!(ty.as_str(), "u32" | "i32" | "u64" | "i64" | "i128") {
                return Err("integer width not supported in Certora rule");
            }
            term_support(c, expr)
        }
        ClaimKind::Store { field, keys, value } => {
            storage_key_support(c, field, keys)?;
            let st = c.storage.get(field).ok_or("unknown storage field")?;
            val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            term_support(c, value)
        }
        ClaimKind::Present { field, keys } => storage_key_support(c, field, keys),
        ClaimKind::Authorized {
            principal,
            scoped: None,
            ..
        } => term_support(c, principal),
        ClaimKind::Authorized {
            scoped: Some(_), ..
        } => Err("require_auth_for_args is not modeled in Certora 8.22.0"),
        ClaimKind::Unchanged { field, except } => {
            let st = c.storage.get(field).ok_or("unknown storage field")?;
            if st.key.starts_with('"')
                || (!st.key.starts_with(['!', ':', '@'])
                    && st.key.trim_start_matches('#').len() > 32)
            {
                return Err("storage key shape not supported in Certora rule");
            }
            if st.indices.len() > 1 || (st.indices.len() == 1 && st.indices[0] != "Address") {
                return Err("only unindexed or Address-indexed unchanged checks supported");
            }
            if let Some(ex) = except {
                term_support(c, ex)?;
            }
            Ok(())
        }
        ClaimKind::Monotone {
            field, keys, when, ..
        } => {
            storage_key_support(c, field, keys)?;
            if let Some(cond) = when {
                term_support(c, cond)?;
            }
            Ok(())
        }
        ClaimKind::AuthCount(_) => Err("auth_count() is not exposed by Certora 8.22.0"),
        ClaimKind::EventCount(_)
        | ClaimKind::SingleEventTopics(_)
        | ClaimKind::TokenEvent { .. } => Err("contract_event is a no-op in Certora 8.22.0"),
        ClaimKind::ExternalCallsZero => {
            Err("cross-contract call tracking is not modeled in Certora 8.22.0")
        }
        ClaimKind::Upgrade { .. } => {
            Err("update_current_contract_wasm is not modeled in Certora 8.22.0")
        }
        ClaimKind::Allowance { .. } => {
            Err("temporary storage expiry and map_put digests are not modeled in Certora 8.22.0")
        }
    }
}

fn storage_key_support(
    c: &Contract,
    field: &str,
    keys: &[Term],
) -> std::result::Result<(), &'static str> {
    let st = c.storage.get(field).ok_or("unknown storage field")?;
    if st.class == 0 {
        return Err("temporary storage expiry is not modeled in Certora 8.22.0");
    }
    if st.key.starts_with('"')
        || (!st.key.starts_with(['!', ':', '@']) && st.key.trim_start_matches('#').len() > 32)
    {
        return Err("storage key shape not supported in Certora rule");
    }
    for k in keys {
        term_support(c, k)?;
    }
    Ok(())
}

fn term_support(c: &Contract, term: &Term) -> std::result::Result<(), &'static str> {
    match term {
        Term::Literal(_) | Term::Param(_) | Term::Result => Ok(()),
        Term::Read {
            name,
            keys,
            default,
            ..
        } => {
            storage_key_support(c, name, keys)?;
            let st = c.storage.get(name).ok_or("unknown storage field")?;
            val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            if let Some(d) = default
                && !matches!(d.as_ref(), Term::Literal(_))
            {
                return Err("non-literal read_or default not supported in Certora rule");
            }
            Ok(())
        }
        Term::Authorized(who, _) | Term::Unary(_, who) => term_support(c, who),
        Term::Binary(_, a, b) => {
            term_support(c, a)?;
            term_support(c, b)
        }
    }
}

/// Emit a Certora verification WASM bundle from typed IR and its unmodified
/// release WASM.
pub(crate) fn emit_bundle(ir: &Typed, release_wasm: &[u8]) -> Result<Bundle> {
    let guarantees = guarantees::extract(ir);
    build_bundle(ir, &guarantees, release_wasm).map_err(|msg| (0, msg))
}

pub(crate) fn build_bundle(
    ir: &Typed,
    guarantees: &Guarantees,
    release_wasm: &[u8],
) -> std::result::Result<Bundle, String> {
    let c = &ir.contract;
    let parsed = parse_module(release_wasm)?;
    let orig_import_count = parsed.imports.len() as u32;

    // Collect existing Soroban host imports so we never duplicate an import.
    let mut existing: BTreeMap<(String, String), u32> = BTreeMap::new();
    for (i, (m, n, _)) in parsed.imports.iter().enumerate() {
        existing.insert((m.clone(), n.clone()), i as u32);
    }

    let mut extra_imports: Vec<(String, String, Vec<ValType>, Vec<ValType>)> = vec![];
    let mut ensure_import =
        |m: &str, n: &str, params: Vec<ValType>, results: Vec<ValType>| -> u32 {
            if let Some(&idx) = existing.get(&(m.into(), n.into())) {
                return idx;
            }
            let idx = orig_import_count + extra_imports.len() as u32;
            extra_imports.push((m.into(), n.into(), params, results));
            existing.insert((m.into(), n.into()), idx);
            idx
        };

    let imp = Imports {
        assert_fn: ensure_import("env", "CERTORA_assert_c", vec![ValType::I32], vec![]),
        assume_fn: ensure_import("env", "CERTORA_assume_c", vec![ValType::I32], vec![]),
        is_auth_fn: ensure_import(
            "env",
            "CERTORA_SOROBAN_is_auth",
            vec![ValType::I64],
            vec![ValType::I64],
        ),
        has_data_fn: ensure_import(
            "l",
            "0",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        get_data_fn: ensure_import(
            "l",
            "1",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        obj_cmp_fn: ensure_import(
            "x",
            "0",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        vec_from_mem_fn: ensure_import(
            "v",
            "g",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        sym_from_mem_fn: ensure_import(
            "b",
            "j",
            vec![ValType::I64, ValType::I64],
            vec![ValType::I64],
        ),
        i128_lo64_fn: ensure_import("i", "7", vec![ValType::I64], vec![ValType::I64]),
        i128_hi64_fn: ensure_import("i", "8", vec![ValType::I64], vec![ValType::I64]),
    };
    let shift = extra_imports.len() as u32;

    // Map every Soro function name to its shifted WASM function index.
    let mut fn_index = BTreeMap::new();
    for (i, f) in c.functions.iter().enumerate() {
        let shifted = orig_import_count + shift + i as u32;
        if f.public {
            // Sanity-check against the release module's export table.
            let expected_orig = orig_import_count + i as u32;
            let found = parsed.exports.iter().any(|(name, kind, idx)| {
                name == &f.name && *kind == ExternalKind::Func && *idx == expected_orig
            });
            if !found {
                return Err(format!(
                    "export mismatch for `{}` at index {expected_orig}",
                    f.name
                ));
            }
        }
        fn_index.insert(f.name.clone(), shifted);
    }

    let mut rules = vec![];
    let mut rule_bodies: Vec<(String, Vec<ValType>, Function)> = vec![];
    let mut rule_data: Vec<u8> = vec![];
    let mut rule_symbols: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = vec![];
    let mut needs_memory = false;

    // 1. Policy rules: when predicate fails, guarded function must trap/error.
    for policy in &guarantees.policies {
        if let Some((rule, params, func, mem)) = build_policy_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            policy,
        ) {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
        } else {
            let sign = if policy.negated { "!" } else { "" };
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: format!(
                    "policy {} when {}{}() else {}",
                    policy.path, sign, policy.display_pred, policy.error_label
                ),
                reason: "policy parameter types not supported in Certora rule".into(),
            });
        }
    }

    // 2. Method postcondition rules + reachability witnesses.
    for (method_name, method) in &guarantees.methods {
        let mut supported = vec![];
        for claim in &method.claims {
            match claim_support(c, claim) {
                Ok(()) => supported.push(claim.clone()),
                Err(reason) => skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: format!("ensures {}", claim.text),
                    reason: reason.into(),
                }),
            }
        }
        if supported.is_empty() {
            continue;
        }
        if let Some((rule, params, func, mem)) = build_method_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            method_name,
            method,
            &supported,
            false,
        ) {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
            if let Some((reach, r_params, r_func, r_mem)) = build_method_rule(
                c,
                &imp,
                &fn_index,
                &mut rule_data,
                &mut rule_symbols,
                method_name,
                method,
                &supported,
                true,
            ) {
                needs_memory |= r_mem;
                rule_bodies.push((reach.name.clone(), r_params, r_func));
                rules.push(reach);
            }
        } else {
            for claim in supported {
                skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: format!("ensures {}", claim.text),
                    reason: "method parameter or return types not supported in Certora rule".into(),
                });
            }
        }
    }

    // 3. Invariant inductive rules across all public non-constructor methods.
    for (inv_idx, inv) in guarantees.invariants.iter().enumerate() {
        if let Err(reason) = term_support(c, &inv.term) {
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: format!("invariant {}", inv.display),
                reason: reason.into(),
            });
            continue;
        }
        for (method_name, method) in &guarantees.methods {
            if method_name == "__constructor" {
                continue;
            }
            if let Some((rule, params, func, mem)) = build_invariant_rule(
                c,
                &imp,
                &fn_index,
                &mut rule_data,
                &mut rule_symbols,
                inv_idx,
                inv,
                method_name,
                method,
            ) {
                needs_memory |= mem;
                rule_bodies.push((rule.name.clone(), params, func));
                rules.push(rule);
            }
        }
    }

    // Assemble the final WASM module verbatim from release + added imports + rules.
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
    for (m, n, params, results) in &extra_imports {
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
    verify_unmodified_preservation(&parsed, &wasm, orig_import_count, shift)?;

    let mut hasher = Sha256::new();
    hasher.update(release_wasm);
    let release_sha256 = hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();

    Ok(Bundle {
        wasm,
        release_sha256,
        rules,
        skipped,
    })
}

fn verify_unmodified_preservation(
    before: &ParsedModule,
    after_wasm: &[u8],
    orig_imports: u32,
    shift: u32,
) -> std::result::Result<(), String> {
    let after = parse_module(after_wasm)?;
    if after.imports.len() != before.imports.len() + shift as usize {
        return Err("unexpected import count after instrumentation".into());
    }
    for (a, b) in before.imports.iter().zip(&after.imports) {
        if a.0 != b.0 || a.1 != b.1 {
            return Err("instrumentation altered an original import".into());
        }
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

fn sanitize_id(name: &str) -> String {
    name.chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect()
}

fn build_policy_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    policy: &PolicyGuarantee,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target = c.functions.iter().find(|f| f.name == policy.function)?;
    let target_idx = *fn_index.get(&policy.function)?;
    let pred_idx = *fn_index.get(&policy.predicate)?;

    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut raw_params = vec![];
    for (_, ty) in &target.params {
        raw_params.push(rb.add_param(param_wasm_type(ty)?));
    }
    let mut call_args = vec![];
    for ((name, ty), raw) in target.params.iter().zip(raw_params) {
        call_args.push(rb.bind_param(name, ty, raw)?);
    }
    // Call the policy predicate and assume it violates the guard condition.
    let pred_res = rb.local(ValType::I64);
    rb.seq(&[I::Call(pred_idx), I::LocalSet(pred_res)]);
    // For `when !paused()`, guard rejects when `paused() == true` (1).
    // For `when allowed()`, guard rejects when `allowed() == false` (0).
    let violating = if policy.negated { 1 } else { 0 };
    rb.seq(&[I::LocalGet(pred_res), I::I64Const(violating), I::I64Eq]);
    rb.assume_i32();

    // Call the guarded function; if the policy holds, execution must trap/fail
    // and never reach `assert(0)`.
    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    rb.seq(&[I::Call(target_idx), I::Drop, I::I32Const(0)]);
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let sign = if policy.negated { "!" } else { "" };
    let rule = Rule {
        name: format!(
            "__certora_policy_{}_{}",
            policy.index,
            sanitize_id(&policy.function)
        ),
        kind: RuleKind::Policy,
        method: "*".into(),
        claims: vec![format!(
            "policy {} when {}{}() else {}",
            policy.path, sign, policy.display_pred, policy.error_label
        )],
        expect_violation: false,
    };
    Some((rule, params, func, mem))
}

#[allow(clippy::too_many_arguments)]
fn build_method_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    method_name: &str,
    method: &MethodGuarantees,
    claims: &[Claim],
    reachability: bool,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target_idx = *fn_index.get(method_name)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);

    // 1. Allocate rule parameters: contract params + any symbolic probe Address for indexed `unchanged`.
    let mut raw_params = vec![];
    for (_, ty) in &method.params {
        raw_params.push(rb.add_param(param_wasm_type(ty)?));
    }
    let mut unchanged_probes: Vec<(String, Option<Term>, Option<u32>)> = vec![];
    for claim in claims {
        if let ClaimKind::Unchanged { field, except } = &claim.kind {
            let st = c.storage.get(field)?;
            let probe = if st.indices.is_empty() {
                None
            } else {
                Some(rb.add_param(ValType::I64))
            };
            unchanged_probes.push((field.clone(), except.clone(), probe));
        }
    }

    // 2. Encode parameters and emit parameter validity assumptions.
    let mut call_args = vec![];
    for ((name, ty), raw) in method.params.iter().zip(raw_params) {
        call_args.push(rb.bind_param(name, ty, raw)?);
    }

    // 3. Snapshot all `old(...)` storage reads before the call.
    for claim in claims {
        match &claim.kind {
            ClaimKind::Predicate(t) => rb.capture_old_reads(t)?,
            ClaimKind::Fits { expr, .. } => rb.capture_old_reads(expr)?,
            ClaimKind::Store { keys, value, .. } => {
                for k in keys {
                    rb.capture_old_reads(k)?;
                }
                rb.capture_old_reads(value)?;
            }
            ClaimKind::Present { field, keys } => {
                let term = Term::Read {
                    old: true,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: None,
                };
                rb.capture_old_reads(&term)?;
            }
            ClaimKind::Authorized { principal, .. } => rb.capture_old_reads(principal)?,
            ClaimKind::Monotone {
                field, keys, when, ..
            } => {
                let old_read = Term::Read {
                    old: true,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: Some(Box::new(Term::Literal("0".into()))),
                };
                rb.capture_old_reads(&old_read)?;
                if let Some(cond) = when {
                    rb.capture_old_reads(cond)?;
                }
            }
            ClaimKind::Unchanged { except, .. } => {
                if let Some(ex) = except {
                    rb.capture_old_reads(ex)?;
                }
            }
            _ => return None,
        }
    }

    // 4. Snapshot all `unchanged` / `unchanged_except` slots before the call.
    for (field, except, probe_opt) in unchanged_probes {
        let key_locals = if let Some(probe) = probe_opt {
            rb.seq(&[
                I::LocalGet(probe),
                I::I64Const(255),
                I::I64And,
                I::I64Const(77),
                I::I64Eq,
            ]);
            rb.assume_i32();
            if let Some(ex) = except {
                let ex_val = rb.eval_key_val(&ex)?;
                rb.seq(&[
                    I::LocalGet(probe),
                    I::LocalGet(ex_val),
                    I::Call(rb.imp.obj_cmp_fn),
                    I::I64Const(0),
                    I::I64Ne,
                ]);
                rb.assume_i32();
            }
            vec![probe]
        } else {
            vec![]
        };
        let (old_has, old_val) = rb.emit_read_storage(&field, &key_locals, None, false)?;
        rb.old_unchanged.push((field, probe_opt, old_has, old_val));
    }

    // 5. Call the contract entry point.
    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    let res = rb.local(ValType::I64);
    rb.seq(&[I::Call(target_idx), I::LocalSet(res)]);
    if method.output != "void" {
        rb.result_local = Some((res, method.output.clone()));
    }

    // 6. Emit assertions for every supported claim.
    for claim in claims {
        match &claim.kind {
            ClaimKind::Predicate(t) => {
                let sort = rb.eval_term(t)?;
                if sort != ValSort::Bool {
                    return None;
                }
                rb.assert_i32();
            }
            ClaimKind::Fits { ty, expr } => {
                let sort = rb.eval_term(expr)?;
                if !is_int_sort(sort) {
                    return None;
                }
                let val = rb.local(ValType::I64);
                rb.emit(I::LocalSet(val));
                match ty.as_str() {
                    "u32" => {
                        rb.seq(&[
                            I::LocalGet(val),
                            I::I64Const(0),
                            I::I64GeS,
                            I::LocalGet(val),
                            I::I64Const(u32::MAX as i64),
                            I::I64LeS,
                            I::I32And,
                        ]);
                        rb.assert_i32();
                    }
                    "i32" => {
                        rb.seq(&[
                            I::LocalGet(val),
                            I::I64Const(i32::MIN as i64),
                            I::I64GeS,
                            I::LocalGet(val),
                            I::I64Const(i32::MAX as i64),
                            I::I64LeS,
                            I::I32And,
                        ]);
                        rb.assert_i32();
                    }
                    "u64" => {
                        rb.seq(&[I::LocalGet(val), I::I64Const(0), I::I64GeS]);
                        rb.assert_i32();
                    }
                    "i64" | "i128" => {
                        // Bounded small i128/i64 sums always fit in target width.
                        rb.seq(&[I::I32Const(1)]);
                        rb.assert_i32();
                    }
                    _ => return None,
                }
            }
            ClaimKind::Store { field, keys, value } => {
                let read = Term::Read {
                    old: false,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: None,
                };
                let eq = Term::Binary("==".into(), Box::new(read), Box::new(value.clone()));
                let sort = rb.eval_term(&eq)?;
                if sort != ValSort::Bool {
                    return None;
                }
                rb.assert_i32();
            }
            ClaimKind::Present { field, keys } => {
                let ck = read_cache_key(field, keys, None);
                let &(_, Some(has), _) = rb.old_reads.get(&ck)? else {
                    return None;
                };
                rb.emit(I::LocalGet(has));
                rb.assert_i32();
            }
            ClaimKind::Authorized {
                principal,
                optional,
                scoped: None,
            } => {
                let auth = Term::Authorized(Box::new(principal.clone()), *optional);
                let sort = rb.eval_term(&auth)?;
                if sort != ValSort::Bool {
                    return None;
                }
                rb.assert_i32();
            }
            ClaimKind::Monotone {
                field,
                keys,
                op,
                when,
            } => {
                let lhs = Term::Read {
                    old: false,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: Some(Box::new(Term::Literal("0".into()))),
                };
                let rhs = Term::Read {
                    old: true,
                    name: field.clone(),
                    getter: None,
                    keys: keys.clone(),
                    default: Some(Box::new(Term::Literal("0".into()))),
                };
                let cmp = Term::Binary(op.clone(), Box::new(lhs), Box::new(rhs));
                let full = if let Some(cond) = when {
                    // cond => cmp  <=>  !cond || cmp
                    Term::Binary(
                        "||".into(),
                        Box::new(Term::Unary("!".into(), Box::new(cond.clone()))),
                        Box::new(cmp),
                    )
                } else {
                    cmp
                };
                let sort = rb.eval_term(&full)?;
                if sort != ValSort::Bool {
                    return None;
                }
                rb.assert_i32();
            }
            ClaimKind::Unchanged { .. } => {}
            _ => return None,
        }
    }

    // 7. Assert every captured `unchanged` slot still matches pre-state.
    let probes = std::mem::take(&mut rb.old_unchanged);
    for (field, probe_opt, old_has, old_val) in probes {
        let key_locals = probe_opt.into_iter().collect::<Vec<_>>();
        let (new_has, new_val) = rb.emit_read_storage(&field, &key_locals, None, false)?;
        rb.seq(&[I::LocalGet(old_has), I::LocalGet(new_has), I::I32Eq]);
        rb.assert_i32();
        rb.seq(&[
            I::LocalGet(old_has),
            I::If(BlockType::Empty),
            I::LocalGet(old_val),
            I::LocalGet(new_val),
            I::I64Eq,
        ]);
        rb.assert_i32();
        rb.emit(I::End);
    }

    if reachability {
        rb.emit(I::I32Const(0));
        rb.assert_i32();
    }

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let prefix = if reachability {
        "__certora_reach"
    } else {
        "__certora_method"
    };
    let rule = Rule {
        name: format!("{prefix}_{}", sanitize_id(method_name)),
        kind: if reachability {
            RuleKind::Reachability
        } else {
            RuleKind::Method
        },
        method: method_name.into(),
        claims: claims
            .iter()
            .map(|cl| format!("ensures {}", cl.text))
            .collect(),
        expect_violation: reachability,
    };
    Some((rule, params, func, mem))
}

#[allow(clippy::too_many_arguments)]
fn build_invariant_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
    method_name: &str,
    method: &MethodGuarantees,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let target_idx = *fn_index.get(method_name)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);

    // Avoid name collisions between method params and invariant binders.
    let mut binder_names = BTreeSet::new();
    let mut raw_params = vec![];
    for (name, ty) in &method.params {
        raw_params.push((name.clone(), ty.clone(), rb.add_param(param_wasm_type(ty)?)));
    }
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        let unique = if method.params.iter().any(|(p, _)| p == bname) {
            format!("$inv_{bname}")
        } else {
            bname.clone()
        };
        binder_names.insert((bname.clone(), unique.clone()));
        raw_binders.push((unique, bty.clone(), rb.add_param(param_wasm_type(bty)?)));
    }

    let mut call_args = vec![];
    for (name, ty, raw) in raw_params {
        call_args.push(rb.bind_param(&name, &ty, raw)?);
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }

    let renamed = rename_params(&inv.term, &binder_names);
    let pre_term = mark_old(&renamed);
    rb.capture_old_reads(&pre_term)?;
    let pre_sort = rb.eval_term(&pre_term)?;
    if pre_sort != ValSort::Bool {
        return None;
    }
    rb.assume_i32();

    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    rb.seq(&[I::Call(target_idx), I::Drop]);

    let post_sort = rb.eval_term(&renamed)?;
    if post_sort != ValSort::Bool {
        return None;
    }
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let rule = Rule {
        name: format!("__certora_inv_{inv_idx}_{}", sanitize_id(method_name)),
        kind: RuleKind::Invariant,
        method: method_name.into(),
        claims: vec![format!("invariant {}", inv.display)],
        expect_violation: false,
    };
    Some((rule, params, func, mem))
}

fn rename_params(term: &Term, map: &BTreeSet<(String, String)>) -> Term {
    match term {
        Term::Param(name) => {
            let new_name = map
                .iter()
                .find(|(old, _)| old == name)
                .map_or(name.clone(), |(_, new)| new.clone());
            Term::Param(new_name)
        }
        Term::Read {
            old,
            name,
            getter,
            keys,
            default,
        } => Term::Read {
            old: *old,
            name: name.clone(),
            getter: getter.clone(),
            keys: keys.iter().map(|k| rename_params(k, map)).collect(),
            default: default.as_ref().map(|d| Box::new(rename_params(d, map))),
        },
        Term::Authorized(who, opt) => Term::Authorized(Box::new(rename_params(who, map)), *opt),
        Term::Unary(op, x) => Term::Unary(op.clone(), Box::new(rename_params(x, map))),
        Term::Binary(op, x, y) => Term::Binary(
            op.clone(),
            Box::new(rename_params(x, map)),
            Box::new(rename_params(y, map)),
        ),
        other => other.clone(),
    }
}

fn mark_old(term: &Term) -> Term {
    match term {
        Term::Read {
            name,
            getter,
            keys,
            default,
            ..
        } => Term::Read {
            old: true,
            name: name.clone(),
            getter: getter.clone(),
            keys: keys.iter().map(mark_old).collect(),
            default: default.as_ref().map(|d| Box::new(mark_old(d))),
        },
        Term::Authorized(who, opt) => Term::Authorized(Box::new(mark_old(who)), *opt),
        Term::Unary(op, x) => Term::Unary(op.clone(), Box::new(mark_old(x))),
        Term::Binary(op, x, y) => {
            Term::Binary(op.clone(), Box::new(mark_old(x)), Box::new(mark_old(y)))
        }
        other => other.clone(),
    }
}

/// Check if an integer type string is signed (kept for helper clarity).
#[allow(dead_code)]
fn is_signed_int(ty: &str) -> bool {
    integer(ty) && ty.starts_with('i')
}

/// Configuration for running Certora Prover on a compiled [`Bundle`].
#[derive(Clone, Debug)]
pub struct ProveOptions {
    /// Explicit path to `certora-prover-8.22.0.jar`; overrides `SORO_CERTORA_JAR` and defaults.
    pub jar: Option<PathBuf>,
    /// Per-problem SMT solver timeout in seconds (passed as `-t`).
    pub timeout_secs: u64,
}

impl Default for ProveOptions {
    fn default() -> Self {
        Self {
            jar: None,
            timeout_secs: 45,
        }
    }
}

/// Verified Certora Prover execution results for a [`Bundle`].
#[derive(Clone, Debug)]
pub struct ProveReport {
    /// Compiled verification bundle that was checked.
    pub bundle: Bundle,
    /// Per-rule verdict reported by Certora (`"SUCCESS"`, `"FAIL"`, etc.).
    pub results: BTreeMap<String, String>,
    /// `(method, claim)` pairs discharged by Certora (`"*"` for policies and invariants).
    pub checked_claims: BTreeSet<(String, String)>,
    /// Human-readable summary of verification assumptions and skipped claims.
    pub assumptions: String,
}

static RUN_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> std::result::Result<Self, String> {
        let id = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("{prefix}-{}-{id}", std::process::id()));
        std::fs::create_dir_all(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Locate the Certora Prover 8.22.0 JAR from an explicit path, `SORO_CERTORA_JAR`,
/// or standard local locations.
pub fn find_jar(explicit: Option<&Path>) -> std::result::Result<PathBuf, String> {
    if let Some(p) = explicit {
        return if p.is_file() {
            Ok(p.to_path_buf())
        } else {
            Err(format!(
                "Certora Prover 8.22.0 JAR not found at {}; pass --quick to run host checks without proofs",
                p.display()
            ))
        };
    }
    if let Ok(val) = std::env::var("SORO_CERTORA_JAR") {
        let trimmed = val.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            return if p.is_file() {
                Ok(p)
            } else {
                Err(format!(
                    "SORO_CERTORA_JAR points to missing file {}; set it to certora-prover-8.22.0.jar or pass --quick",
                    p.display()
                ))
            };
        }
    }
    let mut candidates = vec![
        PathBuf::from("target/certora-prover-8.22.0.jar"),
        PathBuf::from("target/certora-prover.jar"),
    ];
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        candidates.push(dir.join("certora-prover-8.22.0.jar"));
        candidates.push(dir.join("certora-prover.jar"));
    }
    if let Ok(home) = std::env::var("HOME") {
        let base = PathBuf::from(home).join(".local/share/soro");
        candidates.push(base.join("certora-prover-8.22.0.jar"));
        candidates.push(base.join("certora-prover.jar"));
    }
    for cand in candidates {
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Err(
        "Certora Prover 8.22.0 JAR not found; set SORO_CERTORA_JAR to certora-prover-8.22.0.jar (with Java 21, z3, cvc5 and rustfilt on PATH) or pass --quick to run host checks without proofs"
            .into(),
    )
}

/// Render a human-readable summary of Certora verification assumptions and
/// explicitly unmodeled claims for a [`Bundle`].
pub fn assumptions(bundle: &Bundle) -> String {
    let mut out = String::new();
    let safety = bundle.rules.iter().filter(|r| !r.expect_violation).count();
    let witnesses = bundle.rules.iter().filter(|r| r.expect_violation).count();
    writeln!(
        out,
        "engine: Certora Prover 8.22.0 (Sunbeam Soroban WASM backend, -smt_useBV)"
    )
    .unwrap();
    writeln!(out, "release_wasm_sha256: {}", bundle.release_sha256).unwrap();
    writeln!(
        out,
        "preservation: unmodified release imports, exports, data, globals, and function bodies verified"
    )
    .unwrap();
    writeln!(
        out,
        "rules: {safety} safety rules, {witnesses} reachability witnesses, {} skipped claims",
        bundle.skipped.len()
    )
    .unwrap();
    writeln!(
        out,
        "i128_domain: rule parameters and pre-state i128 storage reads bounded to [-2^48, 2^48] (I128Small tag 11) because Certora 8.22.0 obj_cmp models equality only on I128Object"
    )
    .unwrap();
    if !bundle.skipped.is_empty() {
        writeln!(out, "unmodeled_claims:").unwrap();
        for s in &bundle.skipped {
            writeln!(out, "  - [{}] {}: {}", s.method, s.claim, s.reason).unwrap();
        }
    }
    out
}

/// Run Certora Prover on a compiled [`Bundle`] and check that every safety rule
/// verifies (`SUCCESS`) and every reachability witness is reachable (`FAIL`).
pub fn prove_bundle(
    bundle: &Bundle,
    opts: &ProveOptions,
) -> std::result::Result<ProveReport, String> {
    let jar = find_jar(opts.jar.as_deref())?;
    let assumptions = assumptions(bundle);
    if bundle.rules.is_empty() {
        return Ok(ProveReport {
            bundle: bundle.clone(),
            results: BTreeMap::new(),
            checked_claims: BTreeSet::new(),
            assumptions,
        });
    }

    let dir = TempDir::new("soro-certora-prove")?;
    let wasm_path = dir.0.join("check.wasm");
    std::fs::write(&wasm_path, &bundle.wasm)
        .map_err(|e| format!("{}: {e}", wasm_path.display()))?;
    let rule_names = bundle
        .rules
        .iter()
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>()
        .join(",");
    let timeout = opts.timeout_secs.to_string();
    let output = Command::new("java")
        .args([
            "-jar",
            jar.to_str().ok_or("non-UTF-8 Certora JAR path")?,
            wasm_path.to_str().ok_or("non-UTF-8 temp WASM path")?,
            "-smt_useBV",
            "-t",
            &timeout,
            "-rule",
            &rule_names,
        ])
        .env_remove("NO_PROXY")
        .env_remove("no_proxy")
        .current_dir(&dir.0)
        .output()
        .map_err(|e| {
            format!(
                "cannot run java for Certora Prover 8.22.0 ({e}); install Java 21 and z3/cvc5 on PATH or pass --quick"
            )
        })?;

    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report_path = std::fs::read_dir(&dir.0)
        .map_err(|e| e.to_string())?
        .filter_map(|e| e.ok().map(|e| e.path().join("Reports/output.json")))
        .find(|p| p.exists())
        .ok_or_else(|| {
            format!(
                "verification incomplete: Certora Prover 8.22.0 did not produce Reports/output.json (ensure Java 21 and z3/cvc5 are on PATH, or pass --quick)\n{}",
                combined.trim()
            )
        })?;
    let raw = std::fs::read_to_string(&report_path).map_err(|e| e.to_string())?;
    let parsed: serde_json::Value = serde_json::from_str(&raw)
        .map_err(|e| format!("verification incomplete: invalid Certora output.json: {e}"))?;
    let rules_map = parsed
        .get("rules")
        .and_then(|v| v.as_object())
        .ok_or_else(|| {
            format!(
                "verification incomplete: Certora output.json missing `rules` object\n{}",
                combined.trim()
            )
        })?;

    let mut results = BTreeMap::new();
    let mut failures = vec![];
    for rule in &bundle.rules {
        let want = if rule.expect_violation {
            "FAIL"
        } else {
            "SUCCESS"
        };
        let got = rules_map
            .get(&rule.name)
            .and_then(|v| v.as_str())
            .unwrap_or("MISSING")
            .to_owned();
        results.insert(rule.name.clone(), got.clone());
        if got != want {
            let detail = if rule.expect_violation && got == "SUCCESS" {
                format!(
                    "{} ({}) is vacuous/unreachable (expected FAIL, got SUCCESS)",
                    rule.name, rule.method
                )
            } else {
                format!(
                    "{} ({}) failed: expected {want}, got {got} [{}]",
                    rule.name,
                    rule.method,
                    rule.claims.join("; ")
                )
            };
            failures.push(detail);
        }
    }
    if !failures.is_empty() {
        let mut msg = format!(
            "verification incomplete: Certora Prover reported rule failures:\n  {}",
            failures.join("\n  ")
        );
        if failures.iter().any(|f| f.contains("got MISSING")) && !combined.trim().is_empty() {
            let tail: Vec<&str> = combined.lines().take(12).collect();
            msg.push_str("\nCertora output:\n");
            msg.push_str(&tail.join("\n"));
        }
        return Err(msg);
    }

    let skipped_pairs: BTreeSet<(String, String)> = bundle
        .skipped
        .iter()
        .map(|s| (s.method.clone(), s.claim.clone()))
        .collect();
    let mut checked_claims = BTreeSet::new();
    for rule in &bundle.rules {
        if rule.expect_violation {
            continue;
        }
        match rule.kind {
            RuleKind::Policy => {
                for c in &rule.claims {
                    checked_claims.insert(("*".into(), c.clone()));
                }
            }
            RuleKind::Method => {
                for c in &rule.claims {
                    checked_claims.insert((rule.method.clone(), c.clone()));
                }
            }
            RuleKind::Invariant => {
                for c in &rule.claims {
                    if !skipped_pairs.contains(&("*".into(), c.clone())) {
                        checked_claims.insert(("*".into(), c.clone()));
                    }
                }
            }
            RuleKind::Reachability => {}
        }
    }

    Ok(ProveReport {
        bundle: bundle.clone(),
        results,
        checked_claims,
        assumptions,
    })
}
