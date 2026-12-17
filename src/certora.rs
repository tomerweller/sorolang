//! Compile Soro guarantees directly into Certora Prover WASM rules attached to
//! the unmodified compiled contract module.
use crate::{
    Result,
    guarantees::{
        self, Claim, ClaimKind, ClaimOrigin, Guarantees, Invariant, MethodGuarantees,
        PolicyGuarantee,
    },
    ir::{Kind, Typed, integer},
    spec::{RuleValue, Scenario, Term},
    syntax::{Contract, Expr, RuleGoal, RuleStep, Storage},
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
mod arithmetic;

// A serde_json::Value silently keeps the last verdict for a repeated key.
// Require unique names while the deserializer can still see every entry.
fn verdicts(raw: &str) -> serde_json::Result<BTreeMap<String, String>> {
    use serde::de::{Deserializer, Error, MapAccess, Visitor};

    #[derive(serde::Deserialize)]
    struct Report {
        #[serde(deserialize_with = "unique_rules")]
        rules: BTreeMap<String, String>,
    }

    fn unique_rules<'de, D: Deserializer<'de>>(
        de: D,
    ) -> std::result::Result<BTreeMap<String, String>, D::Error> {
        struct Rules;
        impl<'de> Visitor<'de> for Rules {
            type Value = BTreeMap<String, String>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a map of unique rule names to verdicts")
            }

            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Self::Value, M::Error> {
                let mut rules = BTreeMap::new();
                while let Some((name, status)) = map.next_entry::<String, String>()? {
                    if rules.insert(name.clone(), status).is_some() {
                        return Err(M::Error::custom(format!("duplicate rule verdict: {name}")));
                    }
                }
                Ok(rules)
            }
        }
        de.deserialize_map(Rules)
    }

    // serde also accepts positional arrays for derived structs.
    if !raw.trim_start().starts_with('{') {
        return Err(serde_json::Error::custom("expected a report object"));
    }
    Ok(serde_json::from_str::<Report>(raw)?.rules)
}

#[test]
fn ambiguous_verdicts_are_not_proof() {
    for raw in [
        r#"{"rules":{"f":"FAIL","f":"SUCCESS"}}"#,
        r#"{"rules":{"f":"FAIL","\u0066":"SUCCESS"}}"#,
        r#"{"rules":{"f":"FAIL"},"rules":{"f":"SUCCESS"}}"#,
        r#"[{"f":"SUCCESS"}]"#,
        r#"{"rules":{"f":null}}"#,
        r#"{"rules":[]}"#,
        "{}",
    ] {
        assert!(verdicts(raw).is_err(), "{raw}");
    }
    let report = r#"{"metadata":{},"rules":{"f":"SUCCESS","witness":"FAIL"}}"#;
    let rules = verdicts(report).unwrap();
    assert_eq!(rules["f"], "SUCCESS");
    assert_eq!(rules["witness"], "FAIL");
}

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
    /// Reachability witness (native satisfy or a deliberate failed assertion).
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
    /// True when omitting this claim must fail verification (explicit specs,
    /// module policies, and non-inferred invariants).
    pub required: bool,
}

/// Overall proof coverage status returned by [`prove_bundle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProofStatus {
    /// Every guarantee claim was compiled and proven with zero omissions.
    Checked,
    /// All safety rules, reachability witnesses, and required specs/policies
    /// passed, but some inferred or host-only claims remain unmodeled in Certora 8.22.0.
    Partial,
}

impl ProofStatus {
    /// Canonical lowercase status string for JSON reports and CLI output.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Checked => "checked",
            Self::Partial => "partial",
        }
    }
}

/// Compiler-generated verification module. Its bytes, claims and expected
/// outcomes are read-only so a caller cannot drop rules before verification.
///
/// ```compile_fail
/// fn suppress(bundle: &mut soro::certora::Bundle) {
///     bundle.skipped.clear();
/// }
/// ```
#[derive(Clone, Debug)]
pub struct Bundle {
    pub(crate) wasm: Vec<u8>,
    pub(crate) release_sha256: String,
    pub(crate) rules: Vec<Rule>,
    pub(crate) skipped: Vec<SkippedClaim>,
}

impl Bundle {
    /// Verification WASM with relocated calls and appended rules.
    pub fn wasm(&self) -> &[u8] {
        &self.wasm
    }

    /// SHA-256 hex digest of the unmodified release WASM.
    pub fn release_sha256(&self) -> &str {
        &self.release_sha256
    }

    /// Compiled Certora rules exported by `wasm`.
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Claims omitted from `wasm` with concrete reasons.
    pub fn skipped(&self) -> &[SkippedClaim] {
        &self.skipped
    }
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
    satisfy_fn: Option<u32>,
    assert_fn: u32,
    assume_fn: u32,
    is_auth_fn: u32,
    map_get_fn: Option<u32>,
    has_data_fn: u32,
    get_data_fn: u32,
    obj_cmp_fn: u32,
    vec_from_mem_fn: u32,
    sym_from_mem_fn: u32,
    u64_to_val_fn: u32,
    i64_to_val_fn: u32,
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
    call_results: BTreeSet<u32>,
    /// Pre-state cached `old(...)` reads keyed by `(field, keys, default)`.
    old_reads: BTreeMap<OldReadKey, OldReadSlot>,
    old_presence: BTreeMap<OldReadKey, u32>,
    old_addresses: BTreeMap<(String, String), (u32, u32)>,
    /// Pre-state cached `unchanged` probes `(has_local, val_local, key_local_opt)`.
    old_unchanged: Vec<(String, Option<u32>, u32, u32)>,
    result_local: Option<(u32, String)>,
    /// Accumulated `i32` (0/1) flag for internal checks (post-state tag checks,
    /// bare storage presence, and integer overflow checks) folded into each
    /// top-level claim's single `CERTORA_assert_c`.
    checks_ok: Option<u32>,
    checks_dirty: bool,
    require_i128_closure: bool,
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
            call_results: BTreeSet::new(),
            old_reads: BTreeMap::new(),
            old_presence: BTreeMap::new(),
            old_addresses: BTreeMap::new(),
            old_unchanged: vec![],
            result_local: None,
            checks_ok: None,
            checks_dirty: false,
            require_i128_closure: false,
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

    /// Initialize internal check accumulation before evaluating a top-level
    /// claim or invariant term so all tag/presence/overflow checks fold into
    /// a single assertion or assumption.
    fn begin_checks(&mut self) {
        let ok = match self.checks_ok {
            Some(local) => local,
            None => {
                let local = self.local(ValType::I32);
                self.checks_ok = Some(local);
                local
            }
        };
        self.seq(&[I::I32Const(1), I::LocalSet(ok)]);
        self.checks_dirty = false;
    }

    /// Fold an `i32` (0/1) internal soundness check on top of the stack into
    /// `checks_ok` without emitting an extra `CERTORA_assert_c`.
    fn record_check(&mut self) {
        let ok = self
            .checks_ok
            .expect("begin_checks must be called before eval_term");
        self.checks_dirty = true;
        self.seq(&[I::LocalGet(ok), I::I32And, I::LocalSet(ok)]);
    }

    /// Assert the `i32` claim condition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    fn assert_claim_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assert_i32();
    }

    /// Assume the `i32` precondition on top of the stack conjoined with any
    /// internal checks recorded during its evaluation.
    fn assume_with_checks_i32(&mut self) {
        if self.checks_dirty {
            let ok = self.checks_ok.expect("checks_ok initialized");
            self.seq(&[I::LocalGet(ok), I::I32And]);
            self.checks_dirty = false;
        }
        self.assume_i32();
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
                if ty == "MuxedAddress" {
                    self.seq(&[
                        I::LocalGet(raw_param),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(78),
                        I::I64Eq,
                        I::I32Or,
                    ]);
                }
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
                    I::LocalGet(raw_param),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(74),
                    I::I64Eq,
                    I::I32Or,
                ]);
                self.assume_i32();
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "i128" => {
                self.emit_assume_small_i128(raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            "u64" | "i64" => {
                self.assume_integer_tag(ty, raw_param);
                self.seq(&[I::LocalGet(raw_param), I::LocalSet(val)]);
            }
            _ => return None,
        }
        self.param_vals.insert(name.into(), (val, ty.into()));
        Some(val)
    }

    // Both immediate and object encodings occur on the real Soroban host.
    fn assume_integer_tag(&mut self, ty: &str, local: u32) {
        let (small, object) = if ty == "u64" { (6, 64) } else { (7, 65) };
        for tag in [small, object] {
            self.seq(&[
                I::LocalGet(local),
                I::I64Const(255),
                I::I64And,
                I::I64Const(tag),
                I::I64Eq,
            ]);
        }
        self.emit(I::I32Or);
        self.assume_i32();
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
            "u64" | "i64" => {
                self.assume_integer_tag(ty, local);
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

    fn storage_indices(&mut self, st: &Storage, keys: &[Term]) -> Option<Vec<u32>> {
        if keys.len() != st.indices.len() {
            return None;
        }
        keys.iter()
            .zip(&st.indices)
            .map(|(key, ty)| {
                if let Term::Literal(lit) = key {
                    // Encode the declared ledger key, not the mathematical
                    // integer representation used by spec comparisons.
                    let word = Self::encode_literal_val(lit, val_sort(ty)?)?;
                    let local = self.local(ValType::I64);
                    self.seq(&[I::I64Const(word), I::LocalSet(local)]);
                    Some(local)
                } else {
                    self.eval_key_val(key)
                }
            })
            .collect()
    }

    // The host model starts with arbitrary storage. A constructor success
    // witness must not be supplied by a pre-existing entry. Follow typed
    // helper calls, carrying the original tagged arguments and literals
    // through aliases, and fail closed on any unresolvable storage read key.
    fn fresh_constructor(&mut self, args: &[u32]) -> Option<()> {
        #[derive(Clone, Ord, PartialOrd, Eq, PartialEq)]
        enum SlotArg {
            Local(u32),
            Literal(String),
        }

        let c = self.contract;
        let mut pending = vec![(
            "__constructor",
            args.iter()
                .copied()
                .map(|a| Some(SlotArg::Local(a)))
                .collect::<Vec<_>>(),
        )];
        let mut seen = BTreeSet::new();
        let mut slots: BTreeSet<(&str, Vec<SlotArg>)> = BTreeSet::new();
        while let Some((name, actual)) = pending.pop() {
            if !seen.insert((name, actual.clone())) {
                continue;
            }
            if seen.len() > 1024 {
                return None;
            }
            let f = c.functions.iter().find(|f| f.name == name)?;
            let mut env: BTreeMap<&str, Option<SlotArg>> = f
                .params
                .iter()
                .zip(actual)
                .map(|((name, _), val)| (name.as_str(), val))
                .collect();
            for stmt in &f.body {
                let resolve = |e: &Expr| -> Option<SlotArg> {
                    if e.info.as_ref()?.kind != Kind::Value {
                        return None;
                    }
                    if let Some(bound) = env.get(e.op.as_str()) {
                        return bound.clone();
                    }
                    if matches!(e.op.as_str(), "true" | "false")
                        || e.op
                            .starts_with(|ch: char| ch.is_ascii_digit() || ch == '-')
                    {
                        return Some(SlotArg::Literal(e.op.clone()));
                    }
                    None
                };
                let mut exprs: Vec<_> = stmt.args.iter().collect();
                while let Some(e) = exprs.pop() {
                    exprs.extend(&e.args);
                    match e.info.as_ref().map(|i| i.kind) {
                        Some(Kind::Read) => {
                            let field = e.op.trim_start_matches('#');
                            slots.insert((
                                field,
                                e.args.iter().map(resolve).collect::<Option<Vec<_>>>()?,
                            ));
                        }
                        Some(Kind::LocalCall) => pending.push((
                            e.op.trim_start_matches('@'),
                            e.args.iter().map(resolve).collect(),
                        )),
                        _ => {}
                    }
                }
                if stmt.op == "extend" && stmt.name != "instance" {
                    slots.insert((
                        stmt.name.as_str(),
                        stmt.args[..stmt.args.len() - 2]
                            .iter()
                            .map(resolve)
                            .collect::<Option<Vec<_>>>()?,
                    ));
                }
                if stmt.op == "let" {
                    env.insert(&stmt.name, resolve(&stmt.args[0]));
                }
            }
        }
        for (field, key_args) in &slots {
            let st = c.storage.get(*field)?;
            if key_args.len() != st.indices.len() {
                return None;
            }
            let key_locals = key_args
                .iter()
                .zip(&st.indices)
                .map(|(arg, ty)| match arg {
                    SlotArg::Local(local) => Some(*local),
                    SlotArg::Literal(lit) => {
                        let raw = lit.strip_suffix(ty.as_str()).unwrap_or(lit);
                        let word = Self::encode_literal_val(raw, val_sort(ty)?)?;
                        let local = self.local(ValType::I64);
                        self.seq(&[I::I64Const(word), I::LocalSet(local)]);
                        Some(local)
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let key = self.emit_storage_key(st, &key_locals)?;
            self.seq(&[
                I::LocalGet(key),
                I::I64Const(st.class),
                I::Call(self.imp.has_data_fn),
                I::I64Eqz,
            ]);
            self.assume_i32();
        }
        for (field, st) in &c.storage {
            if st.indices.is_empty()
                && !slots.contains(&(field.as_str(), vec![]))
                && let Some(key) = self.emit_storage_key(st, &[])
            {
                self.seq(&[
                    I::LocalGet(key),
                    I::I64Const(st.class),
                    I::Call(self.imp.has_data_fn),
                    I::I64Eqz,
                ]);
                self.assume_i32();
            }
        }
        Some(())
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
    fn presence(&mut self, name: &str, keys: &[Term]) -> Option<()> {
        let st = self.contract.storage.get(name)?;
        let indices = self.storage_indices(st, keys)?;
        let key = self.emit_storage_key(st, &indices)?;
        self.seq(&[
            I::LocalGet(key),
            I::I64Const(st.class),
            I::Call(self.imp.has_data_fn),
            I::I32WrapI64,
        ]);
        Some(())
    }

    fn address_field(&mut self, storage: &str, field: &str, before: bool) -> Option<(u32, u32)> {
        let (has, map) = self.emit_read_storage(storage, &[], None, false)?;
        let address = self.local(ValType::I64);
        self.seq(&[
            I::LocalGet(has),
            I::If(BlockType::Empty),
            I::LocalGet(map),
            I::I64Const(255),
            I::I64And,
            I::I64Const(76),
            I::I64Eq,
        ]);
        if before {
            self.assume_i32();
        } else {
            self.record_check();
        }
        self.emit(I::LocalGet(map));
        self.emit_symbol(field)?;
        self.seq(&[I::Call(self.imp.map_get_fn?), I::LocalSet(address)]);
        if before {
            self.emit_assume_stored_valid("Address", address);
        } else {
            self.seq(&[
                I::LocalGet(address),
                I::I64Const(255),
                I::I64And,
                I::I64Const(77),
                I::I64Eq,
            ]);
            self.record_check();
        }
        self.emit(I::End);
        Some((has, address))
    }

    fn capture_old_reads(&mut self, term: &Term) -> Option<()> {
        match term {
            Term::If(c, a, b) => {
                self.capture_old_reads(c)?;
                self.capture_old_reads(a)?;
                self.capture_old_reads(b)
            }
            Term::Present { old, name, keys } => {
                for k in keys {
                    self.capture_old_reads(k)?;
                }
                let key = read_cache_key(name, keys, None);
                if *old && !self.old_presence.contains_key(&key) {
                    self.presence(name, keys)?;
                    let has = self.local(ValType::I32);
                    self.emit(I::LocalSet(has));
                    self.old_presence.insert(key, has);
                }
                Some(())
            }
            Term::AddressField { .. } => Some(()),
            Term::OldAddressField { storage, field } => {
                let key = (storage.clone(), field.clone());
                if self.old_addresses.contains_key(&key) {
                    return Some(());
                }
                let snapshot = self.address_field(storage, field, true)?;
                self.old_addresses.insert(key, snapshot);
                Some(())
            }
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
                let key_locals = self.storage_indices(st, keys)?;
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

    fn immediate_i128_param(&self, name: &str) -> Option<u32> {
        let (local, ty) = self.param_vals.get(name)?;
        (ty == "i128" && !self.call_results.contains(local)).then_some(*local)
    }

    // Each immediate i128 has a signed 56-bit payload. With at most 128
    // leaves, every +/- subtree has magnitude <= 2^62, even before applying
    // the tighter input bound. Do not include optional reads (presence
    // check), post-state values or call results (may be full-width objects).
    fn small_sum(&self, t: &Term, ops: &mut Vec<I<'static>>, budget: &mut usize) -> Option<()> {
        let local = match t {
            Term::Binary(op, a, b) if matches!(op.as_str(), "+" | "-") => {
                self.small_sum(a, ops, budget)?;
                self.small_sum(b, ops, budget)?;
                ops.push(if op == "+" { I::I64Add } else { I::I64Sub });
                return Some(());
            }
            Term::Read {
                old: true,
                name,
                keys,
                default,
                ..
            } => {
                let key = read_cache_key(name, keys, default.as_deref());
                let &(val, None, ValSort::I128) = self.old_reads.get(&key)? else {
                    return None;
                };
                val
            }
            Term::Param(name) => self.immediate_i128_param(name)?,
            _ => return None,
        };
        *budget = budget.checked_sub(1)?;
        ops.extend([I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
        Some(())
    }

    /// Evaluate a `Term` into a decoded value on the WASM stack:
    /// - `Bool`: `i32` (0 or 1)
    /// - integers: four base-2^32 digits and a sign word (see arithmetic)
    /// - `Address`: tagged `i64` Val
    fn eval_term(&mut self, term: &Term) -> Option<ValSort> {
        match term {
            Term::OldAddressField { .. } | Term::AddressField { .. } => None, // Only valid inside authorized.
            Term::Present { old, name, keys } => {
                if *old {
                    let has = *self.old_presence.get(&read_cache_key(name, keys, None))?;
                    self.emit(I::LocalGet(has));
                } else {
                    self.presence(name, keys)?;
                }
                Some(ValSort::Bool)
            }
            Term::If(c, a, b) => {
                // Select lazily: checks from an unselected arm must not fire.
                self.eval_term(c)?;
                self.emit(I::If(BlockType::Empty));
                let sort = self.eval_term(a)?;
                if is_int_sort(sort) {
                    let words = self.pop_integer();
                    self.emit(I::Else);
                    self.eval_term(b)?;
                    for w in words.iter().rev() {
                        self.emit(I::LocalSet(*w));
                    }
                    self.emit(I::End);
                    self.load_integer(words);
                    Some(ValSort::I128)
                } else {
                    let out = self.local(if sort == ValSort::Bool {
                        ValType::I32
                    } else {
                        ValType::I64
                    });
                    self.seq(&[I::LocalSet(out), I::Else]);
                    self.eval_term(b)?;
                    self.seq(&[I::LocalSet(out), I::End, I::LocalGet(out)]);
                    Some(sort)
                }
            }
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
                    let (negative, n) = arithmetic::literal(lit)?;
                    self.push_integer(negative, n);
                    Some(ValSort::I128)
                }
            },
            Term::Param(name) => {
                let (local, ty) = self.param_vals.get(name)?.clone();
                let sort = val_sort(&ty)?;
                // A scenario binding may hold an object returned by a prior call.
                self.decode_val_local(local, sort, !self.call_results.contains(&local));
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
                        self.record_check();
                    }
                    self.decode_val_local(val, sort, true);
                    Some(sort)
                } else {
                    let key_locals = self.storage_indices(st, keys)?;
                    let def_val = match default.as_deref() {
                        Some(Term::Literal(lit)) => Some(Self::encode_literal_val(lit, sort)?),
                        Some(_) => return None,
                        None => None,
                    };
                    let (has, val) = self.emit_read_storage(name, &key_locals, def_val, false)?;
                    if default.is_none() {
                        self.emit(I::LocalGet(has));
                        self.record_check();
                    }
                    if self.require_i128_closure && sort == ValSort::I128 {
                        self.seq(&[
                            I::LocalGet(val),
                            I::I64Const(255),
                            I::I64And,
                            I::I64Const(11),
                            I::I64Eq,
                        ]);
                        self.record_check();
                        for (limit, cmp) in [
                            (-SMALL_I128_BOUND, I::I64GeS),
                            (SMALL_I128_BOUND, I::I64LeS),
                        ] {
                            self.seq(&[
                                I::LocalGet(val),
                                I::I64Const(8),
                                I::I64ShrS,
                                I::I64Const(limit),
                                cmp,
                            ]);
                            self.record_check();
                        }
                    }
                    self.decode_val_local(val, sort, false);
                    Some(sort)
                }
            }
            Term::Authorized(who, optional) => {
                let snapshot = match who.as_ref() {
                    Term::Read {
                        old: true,
                        name,
                        keys,
                        default: None,
                        ..
                    } if *optional => {
                        let ck = read_cache_key(name, keys, None);
                        let &(val, has, ValSort::Address) = self.old_reads.get(&ck)? else {
                            return None;
                        };
                        Some((has?, val))
                    }
                    Term::OldAddressField { storage, field } => {
                        Some(*self.old_addresses.get(&(storage.clone(), field.clone()))?)
                    }
                    Term::AddressField { storage, field } => {
                        Some(self.address_field(storage, field, false)?)
                    }
                    _ => None,
                };
                if let Some((has, val)) = snapshot {
                    let out = self.local(ValType::I32);
                    self.seq(&[
                        I::LocalGet(has),
                        I::If(BlockType::Empty),
                        I::LocalGet(val),
                        I::Call(self.imp.is_auth_fn),
                        I::I32WrapI64,
                        I::LocalSet(out),
                        I::Else,
                        I::I32Const(0),
                        I::LocalSet(out),
                        I::End,
                        I::LocalGet(out),
                    ]);
                    return Some(ValSort::Bool);
                }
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
                    "neg:" | "-" if is_int_sort(sort) => {
                        self.negate_integer();
                        Some(ValSort::I128)
                    }
                    _ => None,
                }
            }
            Term::Binary(op, lhs, rhs) => {
                if matches!(op.as_str(), "+" | "-") {
                    let mut sum = Vec::new();
                    let mut budget = 128;
                    if self.small_sum(term, &mut sum, &mut budget).is_some() {
                        self.ops.extend(sum);
                        self.extend_integer(ValSort::I128, None);
                        return Some(ValSort::I128);
                    }
                }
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
                    _ if is_int_sort(ls) && is_int_sort(rs) => self.integer_binary(op),
                    _ => None,
                }
            }
        }
    }

    fn decode_val_local(&mut self, local: u32, sort: ValSort, known_small: bool) {
        let mut high = None;
        match sort {
            ValSort::U32 => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(4), I::I32Eq]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrU]);
            }
            ValSort::I32 => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I32WrapI64, I::I32Const(5), I::I32Eq]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I64Const(32), I::I64ShrS]);
            }
            ValSort::U64 => {
                let out = self.local(ValType::I64);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(6),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::I64Const(8),
                    I::I64ShrU,
                    I::LocalSet(out),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(64),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.u64_to_val_fn),
                    I::LocalSet(out),
                ]);
                self.seq(&[I::Else, I::I64Const(0), I::LocalSet(out), I::I32Const(0)]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::I64 => {
                let out = self.local(ValType::I64);
                self.seq(&[
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(7),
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
                    I::I64Const(65),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.i64_to_val_fn),
                    I::LocalSet(out),
                    I::Else,
                    I::I64Const(0),
                    I::LocalSet(out),
                    I::I32Const(0),
                ]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::I128 if known_small => {
                self.seq(&[I::LocalGet(local), I::I64Const(8), I::I64ShrS]);
            }
            ValSort::I128 => {
                // Support both I128Small (tag 11) and I128Object (tag 69) returned by host math.
                let out = self.local(ValType::I64);
                let hi = self.local(ValType::I64);
                high = Some(hi);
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
                    I::LocalTee(out),
                    I::I64Const(63),
                    I::I64ShrS,
                    I::LocalSet(hi),
                    I::Else,
                    I::LocalGet(local),
                    I::I64Const(255),
                    I::I64And,
                    I::I64Const(69),
                    I::I64Eq,
                    I::If(BlockType::Empty),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_lo64_fn),
                    I::LocalSet(out),
                    I::LocalGet(local),
                    I::Call(self.imp.i128_hi64_fn),
                    I::LocalSet(hi),
                ]);
                self.seq(&[I::Else, I::I64Const(0), I::LocalSet(out), I::I32Const(0)]);
                self.record_check();
                self.seq(&[I::End, I::End, I::LocalGet(out)]);
            }
            ValSort::Bool => {
                if !known_small {
                    self.seq(&[I::LocalGet(local), I::I64Const(1), I::I64LeU]);
                    self.record_check();
                }
                self.seq(&[I::LocalGet(local), I::I32WrapI64]);
            }
            ValSort::Address => {
                if !known_small {
                    self.seq(&[
                        I::LocalGet(local),
                        I::I64Const(255),
                        I::I64And,
                        I::I64Const(77),
                        I::I64Eq,
                    ]);
                    self.record_check();
                }
                self.emit(I::LocalGet(local));
            }
        }
        if is_int_sort(sort) {
            self.extend_integer(sort, high);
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

const WIDE_ABI: &str = "Certora integer operands support u32, i32, u64, i64 and bounded i128; use host tests for u128, u256 or i256";

fn unsupported_integer(ty: &str) -> bool {
    integer(ty) && val_sort(ty).is_none()
}

fn uses_result(t: &Term) -> bool {
    match t {
        Term::Result => true,
        Term::If(c, a, b) => uses_result(c) || uses_result(a) || uses_result(b),
        Term::Present { keys, .. } => keys.iter().any(uses_result),
        Term::Unary(_, t) | Term::Authorized(t, _) => uses_result(t),
        Term::Binary(_, a, b) => uses_result(a) || uses_result(b),
        Term::Read { keys, default, .. } => {
            keys.iter().any(uses_result) || default.as_deref().is_some_and(uses_result)
        }
        _ => false,
    }
}

fn claim_support(c: &Contract, claim: &Claim) -> std::result::Result<(), &'static str> {
    match &claim.kind {
        ClaimKind::Predicate(t) => term_support(c, t),
        ClaimKind::Fits { ty, expr } => {
            if !matches!(ty.as_str(), "u32" | "i32" | "u64" | "i64" | "i128") {
                return Err(WIDE_ABI);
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
        ClaimKind::Authorized { scoped: None, .. } => {
            Err("is_auth proves the principal only, not invocation arguments or ordering")
        }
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
    if keys.len() != st.indices.len() {
        return Err("wrong number of storage indices");
    }
    for (k, ty) in keys.iter().zip(&st.indices) {
        match k {
            Term::Literal(lit) => {
                let sort = val_sort(ty).ok_or("unsupported storage index type")?;
                RuleBuilder::encode_literal_val(lit, sort)
                    .ok_or("storage index literal cannot be encoded at the declared key type")?;
            }
            Term::Param(_)
            | Term::Read {
                old: true,
                default: None,
                ..
            } => term_support(c, k)?,
            _ => return Err("computed storage index is not supported in Certora rules"),
        }
    }
    Ok(())
}

// Sunbeam exposes a permission bit, not a log of auth requests. A positive
// implication on successful return is meaningful; an unused permission is
// not evidence that the contract requested it.
fn contains_auth(t: &Term) -> bool {
    match t {
        Term::Authorized(..) => true,
        Term::If(c, a, b) => contains_auth(c) || contains_auth(a) || contains_auth(b),
        Term::Present { keys, .. } => keys.iter().any(contains_auth),
        Term::Unary(_, x) => contains_auth(x),
        Term::Binary(_, x, y) => contains_auth(x) || contains_auth(y),
        Term::Read { keys, default, .. } => {
            keys.iter().any(contains_auth) || default.as_deref().is_some_and(contains_auth)
        }
        _ => false,
    }
}

fn term_support(c: &Contract, term: &Term) -> std::result::Result<(), &'static str> {
    if !matches!(term, Term::Authorized(..)) && contains_auth(term) {
        return Err(
            "authorized must be a standalone positive implication; Sunbeam models permission, not requests",
        );
    }
    term_support_inner(c, term, false)
}

fn term_support_inner(
    c: &Contract,
    term: &Term,
    in_branch: bool,
) -> std::result::Result<(), &'static str> {
    match term {
        Term::Literal(lit) if !matches!(lit.as_str(), "true" | "false") => {
            arithmetic::literal(lit).ok_or("Certora integer literal magnitude exceeds 2^128 - 1; use a smaller literal or a host test")?;
            Ok(())
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => Ok(()),
        Term::OldAddressField { storage, .. } | Term::AddressField { storage, .. } => {
            storage_key_support(c, storage, &[])
        }
        Term::Present { name, keys, .. } => storage_key_support(c, name, keys),
        Term::If(cond, a, b) => {
            term_support_inner(c, cond, in_branch)?;
            term_support_inner(c, a, true)?;
            term_support_inner(c, b, true)
        }
        Term::Read {
            name,
            keys,
            default,
            ..
        } => {
            if in_branch && default.is_none() {
                return Err("bare storage read inside negation or disjunction not supported");
            }
            storage_key_support(c, name, keys)?;
            let st = c.storage.get(name).ok_or("unknown storage field")?;
            if unsupported_integer(&st.ty) {
                return Err(WIDE_ABI);
            }
            let sort =
                val_sort(&st.ty).ok_or("storage value type not supported in Certora rule")?;
            if let Some(d) = default {
                let Term::Literal(lit) = d.as_ref() else {
                    return Err("non-literal read_or default not supported in Certora rule");
                };
                RuleBuilder::encode_literal_val(lit, sort)
                    .ok_or("read_or default must fit the declared immediate storage type and its proof domain")?;
            }
            Ok(())
        }
        Term::Authorized(who, optional) => {
            if *optional
                && let Term::Read {
                    old: true,
                    name,
                    keys,
                    default: None,
                    ..
                } = who.as_ref()
            {
                storage_key_support(c, name, keys)?;
                let st = c.storage.get(name).ok_or("unknown storage field")?;
                if st.ty != "Address" {
                    return Err("authorized principal storage field must be Address");
                }
                return Ok(());
            }
            term_support_inner(c, who, in_branch)
        }
        Term::Unary(op, inner) => term_support_inner(c, inner, in_branch || op == "!"),
        Term::Binary(op, a, b) => {
            let branch = in_branch || op == "||";
            term_support_inner(c, a, branch)?;
            term_support_inner(c, b, branch)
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
    // Report consumers key evidence by method and statement. Identical typed
    // claims have already been merged; do not share credit across other rows.
    let mut identities = BTreeSet::new();
    for (method, claim, _) in guarantees.report_claims() {
        if !identities.insert((method.clone(), claim.clone())) {
            return Err(format!(
                "verification incomplete: ambiguous obligation [{method}] {claim}"
            ));
        }
    }
    // Sunbeam 8.22.0 assumes the searched vector has at most one element.
    // A witness on another branch cannot detect the paths it drops.
    let (module, name, _) = crate::abi::import("vec_first_index_of");
    if parsed
        .imports
        .iter()
        .any(|(m, n, _)| m == module && n == name)
    {
        return Err("verification incomplete: Sunbeam bounds vec_first_index_of to one element; cannot verify contains/index_of without a length proof".into());
    }
    let orig_import_count = parsed.imports.len() as u32;

    // Collect existing Soroban host imports so we never duplicate an import.
    let mut existing: BTreeMap<(String, String), u32> = BTreeMap::new();
    for (i, (m, n, _)) in parsed.imports.iter().enumerate() {
        existing.insert((m.clone(), n.clone()), i as u32);
    }

    let mut extra_imports: Vec<HarnessImport> = vec![];
    let mut incompatible_import = None;
    let mut ensure_import =
        |m: &str, n: &str, params: Vec<ValType>, results: Vec<ValType>| -> u32 {
            if let Some(&idx) = existing.get(&(m.into(), n.into())) {
                if let Some((_, _, ty)) = parsed.imports.get(idx as usize) {
                    let (p, r) = &parsed.types[*ty as usize];
                    if *p != params || *r != results {
                        incompatible_import = Some(format!("signature mismatch for {m}.{n}"));
                    }
                }
                return idx;
            }
            let idx = orig_import_count + extra_imports.len() as u32;
            extra_imports.push((m.into(), n.into(), params, results));
            existing.insert((m.into(), n.into()), idx);
            idx
        };

    let (u64_m, u64_n, _) = crate::abi::import("obj_to_u64");
    let (i64_m, i64_n, _) = crate::abi::import("obj_to_i64");
    let (map_m, map_n, _) = crate::abi::import("map_get");
    let imp = Imports {
        map_get_fn: (!c.records.is_empty())
            .then(|| ensure_import(map_m, map_n, vec![ValType::I64; 2], vec![ValType::I64])),
        satisfy_fn: (!guarantees.rules.is_empty())
            .then(|| ensure_import("env", "CERTORA_satisfy_c", vec![ValType::I32], vec![])),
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
        u64_to_val_fn: ensure_import(u64_m, u64_n, vec![ValType::I64], vec![ValType::I64]),
        i64_to_val_fn: ensure_import(i64_m, i64_n, vec![ValType::I64], vec![ValType::I64]),
        i128_lo64_fn: ensure_import("i", "7", vec![ValType::I64], vec![ValType::I64]),
        i128_hi64_fn: ensure_import("i", "8", vec![ValType::I64], vec![ValType::I64]),
    };
    if let Some(error) = incompatible_import {
        return Err(error);
    }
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
    let mut rule_bodies: Vec<HarnessRule> = vec![];
    let mut rule_data: Vec<u8> = vec![];
    let mut rule_symbols: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = vec![];
    let mut needs_memory = false;

    // Named scenarios have independent assumptions. Never apply them to an
    // inferred method rule, a policy or an invariant.
    for (name, scenario) in &guarantees.rules {
        let goal = match &scenario.goal {
            RuleGoal::Assert(t) | RuleGoal::Satisfy(t) => Some(t),
            RuleGoal::Reject => None,
        };
        for t in scenario.assumptions.iter().chain(goal) {
            term_support(c, t)
                .map_err(|why| format!("verification incomplete: rule {name}: {why}"))?;
        }
        for witness in [false, true] {
            let mut rb = RuleBuilder::new(c, &imp, &mut rule_data, &mut rule_symbols);
            build_scenario(&mut rb, scenario, &fn_index, witness).ok_or_else(|| {
                format!("verification incomplete: unsupported expression or ABI in rule {name}. {WIDE_ABI}")
            })?;
            needs_memory |= rb.needs_memory;
            let (params, body) = rb.finish();
            let prefix = if witness { "witness" } else { "rule" };
            let export = format!("__certora_{prefix}_{}", sanitize_id(name));
            rule_bodies.push((export.clone(), params, body));
            rules.push(Rule {
                name: export,
                kind: if witness {
                    RuleKind::Reachability
                } else {
                    RuleKind::Method
                },
                method: "*".into(),
                claims: vec![scenario.statement(name)],
                expect_violation: false,
            });
        }
    }

    // 1. Policy rules: when predicate fails, guarded function must not return
    // normally, and each distinct violating predicate must itself be satisfiable.
    let mut policy_sat_seen: BTreeSet<(String, bool)> = BTreeSet::new();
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
            if policy.names_error() {
                // The rule only proves non-return: Certora models
                // `fail_with_error` as an untyped trap, so the identity of the
                // named error is never credited to the prover.
                skipped.push(SkippedClaim {
                    method: "*".into(),
                    claim: policy.claim(),
                    reason: format!(
                        "named error identity ({}) is not modeled: Certora 8.22.0 treats fail_with_error as an untyped trap; non-return on guard failure is proven separately, error identity relies on static policy lowering and host tests",
                        policy.error_label
                    ),
                    required: false,
                });
            }
            if policy_sat_seen.insert((policy.predicate.clone(), policy.negated))
                && let Some((sat, s_params, s_func, s_mem)) = build_policy_sat_rule(
                    c,
                    &imp,
                    &fn_index,
                    &mut rule_data,
                    &mut rule_symbols,
                    policy,
                )
            {
                needs_memory |= s_mem;
                rule_bodies.push((sat.name.clone(), s_params, s_func));
                rules.push(sat);
            }
        } else {
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: policy.claim(),
                reason: "policy parameter types not supported in Certora rule".into(),
                required: true,
            });
        }
    }

    // 2. Method postcondition rules + reachability witnesses.
    for (method_name, method) in &guarantees.methods {
        if let Some(who) = &method.denial_auth {
            skipped.push(SkippedClaim {
                method: method_name.clone(),
                claim: guarantees::denial_claim(who),
                reason: "host authorization denial is not a Certora non-return proof".into(),
                required: false,
            });
        }
        let mut supported = vec![];
        let wide_params = method.params.iter().any(|(_, ty)| unsupported_integer(ty));
        for claim in &method.claims {
            let support = claim_support(c, claim).and_then(|()| {
                if wide_params
                    || (unsupported_integer(&method.output)
                        && matches!(&claim.kind, ClaimKind::Predicate(t) if uses_result(t)))
                {
                    Err(WIDE_ABI)
                } else {
                    Ok(())
                }
            });
            match support {
                Ok(()) => supported.push(claim.clone()),
                Err(reason) => skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: format!("ensures {}", claim.text),
                    reason: reason.into(),
                    required: claim.origin == ClaimOrigin::Explicit,
                }),
            }
        }
        if supported.is_empty() {
            if method.claims.is_empty() {
                skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: "method coverage".into(),
                    reason: "no method postcondition or successful-return witness".into(),
                    required: false,
                });
            }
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
            let (reach, r_params, r_func, r_mem) = build_method_rule(
                c,
                &imp,
                &fn_index,
                &mut rule_data,
                &mut rule_symbols,
                method_name,
                method,
                &supported,
                true,
            )
            .ok_or_else(|| {
                format!(
                    "verification incomplete: missing successful-return witness for {method_name}"
                )
            })?;
            needs_memory |= r_mem;
            rule_bodies.push((reach.name.clone(), r_params, r_func));
            rules.push(reach);
        } else {
            for claim in supported {
                skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: format!("ensures {}", claim.text),
                    reason: "method parameter or return types not supported in Certora rule".into(),
                    required: claim.origin == ClaimOrigin::Explicit,
                });
            }
        }
    }

    // 3. Invariant rules: base/initialization, pre-state non-vacuity witness,
    // and inductive preservation across EVERY public non-constructor entry point.
    for (inv_idx, inv) in guarantees.invariants.iter().enumerate() {
        let required = inv.origin != ClaimOrigin::Inferred;
        let inv_claim = format!("invariant {}", inv.display);
        if let Err(reason) = term_support(c, &inv.term) {
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: inv_claim,
                reason: reason.into(),
                required,
            });
            continue;
        }
        // A bounded preservation step is useful evidence, but is not an
        // inductive proof unless the transition also preserves its domain.
        let mut reads = vec![];
        collect_reads(&inv.term, &mut reads);
        if inv.origin != ClaimOrigin::Explicit
            && reads.iter().any(|(name, _)| c.storage[name].ty == "i128")
        {
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: inv_claim.clone(),
                required: false,
                reason:
                    "bounded i128 step only: closure of the pre-state domain is not established"
                        .into(),
            });
        }
        let mut missing_parts: Vec<String> = vec![];

        // 3a. Base / initialization rule (empty storage, plus __constructor if present).
        let ctor = guarantees.methods.get("__constructor");
        if let Some((init_rule, init_params, init_func, init_mem)) = build_invariant_init_rule(
            c,
            &imp,
            &fn_index,
            &mut rule_data,
            &mut rule_symbols,
            inv_idx,
            inv,
            ctor,
            false,
        ) {
            needs_memory |= init_mem;
            rule_bodies.push((init_rule.name.clone(), init_params, init_func));
            rules.push(init_rule);
            if ctor.is_some() {
                let (reach, r_params, r_func, r_mem) = build_invariant_init_rule(
                    c,
                    &imp,
                    &fn_index,
                    &mut rule_data,
                    &mut rule_symbols,
                    inv_idx,
                    inv,
                    ctor,
                    true,
                ).ok_or_else(|| format!("verification incomplete: missing initialization witness for invariant {inv_idx}"))?;
                needs_memory |= r_mem;
                rule_bodies.push((reach.name.clone(), r_params, r_func));
                rules.push(reach);
            }
        } else {
            missing_parts.push(if ctor.is_some() {
                "__constructor".into()
            } else {
                "initial".into()
            });
        }

        // 3b. Pre-state satisfiability witness (rejects vacuous invariants like `invariant false`).
        if let Some((sat, s_params, s_func, s_mem)) =
            build_invariant_sat_rule(c, &imp, &mut rule_data, &mut rule_symbols, inv_idx, inv)
        {
            needs_memory |= s_mem;
            rule_bodies.push((sat.name.clone(), s_params, s_func));
            rules.push(sat);
        } else {
            missing_parts.push("satisfiability".into());
        }

        // 3c. Inductive step across EVERY public non-constructor entry point.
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
            } else {
                missing_parts.push(method_name.clone());
                skipped.push(SkippedClaim {
                    method: method_name.clone(),
                    claim: inv_claim.clone(),
                    reason: "method parameter types not supported in Certora invariant rule".into(),
                    required,
                });
            }
        }
        if !missing_parts.is_empty() {
            skipped.push(SkippedClaim {
                method: "*".into(),
                claim: inv_claim,
                reason: format!(
                    "partial invariant preservation only; uncovered entries: {}",
                    missing_parts.join(", ")
                ),
                required,
            });
        }
    }

    if needs_memory {
        verify_rule_memory_isolation(&parsed, &rule_data)?;
    }

    let wasm = assemble(
        &parsed,
        &extra_imports,
        rule_bodies,
        rule_data,
        needs_memory,
    )?;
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

fn assemble(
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
fn check_host_buffers(name: &str, args: &[Option<i64>]) -> std::result::Result<(), String> {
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
        "bytes_copy_to_linear_memory"
        | "bytes_copy_from_linear_memory"
        | "string_copy_to_linear_memory"
        | "symbol_copy_to_linear_memory" => buffer(2, 1),
        "vec_new_from_linear_memory" => buffer(0, 8),
        "vec_unpack_to_linear_memory" => buffer(1, 8),
        "log_from_linear_memory" => {
            buffer(0, 1)?;
            buffer(2, 8)
        }
        // Map keys include nested pointers; bounding the descriptor array
        // alone would not bound the referenced bytes.
        _ => Err(unknown()),
    }
}

#[test]
fn host_buffers_must_end_before_rule_memory() {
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
    assert!(check_host_buffers("map_new_from_linear_memory", &[val(0), val(8), val(1)]).is_err());
}

/// Prove that no data segment or instruction in the release module can overlap
/// the Certora rule memory range `[RULE_DATA_BASE, 65536)`, or fail closed.
fn verify_rule_memory_isolation(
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
    for (body_idx, (_, ops)) in parsed.bodies.iter().enumerate() {
        let mut stack: Vec<Option<i64>> = vec![];
        for op in ops {
            match op {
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
                            check_host_buffers(host, &stack[first..])?;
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
                }
                Operator::Nop => {}
                _ => {
                    // Conservative reset across control-flow boundaries.
                    stack.clear();
                }
            }
        }
    }
    Ok(())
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

fn sanitize_id(name: &str) -> String {
    name.chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect()
}

/// Emit separate assertion and satisfiability exports, as required by Sunbeam.
/// A failed representation check must never count as a witness.
impl RuleBuilder<'_> {
    // Keep the representation fact through a let only if every alternative
    // forwards an immediate or packs an in-range literal. checked_value still
    // emits the checks on the condition and the selected branch.
    fn immediate_i128(&self, value: &RuleValue) -> bool {
        match value {
            RuleValue::If(_, a, b) => self.immediate_i128(a) && self.immediate_i128(b),
            RuleValue::Expr(Term::Param(name)) => self.immediate_i128_param(name).is_some(),
            RuleValue::Expr(Term::Literal(n)) => {
                Self::encode_literal_val(n, ValSort::I128).is_some()
            }
            _ => false,
        }
    }

    fn prepare_value(&mut self, value: &RuleValue) -> Option<()> {
        let t = match value {
            RuleValue::Expr(t) => t,
            RuleValue::If(t, a, b) => {
                self.prepare_value(a)?;
                self.prepare_value(b)?;
                t
            }
            RuleValue::Storage { keys, fallback, .. } => {
                for k in keys.iter().chain(fallback.as_deref()) {
                    self.prepare_value(k)?;
                }
                return Some(());
            }
        };
        if contains_auth(t) {
            return None;
        }
        term_support(self.contract, t).ok()?;
        self.capture_old_reads(t)
    }

    // Produce a tagged Val. Checks stay inside the selected branch and must
    // succeed before the next release call can trap or constrain execution.
    fn scenario_value(&mut self, value: &RuleValue, ty: &str) -> Option<u32> {
        let out = self.local(ValType::I64);
        match value {
            RuleValue::If(cond, a, b) => {
                self.eval_term(cond)?;
                self.emit(I::If(BlockType::Empty));
                let yes = self.scenario_value(a, ty)?;
                self.seq(&[I::LocalGet(yes), I::LocalSet(out), I::Else]);
                let no = self.scenario_value(b, ty)?;
                self.seq(&[I::LocalGet(no), I::LocalSet(out), I::End]);
            }
            RuleValue::Storage {
                name,
                keys,
                fallback,
            } => {
                let st = self.contract.storage.get(name)?;
                let indices = keys
                    .iter()
                    .zip(&st.indices)
                    .map(|(k, t)| self.scenario_value(k, t))
                    .collect::<Option<Vec<_>>>()?;
                if let Some(default) = fallback {
                    let pre = self.result_local.is_none();
                    let (has, val) = self.emit_read_storage(name, &indices, None, pre)?;
                    self.seq(&[I::LocalGet(has), I::If(BlockType::Empty)]);
                    if !pre {
                        self.decode_val_local(val, val_sort(ty)?, false);
                        if integer(ty) {
                            self.integer_fits(ty)?;
                            self.record_check();
                        } else {
                            self.emit(I::Drop);
                        }
                    }
                    self.seq(&[I::LocalGet(val), I::LocalSet(out), I::Else]);
                    let d = self.scenario_value(default, ty)?;
                    self.seq(&[I::LocalGet(d), I::LocalSet(out), I::End]);
                } else {
                    let key = self.emit_storage_key(st, &indices)?;
                    self.seq(&[
                        I::LocalGet(key),
                        I::I64Const(st.class),
                        I::Call(self.imp.has_data_fn),
                        I::LocalSet(out),
                    ]);
                }
            }
            RuleValue::Expr(Term::Param(n)) => return Some(self.param_vals.get(n)?.0),
            RuleValue::Expr(Term::Result) => return Some(self.result_local.as_ref()?.0),
            RuleValue::Expr(t) => {
                self.eval_term(t)?;
                match ty {
                    "bool" => self.emit(I::I64ExtendI32U),
                    "Address" => (),
                    _ => {
                        let (min, max, shift, tag) = match ty {
                            "u32" => (0, u32::MAX as i64, 32, 4),
                            "i32" => (i32::MIN as i64, i32::MAX as i64, 32, 5),
                            "u64" => (0, (1 << 56) - 1, 8, 6),
                            "i64" => (-(1 << 55), (1 << 55) - 1, 8, 7),
                            "i128" => (-SMALL_I128_BOUND, SMALL_I128_BOUND, 8, 11),
                            _ => return None,
                        };
                        // Check the full mathematical value before packing its low bits.
                        let words = self.pop_integer();
                        for (limit, op) in [(min, ">="), (max, "<=")] {
                            self.load_integer(words);
                            self.push_integer(limit < 0, limit.unsigned_abs().into());
                            self.integer_binary(op)?;
                            self.record_check();
                        }
                        self.seq(&[
                            I::LocalGet(words[0]),
                            I::LocalGet(words[1]),
                            I::I64Const(32),
                            I::I64Shl,
                            I::I64Or,
                            I::I64Const(shift),
                            I::I64Shl,
                            I::I64Const(tag),
                            I::I64Or,
                        ]);
                    }
                }
                self.emit(I::LocalSet(out));
            }
        }
        Some(out)
    }

    fn checked_value(&mut self, value: &RuleValue, ty: &str, witness: bool) -> Option<u32> {
        self.begin_checks();
        let val = self.scenario_value(value, ty)?;
        if self.checks_dirty {
            self.emit(I::LocalGet(self.checks_ok?));
            if witness {
                self.assume_i32();
            } else {
                self.assert_i32();
            }
        }
        Some(val)
    }
}

fn build_scenario(
    rb: &mut RuleBuilder<'_>,
    rule: &Scenario,
    indices: &BTreeMap<String, u32>,
    witness: bool,
) -> Option<()> {
    let raw = rule
        .params
        .iter()
        .map(|(_, ty)| Some(rb.add_param(param_wasm_type(ty)?)))
        .collect::<Option<Vec<_>>>()?;
    for ((name, ty), arg) in rule.params.iter().zip(raw) {
        rb.bind_param(name, ty, arg)?;
    }
    let mut calls = rule.steps.iter().filter_map(|step| match step {
        RuleStep::Call { method, .. } => Some(method),
        _ => None,
    });
    if calls.next()? == "init" {
        // A fresh deployment has empty storage. Only accept layouts for which
        // the entire key set is enumerable, including the constructor's reads.
        for st in rb.contract.storage.values() {
            if !st.indices.is_empty() {
                return None;
            }
            let key = rb.emit_storage_key(st, &[])?;
            rb.seq(&[
                I::LocalGet(key),
                I::I64Const(st.class),
                I::Call(rb.imp.has_data_fn),
                I::I64Eqz,
            ]);
            rb.assume_i32();
        }
    }
    for t in &rule.assumptions {
        rb.capture_old_reads(t)?;
        rb.begin_checks();
        rb.eval_term(t)?;
        if !witness && rb.checks_dirty {
            rb.emit(I::LocalGet(rb.checks_ok?));
            rb.assert_i32();
        }
        rb.assume_with_checks_i32();
    }
    for step in &rule.steps {
        match step {
            RuleStep::Let { value, .. } => rb.prepare_value(value)?,
            RuleStep::Call { args, .. } => {
                for v in args {
                    rb.prepare_value(v)?;
                }
            }
        }
    }
    if let RuleGoal::Assert(t) | RuleGoal::Satisfy(t) = &rule.goal {
        if contains_auth(t) && (calls.next().is_some() || matches!(rule.goal, RuleGoal::Satisfy(_)))
        {
            return None;
        }
        rb.capture_old_reads(t)?;
    }
    for (idx, step) in rule.steps.iter().enumerate() {
        let (method, args, binding) = match step {
            RuleStep::Let { name, ty, value } => {
                let local = rb.checked_value(value, ty, witness)?;
                if ty != "i128" || !rb.immediate_i128(value) {
                    rb.call_results.insert(local);
                }
                rb.param_vals.insert(name.clone(), (local, ty.clone()));
                continue;
            }
            RuleStep::Call {
                method,
                args,
                binding,
                ..
            } => (method, args, binding),
        };
        let method = if method == "init" {
            "__constructor"
        } else {
            method
        };
        let f = rb.contract.functions.iter().find(|f| f.name == method)?;
        let inputs = args
            .iter()
            .zip(&f.params)
            .map(|(arg, (_, ty))| rb.checked_value(arg, ty, witness))
            .collect::<Option<Vec<_>>>()?;
        // For rejection, prove the prefix succeeds and reaches the attempted call.
        if witness && matches!(rule.goal, RuleGoal::Reject) && idx + 1 == rule.steps.len() {
            break;
        }
        for arg in inputs {
            rb.emit(I::LocalGet(arg));
        }
        let output = f.output.clone();
        let result = rb.local(ValType::I64);
        rb.seq(&[I::Call(*indices.get(method)?), I::LocalSet(result)]);
        if let Some(name) = binding {
            rb.call_results.insert(result);
            rb.param_vals.insert(name.clone(), (result, output.clone()));
        }
        rb.result_local = Some((result, output));
    }
    match (&rule.goal, witness) {
        (RuleGoal::Assert(t), false) => {
            rb.begin_checks();
            rb.eval_term(t)?;
            rb.assert_claim_i32();
        }
        (RuleGoal::Satisfy(t), _) => {
            rb.begin_checks();
            rb.eval_term(t)?;
            if witness {
                rb.assume_with_checks_i32();
                rb.seq(&[I::I32Const(1), I::Call(rb.imp.satisfy_fn?)]);
            } else {
                // Universal definedness check complements existential feasibility.
                rb.emit(I::Drop);
                rb.emit(I::I32Const(1));
                rb.assert_claim_i32();
            }
        }
        (_, true) => rb.seq(&[I::I32Const(1), I::Call(rb.imp.satisfy_fn?)]),
        (RuleGoal::Reject, false) => {
            rb.emit(I::I32Const(0));
            rb.assert_i32();
        }
    }
    Some(())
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

/// Reachability witness (`expect_violation: true`) proving the violating
/// precondition of a module policy guard is satisfiable (non-vacuous).
fn build_policy_sat_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    policy: &PolicyGuarantee,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let pred_idx = *fn_index.get(&policy.predicate)?;
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let pred_res = rb.local(ValType::I64);
    rb.seq(&[I::Call(pred_idx), I::LocalSet(pred_res)]);
    let violating = if policy.negated { 1 } else { 0 };
    rb.seq(&[I::LocalGet(pred_res), I::I64Const(violating), I::I64Eq]);
    rb.assume_i32();
    rb.emit(I::I32Const(0));
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let sign = if policy.negated { "!" } else { "" };
    let suffix = if policy.negated { "neg" } else { "pos" };
    let rule = Rule {
        name: format!(
            "__certora_policy_sat_{}_{suffix}",
            sanitize_id(&policy.predicate)
        ),
        kind: RuleKind::Reachability,
        method: "*".into(),
        claims: vec![format!(
            "policy precondition satisfiable for {}{}()",
            sign, policy.display_pred
        )],
        expect_violation: true,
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

    if method_name == "__constructor" {
        rb.fresh_constructor(&call_args)?;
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

    if reachability {
        // Reachability witness shares the exact preconditions and call site
        // above, then asserts 0 without duplicating postcondition assertions.
        rb.emit(I::I32Const(0));
        rb.assert_i32();
    } else {
        // 6. Emit exactly one assertion per supported claim (internal tag,
        // presence, and overflow checks fold into each claim via `checks_ok`).
        for claim in claims {
            match &claim.kind {
                ClaimKind::Predicate(t) => {
                    rb.begin_checks();
                    let sort = rb.eval_term(t)?;
                    if sort != ValSort::Bool {
                        return None;
                    }
                    rb.assert_claim_i32();
                }
                ClaimKind::Fits { ty, expr } => {
                    rb.begin_checks();
                    let sort = rb.eval_term(expr)?;
                    if !is_int_sort(sort) {
                        return None;
                    }
                    rb.integer_fits(ty)?;
                    rb.assert_claim_i32();
                }
                ClaimKind::Store { field, keys, value } => {
                    rb.begin_checks();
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
                    rb.assert_claim_i32();
                }
                ClaimKind::Present { field, keys } => {
                    let ck = read_cache_key(field, keys, None);
                    let &(_, Some(has), _) = rb.old_reads.get(&ck)? else {
                        return None;
                    };
                    rb.emit(I::LocalGet(has));
                    rb.assert_i32();
                }
                ClaimKind::Monotone {
                    field,
                    keys,
                    op,
                    when,
                } => {
                    rb.begin_checks();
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
                    rb.assert_claim_i32();
                }
                ClaimKind::Unchanged { .. } => {}
                _ => return None,
            }
        }

        // 7. Assert every captured `unchanged` slot still matches pre-state
        // in one combined assertion per claim: `(old_has == new_has) && (!old_has || old_val == new_val)`.
        let probes = std::mem::take(&mut rb.old_unchanged);
        for (field, probe_opt, old_has, old_val) in probes {
            let key_locals = probe_opt.into_iter().collect::<Vec<_>>();
            let (new_has, new_val) = rb.emit_read_storage(&field, &key_locals, None, false)?;
            rb.seq(&[
                I::LocalGet(old_has),
                I::LocalGet(new_has),
                I::I32Eq,
                I::LocalGet(old_has),
                I::I32Eqz,
                I::LocalGet(old_val),
                I::LocalGet(new_val),
                I::I64Eq,
                I::I32Or,
                I::I32And,
            ]);
            rb.assert_i32();
        }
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

/// Base/initialization rule for an invariant: starts from empty contract storage
/// (for all storage slots touched by the invariant and constructor) and either
/// asserts the invariant directly (constructorless) or calls `__constructor`
/// before asserting the invariant (or `assert(0)` when `reachability` is true).
#[allow(clippy::too_many_arguments)]
fn build_invariant_init_rule(
    c: &Contract,
    imp: &Imports,
    fn_index: &BTreeMap<String, u32>,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
    ctor: Option<&MethodGuarantees>,
    reachability: bool,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut ctor_raw = vec![];
    if let Some(m) = ctor {
        for (name, ty) in &m.params {
            ctor_raw.push((name.clone(), ty.clone(), rb.add_param(param_wasm_type(ty)?)));
        }
    }
    let mut binder_names = BTreeSet::new();
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        let unique = if ctor.is_some_and(|m| m.params.iter().any(|(p, _)| p == bname)) {
            format!("$inv_{bname}")
        } else {
            bname.clone()
        };
        binder_names.insert((bname.clone(), unique.clone()));
        raw_binders.push((unique, bty.clone(), rb.add_param(param_wasm_type(bty)?)));
    }
    let mut call_args = vec![];
    for (name, ty, raw) in ctor_raw {
        let val = rb.bind_param(&name, &ty, raw)?;
        call_args.push(val);
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }

    let renamed = rename_params(&inv.term, &binder_names);
    // Assume fresh empty storage for every slot read by the invariant.
    let mut reads = vec![];
    collect_reads(&renamed, &mut reads);
    for (field, keys) in reads {
        let st = c.storage.get(&field)?;
        let key_locals = rb.storage_indices(st, &keys)?;
        let key_val = rb.emit_storage_key(st, &key_locals)?;
        rb.seq(&[
            I::LocalGet(key_val),
            I::I64Const(st.class),
            I::Call(rb.imp.has_data_fn),
            I::I64Eqz,
        ]);
        rb.assume_i32();
    }
    if ctor.is_some() {
        rb.fresh_constructor(&call_args)?;
        let target_idx = *fn_index.get("__constructor")?;
        for arg in call_args {
            rb.emit(I::LocalGet(arg));
        }
        rb.seq(&[I::Call(target_idx), I::Drop]);
    }

    if reachability {
        rb.emit(I::I32Const(0));
        rb.assert_i32();
    } else {
        rb.begin_checks();
        rb.require_i128_closure = inv.origin == ClaimOrigin::Explicit;
        let post_sort = rb.eval_term(&renamed)?;
        if post_sort != ValSort::Bool {
            return None;
        }
        rb.assert_claim_i32();
    }

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let name = if reachability {
        format!("__certora_inv_{inv_idx}_init_reach")
    } else {
        format!("__certora_inv_{inv_idx}_init")
    };
    let rule = Rule {
        name,
        kind: if reachability {
            RuleKind::Reachability
        } else {
            RuleKind::Invariant
        },
        method: if ctor.is_some() {
            "__constructor".into()
        } else {
            "*".into()
        },
        claims: vec![format!("invariant {}", inv.display)],
        expect_violation: reachability,
    };
    Some((rule, params, func, mem))
}

/// Pre-state satisfiability witness (`expect_violation: true`) proving an
/// invariant's precondition is non-vacuous (rejects `invariant false`).
fn build_invariant_sat_rule(
    c: &Contract,
    imp: &Imports,
    rule_data: &mut Vec<u8>,
    rule_symbols: &mut BTreeMap<String, usize>,
    inv_idx: usize,
    inv: &Invariant,
) -> Option<(Rule, Vec<ValType>, Function, bool)> {
    let mut rb = RuleBuilder::new(c, imp, rule_data, rule_symbols);
    let mut raw_binders = vec![];
    for (bname, bty) in &inv.binders {
        raw_binders.push((
            bname.clone(),
            bty.clone(),
            rb.add_param(param_wasm_type(bty)?),
        ));
    }
    for (name, ty, raw) in raw_binders {
        rb.bind_param(&name, &ty, raw)?;
    }
    let pre_term = mark_old(&inv.term);
    rb.capture_old_reads(&pre_term)?;
    rb.begin_checks();
    let pre_sort = rb.eval_term(&pre_term)?;
    if pre_sort != ValSort::Bool {
        return None;
    }
    rb.assume_with_checks_i32();
    rb.emit(I::I32Const(0));
    rb.assert_i32();

    let mem = rb.needs_memory;
    let (params, func) = rb.finish();
    let rule = Rule {
        name: format!("__certora_inv_{inv_idx}_sat"),
        kind: RuleKind::Reachability,
        method: "*".into(),
        claims: vec![format!("invariant {}", inv.display)],
        expect_violation: true,
    };
    Some((rule, params, func, mem))
}

fn collect_reads(term: &Term, out: &mut Vec<(String, Vec<Term>)>) {
    match term {
        Term::OldAddressField { storage, .. } | Term::AddressField { storage, .. } => {
            out.push((storage.clone(), vec![]))
        }
        Term::If(c, a, b) => {
            for t in [c, a, b] {
                collect_reads(t, out);
            }
        }
        Term::Present { name, keys, .. } | Term::Read { name, keys, .. } => {
            out.push((name.clone(), keys.clone()));
            for k in keys {
                collect_reads(k, out);
            }
        }
        Term::Authorized(inner, _) | Term::Unary(_, inner) => collect_reads(inner, out),
        Term::Binary(_, a, b) => {
            collect_reads(a, out);
            collect_reads(b, out);
        }
        Term::Literal(_) | Term::Param(_) | Term::Result => {}
    }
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
    rb.begin_checks();
    let pre_sort = rb.eval_term(&pre_term)?;
    if pre_sort != ValSort::Bool {
        return None;
    }
    // Arithmetic overflow in the premise must not shrink the induction domain.
    if rb.checks_dirty {
        rb.emit(I::LocalGet(rb.checks_ok?));
        rb.assert_i32();
    }
    rb.assume_i32();

    for arg in call_args {
        rb.emit(I::LocalGet(arg));
    }
    rb.seq(&[I::Call(target_idx), I::Drop]);

    rb.begin_checks();
    rb.require_i128_closure = inv.origin == ClaimOrigin::Explicit;
    let post_sort = rb.eval_term(&renamed)?;
    if post_sort != ValSort::Bool {
        return None;
    }
    rb.assert_claim_i32();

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
        Term::If(c, a, b) => Term::If(
            Box::new(rename_params(c, map)),
            Box::new(rename_params(a, map)),
            Box::new(rename_params(b, map)),
        ),
        Term::Present { old, name, keys } => Term::Present {
            old: *old,
            name: name.clone(),
            keys: keys.iter().map(|k| rename_params(k, map)).collect(),
        },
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
        Term::If(c, a, b) => Term::If(
            Box::new(mark_old(c)),
            Box::new(mark_old(a)),
            Box::new(mark_old(b)),
        ),
        Term::Present { name, keys, .. } => Term::Present {
            old: true,
            name: name.clone(),
            keys: keys.iter().map(mark_old).collect(),
        },
        Term::AddressField { storage, field } => Term::OldAddressField {
            storage: storage.clone(),
            field: field.clone(),
        },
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
    /// Overall proof status (`Checked` with zero omissions, or `Partial` when
    /// some non-required claims remain unmodeled in Certora 8.22.0).
    pub status: ProofStatus,
    /// Per-rule verdict reported by Certora (`"SUCCESS"`, `"FAIL"`, etc.).
    pub results: BTreeMap<String, String>,
    /// `(method, claim)` pairs fully discharged by Certora (`"*"` for policies and invariants).
    pub checked_claims: BTreeSet<(String, String)>,
    /// `(method, claim)` pairs with partial Certora coverage (e.g. invariant proven
    /// on some entries while other entries were unsupported).
    pub partial_claims: BTreeSet<(String, String)>,
    /// Human-readable summary of verification assumptions and skipped claims.
    pub assumptions: String,
}

static RUN_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> std::result::Result<Self, String> {
        let root = std::env::temp_dir()
            .canonicalize()
            .map_err(|e| format!("prover temp directory: {e}"))?;
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let id = RUN_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = root.join(format!("{prefix}-{}-{id}", std::process::id()));
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{}: {e}", path.display())),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if std::env::var_os("SORO_KEEP_CERTORA").as_deref() == Some("1".as_ref()) {
            eprintln!("Retained Certora run: {}", self.0.display());
        } else {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

// The solver timeout is per query. Bound the whole JVM independently,
// including startup and report generation. File-backed output prevents
// children holding inherited pipes from delaying the timeout.
fn run_java(
    command: &mut Command,
    dir: &Path,
) -> std::result::Result<(std::process::ExitStatus, String), String> {
    use std::time::{Duration, Instant};
    let limit = match std::env::var_os("SORO_CERTORA_WALL_SECS") {
        None => 3600,
        Some(raw) => raw
            .to_str()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|n| *n > 0)
            .ok_or("SORO_CERTORA_WALL_SECS must be a positive integer")?,
    };
    let path = dir.join("prover.log");
    let log = std::fs::File::create(&path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(command, 0);
    let mut child = command
        .stdin(std::process::Stdio::null())
        .stderr(log.try_clone().map_err(|e| e.to_string())?)
        .stdout(log)
        .spawn().map_err(|e| format!(
            "cannot run java for Certora Prover 8.22.0 ({e}); install Java 21, z3, cvc5 and rustfilt on PATH or pass --quick"
        ))?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
            return Ok((status, String::from_utf8_lossy(&bytes).into_owned()));
        }
        if start.elapsed().as_secs() >= limit {
            #[cfg(unix)]
            let _ = Command::new("kill")
                .args(["-KILL", "--", &format!("-{}", child.id())])
                .status();
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "verification incomplete: Certora exceeded {limit}s wall time"
            ));
        }
        std::thread::sleep(Duration::from_millis(100));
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
    let safety = bundle
        .rules
        .iter()
        .filter(|r| r.kind != RuleKind::Reachability)
        .count();
    let witnesses = bundle
        .rules
        .iter()
        .filter(|r| r.kind == RuleKind::Reachability)
        .count();
    writeln!(
        out,
        "engine: Certora Prover 8.22.0 (Sunbeam Soroban WASM backend, -smt_useBV)"
    )
    .unwrap();
    writeln!(out, "release_wasm_sha256: {}", bundle.release_sha256).unwrap();
    writeln!(out, "object_domain: tag constraints alone do not establish live handles or fixed byte lengths; witnesses show model feasibility only").unwrap();
    if let Ok(module) = parse_module(&bundle.wasm) {
        let imports = module
            .imports
            .iter()
            .filter(|(m, _, _)| m != "env")
            .map(|(m, n, _)| {
                format!(
                    "{m}.{n}:{}",
                    crate::abi::host_name(m, n).unwrap_or("unknown")
                )
            })
            .collect::<Vec<_>>();
        writeln!(
            out,
            "instrumented_host_imports (presence does not imply modeled semantics): {}",
            imports.join(", ")
        )
        .unwrap();
    }
    writeln!(
        out,
        "auth: successful-return permission only; no request count, ordering or invocation trace"
    )
    .unwrap();
    writeln!(
        out,
        "instrumented_wasm_sha256: {:x}",
        Sha256::digest(&bundle.wasm)
    )
    .unwrap();
    for rule in bundle
        .rules
        .iter()
        .filter(|r| r.name.starts_with("__certora_rule_"))
    {
        writeln!(out, "scenario: {}", rule.claims.join("; ")).unwrap();
    }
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
        "i128_domain: rule parameters and pre-state i128 storage reads bounded to [-2^48, 2^48] (I128Small tag 11) because Certora 8.22.0 obj_cmp models equality only on I128Object; spec arithmetic asserts magnitude <= 2^128 - 1 at every operation and validates post-state Val tags"
    )
    .unwrap();
    writeln!(
        out,
        "policy_errors: policy rules verify violating-precondition reachability and non-return on guard failure; Certora 8.22.0 models fail_with_error as an untyped trap, so named error identity is never counted as proven and relies on static policy lowering and host tests"
    )
    .unwrap();
    if !bundle.skipped.is_empty() {
        writeln!(out, "unmodeled_claims:").unwrap();
        for s in &bundle.skipped {
            let tag = if s.required { "required" } else { "optional" };
            writeln!(out, "  - [{}|{}] {}: {}", s.method, tag, s.claim, s.reason).unwrap();
        }
    }
    out
}

/// Run custom assertion exports without assigning Soro claims, coverage,
/// release identity or a lock verdict to caller-provided WASM.
pub fn prove_harness(
    wasm: &[u8],
    exports: &[&str],
    opts: &ProveOptions,
) -> std::result::Result<BTreeMap<String, String>, String> {
    let rules = exports
        .iter()
        .map(|name| Rule {
            name: (*name).into(),
            kind: RuleKind::Method,
            method: (*name).into(),
            claims: vec![],
            expect_violation: false,
        })
        .collect::<Vec<_>>();
    run_prover(wasm, &rules, opts)
}

/// Run Certora Prover on a compiled [`Bundle`] and check that every safety rule
/// verifies and every reachability witness has its expected polarity (native
/// satisfy: SUCCESS; deliberate assertion violation: FAIL).
/// Fails closed if there are zero safety rules or any required claim was skipped.
pub fn prove_bundle(
    bundle: &Bundle,
    opts: &ProveOptions,
) -> std::result::Result<ProveReport, String> {
    let assumptions = assumptions(bundle);

    let unmet_required: Vec<String> = bundle
        .skipped
        .iter()
        .filter(|s| s.required)
        .map(|s| format!("[{}] {}: {}", s.method, s.claim, s.reason))
        .collect();
    if !unmet_required.is_empty() {
        return Err(format!(
            "verification incomplete: required specification claims are not supported by Certora:\n  {}",
            unmet_required.join("\n  ")
        ));
    }

    let results = run_prover(&bundle.wasm, &bundle.rules, opts)?;
    Ok(coverage(bundle, results, assumptions))
}

fn run_prover(
    wasm: &[u8],
    rules: &[Rule],
    opts: &ProveOptions,
) -> std::result::Result<BTreeMap<String, String>, String> {
    let safety_count = rules
        .iter()
        .filter(|r| r.kind != RuleKind::Reachability)
        .count();
    if safety_count == 0 {
        return Err(
            "verification incomplete: zero Certora safety rules generated for this contract".into(),
        );
    }

    // Resolve relative overrides before changing the Java working directory.
    let jar = find_jar(opts.jar.as_deref())?
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let mut hash = Sha256::new();
    let mut file = std::fs::File::open(&jar).map_err(|e| e.to_string())?;
    std::io::copy(&mut file, &mut hash).map_err(|e| e.to_string())?;
    if format!("{:x}", hash.finalize())
        != "8eaaaf21017e9a58697d55d7a4c3a470736771a85325a21988d568ff67e9091c"
    {
        return Err(
            "verification incomplete: Certora Prover JAR SHA-256 does not match version 8.22.0"
                .into(),
        );
    }
    let dir = TempDir::new("soro-certora-prove")?;
    let wasm_path = dir.0.join("check.wasm");
    std::fs::write(&wasm_path, wasm).map_err(|e| format!("{}: {e}", wasm_path.display()))?;
    let rule_names = rules
        .iter()
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>()
        .join(",");
    let timeout = opts.timeout_secs.to_string();
    let (status, combined) = run_java(
        Command::new("java")
            .args([
                "-jar",
                jar.to_str().ok_or("non-UTF-8 Certora JAR path")?,
                wasm_path.to_str().ok_or("non-UTF-8 temp WASM path")?,
                "-smt_useBV",
                "-multiAssertCheck",
                "-t",
                &timeout,
                "-rule",
                &rule_names,
            ])
            .env_remove("NO_PROXY")
            .env_remove("no_proxy")
            .env("TMPDIR", &dir.0)
            .current_dir(&dir.0),
        &dir.0,
    )?;
    let expected_code = if rules.iter().any(|r| r.expect_violation) {
        100
    } else {
        0
    };
    let report_paths: Vec<PathBuf> = std::fs::read_dir(&dir.0)
        .map_err(|e| e.to_string())?
        .filter_map(|e| e.ok().map(|e| e.path().join("Reports/output.json")))
        .filter(|p| p.exists())
        .collect();
    if report_paths.len() != 1 {
        return Err(format!(
            "verification incomplete: expected 1 Certora Reports/output.json, found {} (exit {:?})\n{}",
            report_paths.len(),
            status.code(),
            combined.trim()
        ));
    }
    let raw = std::fs::read_to_string(&report_paths[0]).map_err(|e| e.to_string())?;
    let rules_map = verdicts(&raw)
        .map_err(|e| format!("verification incomplete: invalid Certora output.json: {e}"))?;

    let expected_names: BTreeSet<&str> = rules.iter().map(|r| r.name.as_str()).collect();
    if expected_names.len() != rules.len() {
        return Err("verification incomplete: duplicate rule identity".into());
    }
    let actual_names: BTreeSet<&str> = rules_map.keys().map(String::as_str).collect();
    let unexpected: Vec<&str> = actual_names.difference(&expected_names).copied().collect();

    let mut results = BTreeMap::new();
    let mut failures = vec![];
    for rule in rules {
        let want = if rule.expect_violation {
            "FAIL"
        } else {
            "SUCCESS"
        };
        let got = rules_map
            .get(&rule.name)
            .map(String::as_str)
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
    if !unexpected.is_empty() {
        failures.push(format!(
            "unexpected rules in Certora output.json: {}",
            unexpected.join(", ")
        ));
    }
    if status.code() != Some(expected_code) {
        failures.push(format!(
            "unexpected Certora process exit code: expected {expected_code}, got {:?}",
            status.code()
        ));
    }
    if !failures.is_empty() {
        let mut msg = format!(
            "verification incomplete: Certora Prover reported rule failures:\n  {}",
            failures.join("\n  ")
        );
        if failures.iter().any(|f| {
            f.contains("got FAIL") && [" + ", " - ", " * "].iter().any(|op| f.contains(op))
        }) {
            msg.push_str("\nArithmetic failures include definedness checks: check each intermediate magnitude against 2^128 - 1, even in premises and disjunctions. Replay with a host test for unbounded specification arithmetic.");
        }
        if failures
            .iter()
            .any(|f| f.contains("got MISSING") || f.contains("exit code"))
            && !combined.trim().is_empty()
        {
            let tail: Vec<&str> = combined.lines().take(12).collect();
            msg.push_str("\nCertora output:\n");
            msg.push_str(&tail.join("\n"));
        }
        return Err(msg);
    }

    Ok(results)
}

fn coverage(
    bundle: &Bundle,
    results: BTreeMap<String, String>,
    assumptions: String,
) -> ProveReport {
    let skipped_pairs: BTreeSet<(String, String)> = bundle
        .skipped
        .iter()
        .map(|s| (s.method.clone(), s.claim.clone()))
        .collect();
    let mut checked_claims = BTreeSet::new();
    let mut partial_claims = BTreeSet::new();
    for rule in &bundle.rules {
        if rule.expect_violation {
            continue;
        }
        match rule.kind {
            RuleKind::Policy => {
                // Credit only non-return. For a named-error policy the full
                // claim (which includes error identity) stays uncredited.
                for c in &rule.claims {
                    let proven =
                        crate::guarantees::policy_non_return_claim(c).unwrap_or_else(|| c.clone());
                    checked_claims.insert(("*".into(), proven));
                }
            }
            RuleKind::Method => {
                for c in &rule.claims {
                    checked_claims.insert((rule.method.clone(), c.clone()));
                }
            }
            RuleKind::Invariant => {
                for c in &rule.claims {
                    let key = ("*".into(), c.clone());
                    if skipped_pairs.contains(&key) {
                        partial_claims.insert(key);
                    } else {
                        checked_claims.insert(key);
                    }
                }
            }
            RuleKind::Reachability => {}
        }
    }

    let status = if bundle.skipped.is_empty() && partial_claims.is_empty() {
        ProofStatus::Checked
    } else {
        ProofStatus::Partial
    };

    ProveReport {
        bundle: bundle.clone(),
        status,
        results,
        checked_claims,
        partial_claims,
        assumptions,
    }
}
