//! Decode, relocate and check preservation of release code and memory.
use super::{RULE_DATA_BASE, RULE_SCRATCH};
use std::collections::BTreeMap;
use wasm_encoder::reencode::{self, Reencode};
use wasm_encoder::{
    CodeSection, ConstExpr, CustomSection, DataSection, EntityType, ExportKind, ExportSection,
    Function, FunctionSection, GlobalSection, GlobalType, MemorySection, MemoryType, Module,
    TypeSection, ValType,
};
use wasmparser::{ExternalKind, Operator, Parser, Payload, Validator};

type WasmBody<'a> = (Vec<(u32, ValType)>, Vec<Operator<'a>>);

#[derive(Default)]
pub(super) struct ParsedModule<'a> {
    types: Vec<(Vec<ValType>, Vec<ValType>)>,
    pub(super) imports: Vec<(String, String, u32)>,
    func_types: Vec<u32>,
    memories: Vec<(u64, Option<u64>)>,
    globals: Vec<(ValType, bool, i32)>,
    exports: Vec<(String, ExternalKind, u32)>,
    bodies: Vec<WasmBody<'a>>,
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

fn i32_initializer(expr: wasmparser::ConstExpr<'_>, context: &str) -> Result<i32, String> {
    let mut ops = expr.get_operators_reader();
    let mut read = || ops.read().map_err(|e| e.to_string());
    match (read()?, read()?) {
        (Operator::I32Const { value }, Operator::End) => Ok(value),
        _ => Err(format!(
            "unsupported {context}: expected a single i32.const"
        )),
    }
}

// Assembly retains only parameter and result types. Reject declarations whose
// other properties would disappear before the preservation check.
fn plain_function(ty: &wasmparser::SubType) -> Result<&wasmparser::FuncType, String> {
    match ty {
        wasmparser::SubType {
            is_final: true,
            supertype_idxs,
            composite_type:
                wasmparser::CompositeType {
                    inner: wasmparser::CompositeInnerType::Func(func),
                    shared: false,
                    descriptor_idx: None,
                    describes_idx: None,
                },
        } if supertype_idxs.is_empty() => Ok(func),
        _ => Err(format!("unsupported WASM type declaration: {ty:?}")),
    }
}

pub(super) fn parse_module(bytes: &[u8]) -> Result<ParsedModule<'_>, String> {
    let mut parsed = ParsedModule::default();
    for payload in Parser::new(0).parse_all(bytes) {
        match payload.map_err(|e| e.to_string())? {
            Payload::TypeSection(reader) => {
                let convert = |types: &[wasmparser::ValType]| {
                    types
                        .iter()
                        .copied()
                        .map(convert_valtype)
                        .collect::<Result<Vec<_>, _>>()
                };
                for group in reader {
                    let group = group.map_err(|e| e.to_string())?;
                    if group.is_explicit_rec_group() {
                        return Err("unsupported explicit WASM recursion group".into());
                    }
                    for ty in group.types() {
                        let func = plain_function(ty)?;
                        parsed
                            .types
                            .push((convert(func.params())?, convert(func.results())?));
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
                    if mem.memory64 || mem.shared || mem.page_size_log2.is_some() {
                        return Err(format!("unsupported WASM memory: {mem:?}"));
                    }
                    parsed.memories.push((mem.initial, mem.maximum));
                }
            }
            Payload::GlobalSection(reader) => {
                for g in reader {
                    let g = g.map_err(|e| e.to_string())?;
                    if g.ty.shared {
                        return Err("unsupported shared WASM global".into());
                    }
                    let ty = convert_valtype(g.ty.content_type)?;
                    let val = i32_initializer(g.init_expr, "global init")?;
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
                    check_operator(&op)?;
                    ops.push(op);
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
                            let off = i32_initializer(offset_expr, "data offset")?;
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

// Reencode can translate many more instructions than the verifier models.
// Enforce the subset even for bundles that do not need rule memory.
fn check_operator(op: &Operator<'_>) -> Result<(), String> {
    use Operator::*;
    match *op {
        Block { blockty } | Loop { blockty } | If { blockty } => {
            if let wasmparser::BlockType::Type(ty) = blockty {
                convert_valtype(ty)?;
            }
        }
        I32Load { memarg }
        | I64Load { memarg }
        | I32Load8U { memarg }
        | I32Load8S { memarg }
        | I32Load16U { memarg }
        | I32Load16S { memarg }
        | I64Load8U { memarg }
        | I64Load8S { memarg }
        | I64Load16U { memarg }
        | I64Load16S { memarg }
        | I64Load32U { memarg }
        | I64Load32S { memarg }
        | I32Store { memarg }
        | I64Store { memarg }
        | I32Store8 { memarg }
        | I32Store16 { memarg }
        | I64Store8 { memarg }
        | I64Store16 { memarg }
        | I64Store32 { memarg } => {
            if !matches!(memarg.target, wasmparser::MemArgTarget::Memory(_))
                || memarg.ordering.is_some()
            {
                return Err(format!("unsupported WASM memory argument: {memarg:?}"));
            }
        }
        Unreachable | Nop | Else | End | Br { .. } | BrIf { .. } | Return | Call { .. } => {}
        Drop | LocalSet { .. } | GlobalSet { .. } | I32Const { .. } | I64Const { .. } => {}
        MemoryGrow { .. } | MemoryCopy { .. } | MemoryFill { .. } => {}
        _ => {
            scalar_inputs(op)?;
        }
    }
    Ok(())
}

// These operators each leave one value of unknown provenance on the stack.
fn scalar_inputs(op: &Operator<'_>) -> Result<usize, String> {
    use Operator::*;
    match op {
        LocalGet { .. } | GlobalGet { .. } | MemorySize { .. } => Ok(0),
        LocalTee { .. } | I32Eqz | I64Eqz | I32WrapI64 | I64ExtendI32S | I64ExtendI32U => Ok(1),
        I32Clz | I32Ctz | I32Popcnt | I64Clz | I64Ctz | I64Popcnt => Ok(1),
        I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU => {
            Ok(2)
        }
        I64Eq | I64Ne | I64LtS | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU => {
            Ok(2)
        }
        I32Add | I32Sub | I32Mul | I32DivS | I32DivU | I32RemS | I32RemU => Ok(2),
        I32And | I32Or | I32Xor | I32Shl | I32ShrS | I32ShrU | I32Rotl | I32Rotr => Ok(2),
        I64Add | I64Sub | I64Mul | I64DivS | I64DivU | I64RemS | I64RemU => Ok(2),
        I64And | I64Or | I64Xor | I64Shl | I64ShrS | I64ShrU | I64Rotl | I64Rotr => Ok(2),
        Select => Ok(3),
        _ => Err(format!(
            "unsupported WASM operator during instrumentation: {op:?}"
        )),
    }
}

/// Imports keep their release indices. New names are appended in request order
/// before any defined functions, including the rules themselves.
pub(super) struct Linker<'a> {
    release: &'a ParsedModule<'a>,
    indices: BTreeMap<(&'a str, &'a str), u32>,
    added: Vec<HarnessImport>,
}

impl<'a> Linker<'a> {
    pub(super) fn new(release: &'a ParsedModule<'a>) -> Result<Self, String> {
        let mut indices = BTreeMap::new();
        for (i, (module, name, ty)) in release.imports.iter().enumerate() {
            let key = (module.as_str(), name.as_str());
            if indices.insert(key, i as u32).is_some() {
                return Err(format!("ambiguous release import {module}.{name}"));
            }
            let (params, results) = release
                .types
                .get(*ty as usize)
                .ok_or_else(|| format!("invalid type for {module}.{name}"))?;
            check_host_signature(module, name, params, results)?;
        }
        Ok(Self {
            release,
            indices,
            added: vec![],
        })
    }

    pub(super) fn resolve(
        &mut self,
        module: &'a str,
        name: &'a str,
        params: &[ValType],
        results: &[ValType],
    ) -> Result<u32, String> {
        if let Some(&id) = self.indices.get(&(module, name)) {
            let i = id as usize;
            let (p, r) = if let Some((_, _, ty)) = self.release.imports.get(i) {
                let (p, r) = &self.release.types[*ty as usize];
                (p, r)
            } else {
                let (_, _, p, r) = &self.added[i - self.release.imports.len()];
                (p, r)
            };
            if p != params || r != results {
                return Err(format!("signature mismatch for {module}.{name}"));
            }
            return Ok(id);
        }
        check_host_signature(module, name, params, results)?;
        let id = self.indices.len() as u32;
        self.indices.insert((module, name), id);
        self.added.push((
            module.into(),
            name.into(),
            params.to_vec(),
            results.to_vec(),
        ));
        Ok(id)
    }

    pub(super) fn host(&mut self, host: &str) -> Result<u32, String> {
        let (module, name, arity) =
            crate::abi::import(host).ok_or_else(|| format!("unavailable host function {host}"))?;
        self.resolve(module, name, &vec![ValType::I64; arity], &[ValType::I64])
    }

    pub(super) fn has_host(&self, host: &str) -> bool {
        crate::abi::import(host)
            .is_some_and(|(module, name, _)| self.indices.contains_key(&(module, name)))
    }

    pub(super) fn defined(&self, ordinal: u32) -> u32 {
        self.indices.len() as u32 + ordinal
    }

    fn index(&self, index: u32) -> u32 {
        match index.checked_sub(self.release.imports.len() as u32) {
            Some(ordinal) => self.defined(ordinal),
            None => index,
        }
    }

    pub(super) fn entries(&self) -> BTreeMap<String, u32> {
        self.release
            .exports
            .iter()
            .filter(|(_, kind, _)| *kind == ExternalKind::Func)
            .map(|(name, _, id)| (name.clone(), self.index(*id)))
            .collect()
    }
}

fn check_host_signature(
    module: &str,
    name: &str,
    params: &[ValType],
    results: &[ValType],
) -> Result<(), String> {
    if let Some(host) = crate::abi::host_name(module, name)
        && (params.len() != crate::abi::arity(host)
            || params.iter().any(|ty| *ty != ValType::I64)
            || results != [ValType::I64])
    {
        return Err(format!("signature mismatch for {module}.{name} ({host})"));
    }
    Ok(())
}

impl Reencode for Linker<'_> {
    type Error = std::convert::Infallible;

    fn function_index(&mut self, index: u32) -> Result<u32, reencode::Error<Self::Error>> {
        Ok(self.index(index))
    }
}

/// One additional verifier or Soroban function import: module, field,
/// parameter types and result types. Reused signatures must match exactly.
pub type HarnessImport = (String, String, Vec<ValType>, Vec<ValType>);

/// An exported Sunbeam rule: name, symbolic parameter types and a complete
/// WASM function body ending with `End`. Rule exports have no return values.
pub type HarnessRule = (String, Vec<ValType>, Function);

/// Attach hand-written Sunbeam harnesses to a Soro release module. The callback
/// receives relocated public entry indices and requested imports in caller order.
/// Release import names must be unique within each module. Known Soroban imports
/// must match the host ABI, including imports requested by the harness.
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
    let mut linker = Linker::new(&parsed)?;
    let ids = imports
        .iter()
        .map(|(m, n, p, r)| linker.resolve(m, n, p, r))
        .collect::<Result<Vec<_>, _>>()?;
    let rules = build(&linker.entries(), &ids);
    if rules.is_empty() {
        return Err("expected at least one Sunbeam rule".into());
    }
    assemble(linker, rules, vec![], true)
}

pub(super) fn assemble(
    mut linker: Linker<'_>,
    rule_bodies: Vec<HarnessRule>,
    rule_data: Vec<u8>,
    needs_memory: bool,
) -> std::result::Result<Vec<u8>, String> {
    let parsed = linker.release;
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
    for (m, n, params, results) in &linker.added {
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
        let wasm_fn_idx = linker.defined(functions.len());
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
            ExternalKind::Func => (ExportKind::Func, linker.index(*idx)),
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
            body.instruction(&linker.instruction(op.clone()).map_err(|e| e.to_string())?);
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
    verify_unmodified_preservation(parsed, &wasm, linker.added.len() as u32)?;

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
    parsed: &ParsedModule<'_>,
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
        let mut open: Vec<(Vec<Option<i64>>, usize)> = vec![];
        for op in ops {
            match op {
                Operator::If { blockty }
                | Operator::Block { blockty }
                | Operator::Loop { blockty } => {
                    if matches!(op, Operator::If { .. }) {
                        stack.pop();
                    }
                    let results = match blockty {
                        wasmparser::BlockType::Empty => 0,
                        wasmparser::BlockType::Type(_) => 1,
                        wasmparser::BlockType::FuncType(idx) => {
                            match parsed.types.get(*idx as usize) {
                                Some((params, results)) if params.is_empty() => results.len(),
                                _ => {
                                    return Err(format!(
                                        "cannot isolate Certora rule memory across unsupported block type {idx} in function {body_idx}"
                                    ));
                                }
                            }
                        }
                    };
                    open.push((stack.clone(), results));
                }
                Operator::Else => {
                    if let Some((below, _)) = open.last() {
                        stack.clone_from(below);
                    }
                }
                Operator::End => {
                    if let Some((below, results)) = open.pop() {
                        stack = below;
                        stack.resize(stack.len() + results, None);
                    }
                }
                Operator::BrIf { .. } => {
                    stack.pop();
                }
                // Nothing after these runs before the construct ends.
                Operator::Br { .. } | Operator::Return | Operator::Unreachable => {}
                Operator::I32Const { value } => stack.push(Some(i64::from(*value))),
                Operator::I64Const { value } => stack.push(Some(*value)),
                Operator::LocalSet { .. } | Operator::Drop => {
                    stack.pop();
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
                    stack.truncate(stack.len().saturating_sub(scalar_inputs(op)?));
                    stack.push(None);
                }
            }
        }
    }
    buffers.finish()
}

fn verify_unmodified_preservation(
    before: &ParsedModule<'_>,
    after_wasm: &[u8],
    shift: u32,
) -> std::result::Result<(), String> {
    let after = parse_module(after_wasm)?;
    let orig_imports = before.imports.len() as u32;
    if !after.func_types.starts_with(&before.func_types) {
        return Err("instrumentation changed original function signatures".into());
    }
    if !after.types.starts_with(&before.types) {
        return Err("instrumentation altered original WASM types".into());
    }
    if after.imports.len() != before.imports.len() + shift as usize {
        return Err("unexpected import count after instrumentation".into());
    }
    if !after.imports.starts_with(&before.imports) {
        return Err("instrumentation altered an original import".into());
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
    if !after.data.starts_with(&before.data) {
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
            // Derive expected calls directly from the release, independently of Reencode.
            let preserved = match *bo {
                Operator::Call { function_index } if function_index >= orig_imports => {
                    *ao == Operator::Call {
                        function_index: function_index + shift,
                    }
                }
                _ => bo == ao,
            };
            if !preserved {
                return Err(format!(
                    "instrumentation altered instruction in original body {i}"
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{BlockType, ImportSection, Instruction as I, MemArg};

    const MEMORY: MemoryType = MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    };
    const ARG: MemArg = MemArg {
        offset: 7,
        align: 1,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    };

    // Construct both sides of preservation tests without using the instrumenter.
    fn fixture(extra_import: bool, instructions: &[I<'_>]) -> Vec<u8> {
        let mut types = TypeSection::new();
        types.ty().function([], []);
        types.ty().function([], [ValType::I32, ValType::I32]);
        types.ty().function([ValType::I32], []);
        let mut imports = ImportSection::new();
        imports.import("env", "original", EntityType::Function(0));
        if extra_import {
            imports.import("env", "extra", EntityType::Function(0));
        }
        let mut body = Function::new([(1, ValType::I32)]);
        for op in instructions {
            body.instruction(op);
        }
        body.instruction(&I::End);
        let mut module = Module::new();
        module
            .section(&types)
            .section(&imports)
            .section(FunctionSection::new().function(0))
            .section(MemorySection::new().memory(MEMORY))
            .section(
                ExportSection::new()
                    .export("import", ExportKind::Func, 0)
                    .export("entry", ExportKind::Func, imports.len()),
            )
            .section(CodeSection::new().function(&body));
        let bytes = module.finish();
        wasmparser::validate(&bytes).unwrap();
        bytes
    }

    #[test]
    fn rejects_ambiguous_release_imports_even_with_identical_types() {
        let mut types = TypeSection::new();
        types.ty().function([], []);
        types.ty().function([], [ValType::I64]);
        for ty in [0, 1] {
            let mut imports = ImportSection::new();
            imports.import("env", "duplicate", EntityType::Function(0));
            imports.import("env", "duplicate", EntityType::Function(ty));
            let mut module = Module::new();
            module.section(&types).section(&imports);
            let err = instrument_sunbeam(&module.finish(), &[], |_, _| unreachable!()).unwrap_err();
            assert_eq!(err, "ambiguous release import env.duplicate");
        }
    }

    #[test]
    fn checks_params_and_results_on_every_reuse_before_building_rules() {
        let release = fixture(false, &[]);
        for name in ["original", "new"] {
            for (params, results) in [(vec![ValType::I32], vec![]), (vec![], vec![ValType::I64])] {
                let mut imports = vec![];
                if name == "new" {
                    imports.push(("env".into(), name.into(), vec![], vec![]));
                }
                imports.push(("env".into(), name.into(), params, results));
                let err =
                    instrument_sunbeam(&release, &imports, |_, _| unreachable!()).unwrap_err();
                assert_eq!(err, format!("signature mismatch for env.{name}"));
            }
        }
    }

    #[test]
    fn checks_host_abi_on_first_registration() {
        let (module, name, arity) = crate::abi::import("has_contract_data").unwrap();
        let mut types = TypeSection::new();
        types
            .ty()
            .function(vec![ValType::I64; arity], [ValType::I32]);
        let mut release = Module::new();
        release.section(&types).section(ImportSection::new().import(
            module,
            name,
            EntityType::Function(0),
        ));
        let bad = (module.into(), name.into(), vec![], vec![ValType::I64]);
        for (wasm, requests) in [(release.finish(), vec![]), (fixture(false, &[]), vec![bad])] {
            let err = instrument_sunbeam(&wasm, &requests, |_, _| unreachable!()).unwrap_err();
            assert!(
                err.contains("signature mismatch") && err.contains("has_contract_data"),
                "{err}"
            );
        }
    }

    #[test]
    fn relocates_only_defined_calls_and_exports() {
        let release = fixture(false, &[I::Call(0), I::Call(1)]);
        let import = |name: &str| ("env".into(), name.into(), vec![], vec![]);
        let imports = [
            import("extra"),
            import("original"),
            import("extra"),
            import("other"),
        ];
        let wasm = instrument_sunbeam(&release, &imports, |entries, ids| {
            assert_eq!(ids, [1, 0, 1, 2]);
            assert_eq!(entries["import"], 0);
            assert_eq!(entries["entry"], 3);
            let mut rule = Function::new([]);
            rule.instruction(&I::Call(entries["entry"]))
                .instruction(&I::End);
            vec![("rule".into(), vec![], rule)]
        })
        .unwrap();
        let parsed = parse_module(&wasm).unwrap();
        assert_eq!(
            parsed.bodies[0].1,
            [
                Operator::Call { function_index: 0 },
                Operator::Call { function_index: 3 },
                Operator::End,
            ]
        );
        assert_eq!(
            parsed.bodies[1].1,
            [Operator::Call { function_index: 3 }, Operator::End]
        );
        assert_eq!(parsed.exports[2], ("rule".into(), ExternalKind::Func, 4));
    }

    #[test]
    fn preservation_rejects_valid_but_changed_instructions() {
        let body = |import, defined, arg| {
            [
                I::Block(BlockType::FunctionType(0)),
                I::Call(import),
                I::Call(defined),
                I::I32Const(5),
                I::I32Load(arg),
                I::Drop,
                I::End,
            ]
        };
        let release = fixture(false, &body(0, 1, ARG));
        let before = parse_module(&release).unwrap();
        let mut linker = Linker::new(&before).unwrap();
        linker.resolve("env", "extra", &[], &[]).unwrap();
        assert_eq!(
            assemble(linker, vec![], vec![], false).unwrap(),
            fixture(true, &body(0, 2, ARG))
        );
        let verify =
            |ops: &[I<'_>]| verify_unmodified_preservation(&before, &fixture(true, ops), 1);
        verify(&body(0, 2, ARG)).unwrap();
        for changed in [
            body(1, 2, ARG),
            body(0, 1, ARG),
            body(0, 2, MemArg { offset: 8, ..ARG }),
            body(0, 2, MemArg { align: 2, ..ARG }),
        ] {
            assert!(
                verify(&changed)
                    .unwrap_err()
                    .contains("altered instruction")
            );
        }
        let mut changed = body(0, 2, ARG);
        changed[0] = I::Block(BlockType::Empty);
        assert!(
            verify(&changed)
                .unwrap_err()
                .contains("altered instruction")
        );
        assert!(verify(&[]).unwrap_err().contains("altered original body"));
    }

    #[test]
    fn rejects_unmodeled_operators_even_without_rule_memory() {
        for ops in [
            vec![I::I32Const(0), I::BrTable(vec![0].into(), 0)],
            vec![I::I32Const(0), I::I32Extend8S, I::Drop],
            vec![I::F32Const(1.0.into()), I::Drop],
        ] {
            let wasm = fixture(false, &ops);
            let err =
                instrument_sunbeam(&wasm, &[], |_, _| panic!("accepted {ops:?}")).unwrap_err();
            assert!(err.contains("unsupported WASM operator"), "{err}");
        }
    }

    fn assert_unsupported(module: Module, expected: &str) {
        let bytes = module.finish();
        wasmparser::validate(&bytes).unwrap();
        let Err(err) = parse_module(&bytes) else {
            panic!("expected {expected}");
        };
        assert!(err.contains(expected), "{err}");
    }

    #[test]
    fn rejects_subtypes_and_explicit_recursion_groups() {
        use wasm_encoder::{CompositeInnerType, CompositeType, FuncType, SubType};
        let function = SubType {
            is_final: true,
            supertype_idxs: vec![],
            composite_type: CompositeType {
                inner: CompositeInnerType::Func(FuncType::new([], [])),
                shared: false,
                descriptor: None,
                describes: None,
            },
        };
        let mut types = TypeSection::new();
        types.ty().subtype(&SubType {
            is_final: false,
            ..function.clone()
        });
        let mut module = Module::new();
        module.section(&types);
        assert_unsupported(module, "unsupported WASM type declaration");

        // A valid module would fail on the non-final parent before reaching its child.
        let mut child = wasmparser::SubType::func(wasmparser::FuncType::new([], []), false);
        child
            .supertype_idxs
            .push(wasmparser::PackedIndex::from_module_index(0).unwrap());
        assert!(plain_function(&child).is_err());

        for count in [1, 2] {
            let mut types = TypeSection::new();
            types.ty().rec(vec![function.clone(); count]);
            let mut module = Module::new();
            module.section(&types);
            assert_unsupported(module, "unsupported explicit WASM recursion group");
        }
    }

    #[test]
    fn rejects_lossy_memory_and_initializer_conversion() {
        for memory in [
            MemoryType {
                memory64: true,
                ..MEMORY
            },
            MemoryType {
                shared: true,
                maximum: Some(1),
                ..MEMORY
            },
        ] {
            let mut module = Module::new();
            module.section(MemorySection::new().memory(memory));
            assert_unsupported(module, "unsupported WASM memory");
        }

        let offset = ConstExpr::i32_const(0)
            .with_i32_const(RULE_DATA_BASE)
            .with_i32_add();
        let mut module = Module::new();
        module
            .section(MemorySection::new().memory(MEMORY))
            .section(DataSection::new().active(0, &offset, [1]));
        assert_unsupported(module, "unsupported data offset");

        let mut module = Module::new();
        module.section(GlobalSection::new().global(
            GlobalType {
                val_type: ValType::I32,
                mutable: false,
                shared: false,
            },
            &offset,
        ));
        assert_unsupported(module, "unsupported global init");
    }

    #[test]
    fn isolation_rejects_parameterized_blocks() {
        let bytes = fixture(
            false,
            &[
                I::I32Const(0),
                I::Block(BlockType::FunctionType(2)),
                I::Drop,
                I::End,
            ],
        );
        let parsed = parse_module(&bytes).unwrap();
        let err = verify_rule_memory_isolation(&parsed, &[]).unwrap_err();
        assert!(err.contains("unsupported block type 2"), "{err}");
    }

    #[test]
    fn isolation_checks_access_width_offset_and_stack_effects() {
        let isolate = |ops: &[I<'_>]| {
            let wasm = fixture(false, ops);
            let parsed = parse_module(&wasm).unwrap();
            verify_rule_memory_isolation(&parsed, &[])
        };
        let base = RULE_DATA_BASE - ARG.offset as i32;
        let load = |addr| [I::I32Const(addr), I::I64Load(ARG), I::Drop];
        let store = |addr| [I::I32Const(addr), I::I64Const(0), I::I64Store16(ARG)];
        isolate(&load(base - 8)).unwrap();
        isolate(&store(base - 2)).unwrap();
        // Computing the stored value consumes two operands, leaving the
        // independent, constant store address below them intact.
        let computed = |address| {
            [
                I::I32Const(address),
                I::I32Const(1),
                I::LocalGet(0),
                I::I32Add,
                I::I32Store(ARG),
            ]
        };
        isolate(&computed(base - 4)).unwrap();
        assert!(
            isolate(&computed(base - 3))
                .unwrap_err()
                .contains("overlaps")
        );
        assert!(isolate(&load(base - 7)).unwrap_err().contains("overlaps"));
        assert!(isolate(&store(base - 1)).unwrap_err().contains("overlaps"));
        assert!(isolate(&[I::I32Const(1), I::MemoryGrow(0), I::Drop]).is_err());
        // Dropping just one of two block results must not expose the known
        // address underneath as the apparent operand of the load.
        let err = isolate(&[
            I::I32Const(0),
            I::Block(BlockType::FunctionType(1)),
            I::I32Const(RULE_DATA_BASE),
            I::I32Const(0),
            I::End,
            I::Drop,
            I::I32Load(ARG),
            I::Drop,
            I::Drop,
        ])
        .unwrap_err();
        assert!(err.contains("non-constant load"), "{err}");
    }
}
