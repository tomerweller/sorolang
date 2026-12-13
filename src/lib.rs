//! Compile Soro contracts to Soroban WASM or generate Lean models of the checked IR.

mod abi;
mod backend;
mod ir;
mod lean;
mod modules;
mod syntax;
mod test_runner;
mod tooling;
pub use test_runner::{run_named_tests, run_test_file, run_tests};
pub use tooling::format_source;
type Result<T> = std::result::Result<T, (usize, String)>;

pub fn compile(source: &str) -> std::result::Result<Vec<u8>, String> {
    compile_for_protocol(source, 30)
}

pub fn compile_for_protocol(source: &str, protocol: u32) -> std::result::Result<Vec<u8>, String> {
    if !matches!(protocol, 28 | 30) {
        return Err("supported target protocols: 28, 30".into());
    }
    process(source, |ir| backend::emit(ir, protocol))
}

pub fn analyze(source: &str) -> std::result::Result<String, String> {
    process(source, |ir| Ok(ir.report()))
}

/// Generate a standalone Lean model with the logical host included.
/// Checking the generated definitions alone proves no contract property.
pub fn emit_lean(source: &str) -> std::result::Result<String, String> {
    process(source, lean::emit)
}
/// Generate `SoroHost.lean` for use with [`emit_shared_lean`].
pub use lean::runtime as lean_host;
/// Generate a contract module importing `SoroHost` for cross-contract proofs.
/// Compile the output of [`lean_host`] first, using the same compiler revision.
pub fn emit_shared_lean(source: &str) -> std::result::Result<String, String> {
    process(source, lean::shared)
}
/// List static model dependencies across all branches, independently of any proof.
pub fn lean_assumptions(source: &str) -> std::result::Result<String, String> {
    process(source, lean::assumptions)
}

fn process<T>(
    source: &str,
    f: impl FnOnce(&ir::Typed) -> Result<T>,
) -> std::result::Result<T, String> {
    syntax::parse(source)
        .and_then(modules::expand)
        .and_then(ir::check)
        .and_then(|c| f(&c))
        .map_err(|(at, msg)| {
            let before = &source[..at];
            let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
            let column = before.rsplit('\n').next().unwrap().chars().count() + 1;
            format!("{line}:{column}: {msg}")
        })
}

use soroban_env_common::{
    Val, meta,
    xdr::{self, Limits, ScSpecEntry, ScSpecFunctionV0, ScSpecTypeDef, ScSymbol, WriteXdr},
};
use wasm_encoder::{
    CodeSection, CustomSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
    Module, TypeSection, ValType,
};

/// M0: emit one zero-argument entry point returning a Soroban u32.
pub fn constant_contract(name: &str, value: u32) -> std::result::Result<Vec<u8>, xdr::Error> {
    let spec = ScSpecEntry::FunctionV0(ScSpecFunctionV0 {
        doc: Default::default(),
        name: ScSymbol(name.try_into()?),
        inputs: Default::default(),
        outputs: vec![ScSpecTypeDef::U32].try_into()?,
    });

    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I64]);
    module.section(&types);
    module.section(FunctionSection::new().function(0));
    module.section(ExportSection::new().export(name, ExportKind::Func, 0));

    // Soroban expects a tagged Val at the boundary, not a raw integer.
    let result: Val = Val::from_u32(value).into();
    let mut body = Function::new([]);
    body.instruction(&Instruction::I64Const(result.get_payload() as i64));
    body.instruction(&Instruction::End);
    module.section(CodeSection::new().function(&body));
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: meta::XDR.as_slice().into(),
    });
    module.section(&CustomSection {
        name: "contractspecv0".into(),
        data: spec.to_xdr(Limits::none())?.into(),
    });
    Ok(module.finish())
}
