use soroban_env_common::{
    Val, meta,
    xdr::{self, Limits, ScSpecEntry, ScSpecFunctionV0, ScSpecTypeDef, ScSymbol, WriteXdr},
};
use wasm_encoder::{
    CodeSection, CustomSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
    Module, TypeSection, ValType,
};

/// Emit a minimal module with one zero-argument function returning `value`
/// as a Soroban `u32`. This bypasses the Soro parser and type checker.
///
/// The export must be a Soroban symbol (at most 32 ASCII letters, digits
/// or underscores) outside the host-reserved `__` namespace.
pub fn constant_contract(name: &str, value: u32) -> std::result::Result<Vec<u8>, xdr::Error> {
    // The XDR string bound alone does not guarantee a callable symbol.
    if !crate::syntax::valid_symbol(name) || name.starts_with("__") {
        return Err(xdr::Error::Invalid);
    }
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
