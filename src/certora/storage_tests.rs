use super::*;
use soroban_env_common::meta;
use soroban_env_host::{Env, EnvBase, Host, StorageType, TryFromVal, Val};
use wasm_encoder::{
    CodeSection, CustomSection, EntityType, ExportKind, ExportSection, FunctionSection,
    ImportSection, MemorySection, MemoryType, Module, TypeSection, ValType::I64,
};

// Run the proof emitter's actual presence check on Soroban, independently of
// contract lowering. The caller supplies the raw key for the only ledger write.
fn probe(field: &str, indices: &[&str]) -> Vec<u8> {
    let contract = crate::syntax::parse(
        "contract Keys {
            persistent number: u32 key 4294967295
            persistent tagged[i: u32, j: u32]: u32 key ['K', i, j]
            pub fn f() {}
        }",
        std::path::Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    let mut import = |name| {
        let (module, field, arity) = crate::abi::import(name);
        let id = types.len();
        types.ty().function(vec![I64; arity], [I64]);
        imports.import(module, field, EntityType::Function(id));
        id
    };
    let put = import("put_contract_data");
    let imp = Imports {
        has_data_fn: import("has_contract_data"),
        vec_from_mem_fn: import("vec_new_from_linear_memory"),
        ..Default::default()
    };
    let (mut data, mut symbols) = Default::default();
    let mut rb = RuleBuilder::new(&contract, &imp, &mut data, &mut symbols);
    let key = rb.add_param(I64);
    rb.seq(&[
        I::LocalGet(key),
        I::I64Const(Val::from_u32(1).to_val().get_payload() as i64),
        I::I64Const(StorageType::Persistent as i64),
        I::Call(put),
        I::Drop,
    ]);
    let keys = indices
        .iter()
        .map(|s| Term::Literal(s.to_string()))
        .collect::<Vec<_>>();
    rb.presence(field, &keys).unwrap();
    rb.emit(I::I64ExtendI32U);
    let (params, body) = rb.finish();
    let id = types.len();
    types.ty().function(params, [I64]);
    let mut module = Module::new();
    module.section(&types).section(&imports);
    module.section(FunctionSection::new().function(id));
    module.section(MemorySection::new().memory(MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    }));
    module.section(
        ExportSection::new()
            .export("memory", ExportKind::Memory, 0)
            .export("probe", ExportKind::Func, id),
    );
    module.section(CodeSection::new().function(&body));
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: meta::XDR.as_slice().into(),
    });
    module.finish()
}

#[test]
fn proof_presence_detects_only_writes_to_the_declared_key() {
    let host = Host::test_host_with_recording_footprint();
    let symbol = |s: &str| Val::from(Symbol::try_from_val(&host, &s).unwrap());
    let vector = |args: &[Val]| Val::from(host.vec_new_from_slice(args).unwrap());
    let detects = |wasm: &[u8], key| {
        let id = host.register_test_contract_wasm(wasm);
        let result = host
            .call(
                id,
                Symbol::try_from_small_str("probe").unwrap(),
                host.vec_new_from_slice(&[key]).unwrap(),
            )
            .unwrap();
        bool::try_from_val(&host, &result).unwrap()
    };
    let number = probe("number", &[]);
    assert!(!detects(&number, symbol("4294967295")));
    assert!(!detects(&number, (u32::MAX - 1).into()));
    assert!(detects(&number, u32::MAX.into()));

    let tagged = probe("tagged", &["7", "9"]);
    let (tag, a, b) = (symbol("K"), 7u32.into(), 9u32.into());
    assert!(!detects(&tagged, vector(&[tag])));
    assert!(!detects(&tagged, vector(&[symbol("Other"), a, b])));
    assert!(!detects(&tagged, vector(&[tag, b, a])));
    assert!(detects(&tagged, vector(&[tag, a, b])));
}
