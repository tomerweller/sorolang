//! The pinned host reports the increase over the invocation-wide peak.
//! Demonstrate both the prior-sibling effect and a real allocation increase.
use super::*;
use wasmparser::{Parser, Payload};

#[test]
fn sibling_peak_control() {
    let compile = |src| {
        let c = syntax::parse(src, Path::new(".")).unwrap();
        compile_contract(c).unwrap().wasm
    };
    let parent = compile(
        r#"contract Parent {
        interface Child { fn ping(n: u32) -> Bytes }
        pub fn run(a: Address, b: Address, extra: u32) -> Bytes {
            let first = call Child(a).ping(extra)
            return call Child(b).ping(0)
        }
    }"#,
    );
    let child = compile(
        r#"contract Child {
        pub fn ping(n: u32) -> Bytes { return bytes("ok") }
    }"#,
    );
    let pages = |initial| {
        use wasm_encoder::{
            CodeSection, Encode, Instruction, MemorySection, MemoryType, Module, RawSection,
        };
        let mut module = Module::new();
        let mut code = CodeSection::new();
        for payload in Parser::new(0).parse_all(&child) {
            match payload.unwrap() {
                Payload::MemorySection(_) => {
                    module.section(MemorySection::new().memory(MemoryType {
                        minimum: initial,
                        maximum: None,
                        memory64: false,
                        shared: false,
                        page_size_log2: None,
                    }));
                }
                Payload::CodeSectionStart { count, .. } => assert_eq!(count, 1),
                Payload::CodeSectionEntry(body) => {
                    let start = body.get_operators_reader().unwrap().original_position()
                        - body.range().start;
                    let (locals, ops) = body.as_bytes().split_at(start as usize);
                    let mut raw = locals.to_vec();
                    // Decode the u32 from the high half of the Soroban Val.
                    for op in [
                        Instruction::LocalGet(0),
                        Instruction::I64Const(32),
                        Instruction::I64ShrU,
                        Instruction::I32WrapI64,
                        Instruction::MemoryGrow(0),
                        Instruction::Drop,
                    ] {
                        op.encode(&mut raw);
                    }
                    raw.extend_from_slice(ops);
                    module.section(code.raw(&raw));
                }
                other => {
                    if let Some((id, range)) = other.as_section() {
                        module.section(&RawSection {
                            id,
                            data: &child[range.start as usize..range.end as usize],
                        });
                    }
                }
            }
        }
        module.finish()
    };
    let run = |extra: u32, target| {
        let h = Host::test_host_with_recording_footprint();
        let deploy = |wasm: &[u8], salt| {
            h.register_test_contract_wasm_from_source_account(
                wasm,
                AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([17; 32]))),
                [salt; 32],
            )
            .unwrap()
        };
        let root = deploy(&parent, 1);
        let a = deploy(&pages(1), 2);
        let b = deploy(&pages(target), 3);
        h.enable_invocation_metering();
        h.enable_debug().unwrap();
        let result = h
            .call(
                root,
                Symbol::try_from_val(&h, &"run").unwrap(),
                h.vec_new_from_slice(&[a.into(), b.into(), Val::from_u32(extra).into()])
                    .unwrap(),
            )
            .unwrap();
        assert_eq!(
            ScVal::try_from_val(&h, &result).unwrap(),
            ScVal::Bytes(b"ok".to_vec().try_into().unwrap())
        );
        let mut frames = nested(&h, &h.get_diagnostic_events().unwrap().0).unwrap();
        assert_eq!(frames.len(), 2);
        frames.pop().unwrap()
    };
    let base = run(0, 2);
    let larger = run(0, 3);
    assert!(base.counters[1] > 0);
    assert_eq!(larger.counters[1] - base.counters[1], 65536);
    for (pages, direct) in [(2, base), (3, larger)] {
        let masked = run(4, pages);
        assert_eq!(direct.identity, masked.identity);
        assert_eq!(direct.data, masked.data);
        assert_eq!(direct.counters[0], masked.counters[0]);
        assert_eq!(masked.counters[1], 0);
        assert!(higher(&direct.counters, &masked.counters));
    }
}
