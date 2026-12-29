//! Account for the original encoded bytes without rewriting the module.
use serde::Serialize;
use sha2::{Digest, Sha256};
use wasmparser::{BinaryReader, Parser, Validator};

/// Read the single stable Soroban interface version declared by a module.
pub fn protocol(wasm: &[u8]) -> Result<u32, String> {
    use soroban_env_common::xdr::{Limited, Limits, ReadXdr, ScEnvMetaEntry};
    let mut protocol = None;
    for payload in Parser::new(0).parse_all(wasm) {
        if let wasmparser::Payload::CustomSection(section) = payload.map_err(|e| e.to_string())?
            && section.name() == "contractenvmetav0"
        {
            let mut data = section.data();
            while !data.is_empty() {
                let ScEnvMetaEntry::ScEnvMetaKindInterfaceVersion(v) =
                    ScEnvMetaEntry::read_xdr(&mut Limited::new(&mut data, Limits::none()))
                        .map_err(|e| e.to_string())?;
                if v.pre_release != 0 {
                    return Err(format!("unsupported prerelease interface {v:?}"));
                }
                if protocol.replace(v.protocol).is_some() {
                    return Err("duplicate contractenvmetav0 interface version".into());
                }
            }
        }
    }
    protocol.ok_or_else(|| "missing contractenvmetav0".into())
}

#[derive(Debug, Serialize)]
pub struct Sizes {
    pub full: usize,
    pub core: usize,
    custom: usize,
    contractspecv0: usize,
    pub sha256: String,
}

pub fn measure(bytes: &[u8]) -> Result<Sizes, String> {
    if !Parser::is_core_wasm(bytes) {
        return Err("expected a core WASM module".into());
    }
    Validator::new()
        .validate_all(bytes)
        .map_err(|e| e.to_string())?;
    let mut sizes = Sizes {
        full: bytes.len(),
        core: 8,
        custom: 0,
        contractspecv0: 0,
        sha256: format!("{:x}", Sha256::digest(bytes)),
    };
    let mut reader = BinaryReader::new(&bytes[8..], 8);
    while !reader.eof() {
        let start = reader.bytes_remaining();
        let id = reader.read_u8().map_err(|e| e.to_string())?;
        // read_reader consumes the original length LEB and the entire payload.
        let mut section = reader.read_reader().map_err(|e| e.to_string())?;
        let length = start - reader.bytes_remaining();
        if id == 0 {
            sizes.custom += length;
            if section.read_string().map_err(|e| e.to_string())? == "contractspecv0" {
                sizes.contractspecv0 += length;
            }
        } else {
            sizes.core += length;
        }
    }
    assert_eq!(sizes.full, sizes.core + sizes.custom);
    Ok(sizes)
}

#[test]
fn original_ranges_include_framing() {
    let header = b"\0asm\x01\0\0\0";
    // Padded length on the type section; a memory and no code section.
    let types = b"\x01\x81\0\0";
    let memory = b"\x05\x03\x01\0\x01";
    let plain = [header.as_slice(), types, memory].concat();
    let sizes = measure(&plain).unwrap();
    assert_eq!((sizes.core, sizes.custom), (17, 0));
    let spec = b"\0\x0f\x0econtractspecv0";
    let mut decorated = [header.as_slice(), spec, types, b"\0\x82\x01\x01x"].concat();
    decorated.extend([0; 128]);
    decorated.extend(memory);
    decorated.extend(spec);
    let sizes = measure(&decorated).unwrap();
    assert_eq!(
        (sizes.core, sizes.custom, sizes.contractspecv0),
        (17, 167, 34)
    );
    decorated.pop();
    assert!(measure(&decorated).is_err());
    assert!(measure(b"\0asm\x01\0\0\0\0\x01\x03").is_err());
    assert!(measure(b"\0asm\x0d\0\x01\0").is_err());
}
