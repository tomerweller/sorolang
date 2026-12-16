//! Encode public signatures and data types as Soroban XDR.
use super::*;
pub(super) fn ty(c: &Contract, name: &str, at: usize) -> Result<ScSpecTypeDef> {
    Ok(match name {
        _ if let Some(fields) = crate::ir::tuple_fields(name) => {
            ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
                value_types: fields
                    .map(|field| ty(c, field, at))
                    .collect::<Result<Vec<_>>>()?
                    .try_into()
                    .map_err(|_| (at, "tuple too large".into()))?,
            }))
        }
        _ if let Some(inner) = crate::ir::option_inner(name) => {
            ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
                value_type: Box::new(ty(c, inner, at)?),
            }))
        }
        _ if let Some((key, value)) = crate::ir::map_types(name) => {
            ScSpecTypeDef::Map(Box::new(ScSpecTypeMap {
                key_type: Box::new(ty(c, key, at)?),
                value_type: Box::new(ty(c, value, at)?),
            }))
        }
        "Unit" => ScSpecTypeDef::Void,
        "Val" => ScSpecTypeDef::Val,
        "Bytes" => ScSpecTypeDef::Bytes,
        "u64" => ScSpecTypeDef::U64,
        "i32" => ScSpecTypeDef::I32,
        "u256" => ScSpecTypeDef::U256,
        "i256" => ScSpecTypeDef::I256,
        "i64" => ScSpecTypeDef::I64,
        "u128" => ScSpecTypeDef::U128,
        _ if let Some(n) = crate::ir::byte_length(name) => {
            ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n })
        }
        _ if let Some(inner) = crate::ir::element(name) => {
            ScSpecTypeDef::Vec(Box::new(ScSpecTypeVec {
                element_type: Box::new(ty(c, inner, at)?),
            }))
        }
        "u32" => ScSpecTypeDef::U32,
        "i128" => ScSpecTypeDef::I128,
        "MuxedAddress" => ScSpecTypeDef::MuxedAddress,
        "bool" => ScSpecTypeDef::Bool,
        "Address" => ScSpecTypeDef::Address,
        "Symbol" => ScSpecTypeDef::Symbol,
        "String" => ScSpecTypeDef::String,
        _ if c.records.contains_key(name)
            || c.enums.contains_key(name)
            || c.schemas.contains_key(name) =>
        {
            ScSpecTypeDef::Udt(ScSpecTypeUdt {
                name: name.try_into().unwrap(),
            })
        }
        _ => return Err((at, format!("unknown type `{name}`"))),
    })
}

pub(super) fn function(c: &Contract, f: &Func) -> Result<Vec<u8>> {
    let mut inputs = vec![];
    for (n, t) in &f.params {
        inputs.push(ScSpecFunctionInputV0 {
            doc: c.doc(&format!("fn {}.{n}", f.name)),
            name: n
                .as_str()
                .try_into()
                .map_err(|_| (f.at, "parameter name too long".into()))?,
            type_: ty(c, t, f.at)?,
        });
    }
    let outputs = if let Some(throws) = &f.throws {
        // Older SDKs encode () as an empty tuple; explicit Unit uses Void.
        // Both return an unwrapped Void at runtime.
        let ok = if f.name == "__constructor" {
            ScSpecTypeDef::Void
        } else if f.output == "void" {
            ScSpecTypeDef::Tuple(Box::default())
        } else {
            ty(c, &f.output, f.at)?
        };
        let error = match throws {
            Throws::HostError => ScSpecTypeDef::Error,
            Throws::Group { name: group, .. } => ScSpecTypeDef::Udt(ScSpecTypeUdt {
                name: group.as_str().try_into().unwrap(),
            }),
        };
        vec![ScSpecTypeDef::Result(Box::new(ScSpecTypeResult {
            ok_type: Box::new(ok),
            error_type: Box::new(error),
        }))]
    } else if f.output == "void" {
        vec![]
    } else {
        vec![ty(c, &f.output, f.at)?]
    };
    ScSpecEntry::FunctionV0(ScSpecFunctionV0 {
        doc: c.doc(&format!("fn {}", f.name)),
        name: ScSymbol(f.name.as_str().try_into().unwrap()),
        inputs: inputs.try_into().unwrap(),
        outputs: outputs.try_into().unwrap(),
    })
    .to_xdr(Limits::none())
    .map_err(|e| (f.at, e.to_string()))
}

pub(super) fn definitions(c: &Contract) -> Result<Vec<u8>> {
    // The contract spec describes the public ABI, not compiler temporaries.
    let mut visible = std::collections::BTreeSet::new();
    let mut work = Vec::new();
    for f in c.functions.iter().filter(|f| f.public) {
        work.push(f.output.as_str());
        work.extend(f.params.iter().map(|(_, t)| t.as_str()));
    }
    work.extend(c.public_types.iter().map(String::as_str));
    for event in c.events.values().filter(|e| !e.private) {
        work.extend(event.fields.iter().map(|(_, t)| t.as_str()));
    }
    while let Some(t) = work.pop() {
        if !visible.insert(t) {
            continue;
        }
        if let Some(inner) = t.split_once('<').and_then(|(_, s)| s.strip_suffix('>')) {
            // Nested containers may refer to types that are only used in events.
            work.extend(inner.split(['<', '>', ',']).filter(|s| !s.is_empty()));
        }
        if let Some(fields) = c.records.get(t) {
            work.extend(fields.iter().map(|(_, ty)| ty.as_str()));
        }
        if let Some(schema) = c.schemas.get(t) {
            work.extend(schema.types());
        }
    }
    let mut entries = vec![];
    for (n, schema) in &c.schemas {
        if !visible.contains(n.as_str()) {
            continue;
        }
        let name = n.as_str().try_into().unwrap();
        entries.push(match schema {
            Schema::Tuple(types) => {
                let mut fields = vec![];
                for (i, t) in types.iter().enumerate() {
                    fields.push(ScSpecUdtStructFieldV0 {
                        doc: c.doc(&format!("type {n}.{i}")),
                        name: i.to_string().as_str().try_into().unwrap(),
                        type_: ty(c, t, 0)?,
                    });
                }
                ScSpecEntry::UdtStructV0(ScSpecUdtStructV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    fields: fields.try_into().unwrap(),
                    ..Default::default()
                })
            }
            Schema::Numeric(variants) => {
                let cases = variants
                    .iter()
                    .map(|(tag, value)| ScSpecUdtEnumCaseV0 {
                        name: tag.as_str().try_into().unwrap(),
                        value: *value,
                        doc: c.doc(&format!("type {n}.{tag}")),
                    })
                    .collect::<Vec<_>>();
                ScSpecEntry::UdtEnumV0(ScSpecUdtEnumV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    cases: cases.try_into().unwrap(),
                    ..Default::default()
                })
            }
            Schema::Union(variants) => {
                let mut cases = vec![];
                for (tag, fields) in variants {
                    let name = tag.as_str().try_into().unwrap();
                    let doc = c.doc(&format!("type {n}.{tag}"));
                    cases.push(if fields.is_empty() {
                        ScSpecUdtUnionCaseV0::VoidV0(ScSpecUdtUnionCaseVoidV0 { name, doc })
                    } else {
                        let types = fields
                            .iter()
                            .map(|t| ty(c, t, 0))
                            .collect::<Result<Vec<_>>>()?;
                        ScSpecUdtUnionCaseV0::TupleV0(ScSpecUdtUnionCaseTupleV0 {
                            name,
                            doc,
                            type_: types.try_into().unwrap(),
                        })
                    });
                }
                ScSpecEntry::UdtUnionV0(ScSpecUdtUnionV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    cases: cases.try_into().unwrap(),
                    ..Default::default()
                })
            }
        });
    }
    for (n, fields) in &c.records {
        if !visible.contains(n.as_str()) {
            continue;
        }
        let mut spec = vec![];
        for (field, t) in fields {
            spec.push(ScSpecUdtStructFieldV0 {
                doc: c.doc(&format!("type {n}.{field}")),
                name: field.as_str().try_into().unwrap(),
                type_: ty(c, t, 0)?,
            });
        }
        spec.sort_by(|a, b| a.name.cmp(&b.name));
        entries.push(ScSpecEntry::UdtStructV0(ScSpecUdtStructV0 {
            doc: c.doc(&format!("type {n}")),
            name: n.as_str().try_into().unwrap(),
            fields: spec.try_into().unwrap(),
            ..Default::default()
        }));
    }
    for (n, variants) in &c.enums {
        if !visible.contains(n.as_str()) {
            continue;
        }
        let cases = variants
            .iter()
            .map(|v| {
                ScSpecUdtUnionCaseV0::VoidV0(ScSpecUdtUnionCaseVoidV0 {
                    name: v.as_str().try_into().unwrap(),
                    doc: c.doc(&format!("type {n}.{v}")),
                })
            })
            .collect::<Vec<_>>();
        entries.push(ScSpecEntry::UdtUnionV0(ScSpecUdtUnionV0 {
            doc: c.doc(&format!("type {n}")),
            name: n.as_str().try_into().unwrap(),
            cases: cases.try_into().unwrap(),
            ..Default::default()
        }));
    }
    let mut groups = c.error_groups.clone();
    for name in c.errors.standalone() {
        groups.entry("Error".into()).or_default().push(name.into());
    }
    for (group, names) in groups {
        let cases = names
            .iter()
            .map(|n| ScSpecUdtErrorEnumCaseV0 {
                name: n.as_str().try_into().unwrap(),
                value: *c.errors.get(&format!("{group}.{n}")).unwrap(),
                doc: c.doc(&format!("error {group}.{n}")),
            })
            .collect::<Vec<_>>();
        entries.push(ScSpecEntry::UdtErrorEnumV0(ScSpecUdtErrorEnumV0 {
            doc: c.doc(&format!("errors {group}")),
            name: group.try_into().unwrap(),
            cases: cases
                .try_into()
                .map_err(|_| (0, "too many error cases".to_string()))?,
            ..Default::default()
        }));
    }
    for (name, event) in &c.events {
        if event.private {
            continue;
        }
        let mut params = vec![];
        for (i, (field, t)) in event.fields.iter().enumerate() {
            params.push(ScSpecEventParamV0 {
                doc: c.doc(&format!("event {name}.{field}")),
                name: field.as_str().try_into().unwrap(),
                type_: ty(c, t, event.at)?,
                location: if i < event.topics {
                    ScSpecEventParamLocationV0::TopicList
                } else {
                    ScSpecEventParamLocationV0::Data
                },
            });
        }
        let prefix_topics = event
            .prefix
            .iter()
            .map(|s| ScSymbol(s.as_str().try_into().unwrap()))
            .collect::<Vec<_>>();
        entries.push(ScSpecEntry::EventV0(ScSpecEventV0 {
            doc: c.doc(&format!("event {name}")),
            lib: Default::default(),
            name: name.as_str().try_into().unwrap(),
            prefix_topics: prefix_topics.try_into().unwrap(),
            params: params.try_into().unwrap(),
            data_format: match event.format {
                EventFormat::Map => ScSpecEventDataFormat::Map,
                EventFormat::Vec => ScSpecEventDataFormat::Vec,
                EventFormat::Single => ScSpecEventDataFormat::SingleValue,
            },
        }));
    }
    let mut bytes = vec![];
    for entry in entries {
        bytes.extend(
            entry
                .to_xdr(Limits::none())
                .map_err(|e| (0, e.to_string()))?,
        )
    }
    Ok(bytes)
}
