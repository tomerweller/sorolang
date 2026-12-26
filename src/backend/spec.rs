//! Encode public signatures and data types as Soroban XDR.
use super::*;

fn xdr_str<const N: u32>(text: &str, at: usize, what: &str) -> Result<StringM<N>> {
    text.try_into()
        .map_err(|_| (at, format!("{what} exceeds {N}-byte Soroban spec limit")))
}

fn xdr_vec<T, const N: u32>(items: Vec<T>, at: usize, what: &str) -> Result<VecM<T, N>> {
    items
        .try_into()
        .map_err(|_| (at, format!("{what} exceeds {N}-item Soroban spec limit")))
}

pub(super) fn ty(c: &Contract, t: &Type, at: usize) -> Result<ScSpecTypeDef> {
    Ok(match t {
        Type::Tuple(fields) => ScSpecTypeDef::Tuple(Box::new(ScSpecTypeTuple {
            value_types: xdr_vec(
                fields
                    .iter()
                    .map(|field| ty(c, field, at))
                    .collect::<Result<Vec<_>>>()?,
                at,
                "tuple",
            )?,
        })),
        Type::Optional(inner) => ScSpecTypeDef::Option(Box::new(ScSpecTypeOption {
            value_type: Box::new(ty(c, inner, at)?),
        })),
        Type::Map(key, value) => ScSpecTypeDef::Map(Box::new(ScSpecTypeMap {
            key_type: Box::new(ty(c, key, at)?),
            value_type: Box::new(ty(c, value, at)?),
        })),
        Type::Fixed(n) => ScSpecTypeDef::BytesN(ScSpecTypeBytesN { n: *n }),
        Type::Vector(inner) => ScSpecTypeDef::Vec(Box::new(ScSpecTypeVec {
            element_type: Box::new(ty(c, inner, at)?),
        })),

        Type::Unit => ScSpecTypeDef::Void,
        Type::Val => ScSpecTypeDef::Val,
        Type::Bytes => ScSpecTypeDef::Bytes,
        Type::U64 => ScSpecTypeDef::U64,
        Type::I32 => ScSpecTypeDef::I32,
        Type::U256 => ScSpecTypeDef::U256,
        Type::I256 => ScSpecTypeDef::I256,
        Type::I64 => ScSpecTypeDef::I64,
        Type::U128 => ScSpecTypeDef::U128,
        Type::U32 => ScSpecTypeDef::U32,
        Type::I128 => ScSpecTypeDef::I128,
        Type::MuxedAddress => ScSpecTypeDef::MuxedAddress,
        Type::Bool => ScSpecTypeDef::Bool,
        Type::Address => ScSpecTypeDef::Address,
        Type::Symbol => ScSpecTypeDef::Symbol,
        Type::String => ScSpecTypeDef::String,
        Type::Named(name)
            if c.records.contains_key(name)
                || c.enums.contains_key(name)
                || c.schemas.contains_key(name) =>
        {
            ScSpecTypeDef::Udt(ScSpecTypeUdt {
                name: xdr_str(name, at, "type name")?,
            })
        }
        Type::Named(_) | Type::Void => return Err((at, format!("unknown type `{t}`"))),
    })
}

pub(super) fn function(c: &Contract, f: &Func) -> Result<Vec<u8>> {
    let mut inputs = vec![];
    for (n, t) in &f.params {
        inputs.push(ScSpecFunctionInputV0 {
            doc: c.doc(&format!("fn {}.{n}", f.name)),
            name: xdr_str(n, f.at, "parameter name")?,
            type_: ty(c, t, f.at)?,
        });
    }
    let outputs = if let Some(throws) = &f.throws {
        // Older SDKs encode () as an empty tuple; explicit Unit uses Void.
        // Both return an unwrapped Void at runtime.
        let ok = if f.tuple_success {
            ScSpecTypeDef::Tuple(Box::default())
        } else if f.output == Type::Void {
            ScSpecTypeDef::Void
        } else {
            ty(c, &f.output, f.at)?
        };
        let error = match throws {
            Throws::HostError => ScSpecTypeDef::Error,
            Throws::Group { name: group, .. } => ScSpecTypeDef::Udt(ScSpecTypeUdt {
                name: xdr_str(group, f.at, "error group name")?,
            }),
        };
        vec![ScSpecTypeDef::Result(Box::new(ScSpecTypeResult {
            ok_type: Box::new(ok),
            error_type: Box::new(error),
        }))]
    } else if f.output == Type::Void {
        vec![]
    } else {
        vec![ty(c, &f.output, f.at)?]
    };
    ScSpecEntry::FunctionV0(ScSpecFunctionV0 {
        doc: c.doc(&format!("fn {}", f.name)),
        name: ScSymbol(xdr_str(&f.name, f.at, "function name")?),
        inputs: xdr_vec(inputs, f.at, "function parameters")?,
        outputs: xdr_vec(outputs, f.at, "function outputs")?,
    })
    .to_xdr(Limits::none())
    .map_err(|e| (f.at, e.to_string()))
}

pub(super) fn definitions(c: &Contract) -> Result<Vec<u8>> {
    // The contract spec describes the public ABI, not compiler temporaries.
    // Follow named types through nested containers, including event-only types.
    fn enqueue<'a>(work: &mut Vec<&'a str>, ty: &'a Type) {
        if let Type::Named(name) = ty {
            work.push(name);
        }
        for child in ty.children() {
            enqueue(work, child);
        }
    }
    let mut visible = std::collections::BTreeSet::new();
    let mut work = c
        .public_types
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>();
    for f in c.functions.iter().filter(|f| f.public) {
        enqueue(&mut work, &f.output);
        for (_, t) in &f.params {
            enqueue(&mut work, t);
        }
    }
    for event in c.events.values() {
        for (_, t) in &event.fields {
            enqueue(&mut work, t);
        }
    }
    while let Some(t) = work.pop() {
        if !visible.insert(t) {
            continue;
        }
        if let Some(fields) = c.records.get(t) {
            for (_, ty) in fields {
                enqueue(&mut work, ty);
            }
        }
        if let Some(schema) = c.schemas.get(t) {
            for ty in schema.types() {
                enqueue(&mut work, ty);
            }
        }
    }
    let mut entries = vec![];
    for (n, schema) in &c.schemas {
        if !visible.contains(n.as_str()) {
            continue;
        }
        let name = xdr_str(n, 0, "type name")?;
        entries.push(match schema {
            Schema::Tuple(types) => {
                let mut fields = vec![];
                for (i, t) in types.iter().enumerate() {
                    fields.push(ScSpecUdtStructFieldV0 {
                        doc: c.doc(&format!("type {n}.{i}")),
                        name: xdr_str(&i.to_string(), 0, "field name")?,
                        type_: ty(c, t, 0)?,
                    });
                }
                ScSpecEntry::UdtStructV0(ScSpecUdtStructV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    fields: xdr_vec(fields, 0, "struct fields")?,
                    ..Default::default()
                })
            }
            Schema::Numeric(variants) => {
                let cases = variants
                    .iter()
                    .map(|(tag, value)| {
                        Ok(ScSpecUdtEnumCaseV0 {
                            name: xdr_str(tag, 0, "variant name")?,
                            value: *value,
                            doc: c.doc(&format!("type {n}.{tag}")),
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                ScSpecEntry::UdtEnumV0(ScSpecUdtEnumV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    cases: xdr_vec(cases, 0, "enum cases")?,
                    ..Default::default()
                })
            }
            Schema::Union(variants) => {
                let mut cases = vec![];
                for (tag, fields) in variants {
                    let name = xdr_str(tag, 0, "variant name")?;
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
                            type_: xdr_vec(types, 0, "union variant fields")?,
                        })
                    });
                }
                ScSpecEntry::UdtUnionV0(ScSpecUdtUnionV0 {
                    doc: c.doc(&format!("type {n}")),
                    name,
                    cases: xdr_vec(cases, 0, "union cases")?,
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
                name: xdr_str(field, 0, "field name")?,
                type_: ty(c, t, 0)?,
            });
        }
        spec.sort_by(|a, b| a.name.cmp(&b.name));
        entries.push(ScSpecEntry::UdtStructV0(ScSpecUdtStructV0 {
            doc: c.doc(&format!("type {n}")),
            name: xdr_str(n, 0, "type name")?,
            fields: xdr_vec(spec, 0, "struct fields")?,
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
                Ok(ScSpecUdtUnionCaseV0::VoidV0(ScSpecUdtUnionCaseVoidV0 {
                    name: xdr_str(v, 0, "variant name")?,
                    doc: c.doc(&format!("type {n}.{v}")),
                }))
            })
            .collect::<Result<Vec<_>>>()?;
        entries.push(ScSpecEntry::UdtUnionV0(ScSpecUdtUnionV0 {
            doc: c.doc(&format!("type {n}")),
            name: xdr_str(n, 0, "type name")?,
            cases: xdr_vec(cases, 0, "enum cases")?,
            ..Default::default()
        }));
    }
    for (group, names) in &c.error_groups {
        let cases = names
            .iter()
            .map(|n| {
                let value = *c
                    .errors
                    .get(&format!("{group}.{n}"))
                    .ok_or_else(|| (0, format!("missing error code for {group}.{n}")))?;
                Ok(ScSpecUdtErrorEnumCaseV0 {
                    name: xdr_str(n, 0, "error name")?,
                    value,
                    doc: c.doc(&format!("error {group}.{n}")),
                })
            })
            .collect::<Result<Vec<_>>>()?;
        entries.push(ScSpecEntry::UdtErrorEnumV0(ScSpecUdtErrorEnumV0 {
            doc: c.doc(&format!("errors {group}")),
            name: xdr_str(group, 0, "error group name")?,
            cases: xdr_vec(cases, 0, "error cases")?,
            ..Default::default()
        }));
    }
    for (name, event) in &c.events {
        let mut params = vec![];
        for (i, (field, t)) in event.fields.iter().enumerate() {
            params.push(ScSpecEventParamV0 {
                doc: c.doc(&format!("event {name}.{field}")),
                name: xdr_str(field, event.at, "event parameter name")?,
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
            .map(|s| Ok(ScSymbol(xdr_str(s, event.at, "event topic")?)))
            .collect::<Result<Vec<_>>>()?;
        entries.push(ScSpecEntry::EventV0(ScSpecEventV0 {
            doc: c.doc(&format!("event {name}")),
            lib: Default::default(),
            name: xdr_str(name, event.at, "event name")?,
            prefix_topics: xdr_vec(prefix_topics, event.at, "event prefix topics")?,
            params: xdr_vec(params, event.at, "event parameters")?,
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

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_contract() -> Contract {
        let parsed = crate::syntax::parse("contract C {}", std::path::Path::new(".")).unwrap();
        crate::ir::check(parsed).unwrap().contract
    }

    #[test]
    fn xdr_encoding_limits_return_errors_without_panicking() {
        let mut c = empty_contract();
        c.error_groups.insert("Auth".into(), vec!["Denied".into()]);
        let (at, msg) = definitions(&c).unwrap_err();
        assert_eq!(at, 0);
        assert!(msg.contains("missing error code for Auth.Denied"), "{msg}");

        let long_type = "T".repeat(SC_SPEC_TYPE_NAME_LIMIT as usize + 1);
        let mut c = empty_contract();
        c.enums.insert(long_type.clone(), vec!["A".into()]);
        let (at, msg) = ty(&c, &Type::Named(long_type), 9).unwrap_err();
        assert_eq!(at, 9);
        assert!(
            msg.contains(&format!("type name exceeds {SC_SPEC_TYPE_NAME_LIMIT}-byte")),
            "{msg}"
        );

        let long_fn = Func {
            name: "f".repeat(33),
            public: true,
            view: false,
            imported: false,
            params: vec![],
            output: Type::Void,
            throws: None,
            tuple_success: false,
            body: vec![],
            at: 17,
        };
        let (at, msg) = function(&empty_contract(), &long_fn).unwrap_err();
        assert_eq!(at, 17);
        assert!(msg.contains("function name exceeds 32-byte"), "{msg}");

        let (at, msg) = xdr_vec::<u32, 2>(vec![1, 2, 3], 42, "items").unwrap_err();
        assert_eq!(at, 42);
        assert!(msg.contains("items exceeds 2-item"), "{msg}");
    }
}
