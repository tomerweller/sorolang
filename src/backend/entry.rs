use super::{builtins::val, *};

impl Lower<'_> {
    pub(super) fn needs_validator(&self, ty: &str) -> bool {
        if let Some(inner) = crate::ir::option_inner(ty) {
            return self.needs_validator(inner);
        }
        self.contract.records.contains_key(ty)
            || self.contract.enums.contains_key(ty)
            || matches!(
                self.contract.schemas.get(ty),
                Some(Schema::Tuple(_) | Schema::Union(_))
            )
            || crate::ir::tuple_fields(ty).is_some()
    }

    // Records with required non-aggregate fields are cheaper to validate with
    // map_get than by preparing a sparse unpack into scratch memory. A missing
    // key returns an Error value, which every included field type rejects.
    pub(super) fn simple_record(&self, ty: &str) -> bool {
        self.protocol >= 28
            && self.contract.records.get(ty).is_some_and(|fields| {
                !fields.is_empty()
                    && fields.iter().all(|(_, field)| {
                        !self.needs_validator(field)
                            && crate::ir::option_inner(field).is_none()
                            && !matches!(field.as_str(), "Val" | "Any" | "Unit" | "void")
                    })
            })
    }

    // Consume a host value. Only fixed-shape aggregates need a traversal;
    // Vec and Map keep the usual lazy element checks.
    pub(super) fn validate_argument(&mut self, ty: &str) {
        if let Some(inner) = crate::ir::option_inner(ty) {
            let slot = self.slot();
            self.seq([
                I::LocalTee(slot),
                I::I64Const(2),
                I::I64Ne,
                I::If(BlockType::Empty),
                I::LocalGet(slot),
            ]);
            self.validate_argument(inner);
            self.push(I::End);
        } else if self.needs_validator(ty) {
            let index = self
                .validators
                .iter()
                .position(|name| name == ty)
                .unwrap_or_else(|| {
                    self.validators.push(ty.to_owned());
                    self.validators.len() - 1
                });
            self.ops.push(Op::LocalCall(
                (self.contract.functions.len() + index) as u32,
            ));
            self.push(I::Drop);
        } else {
            self.validate(ty);
        }
    }

    fn check_fields(&mut self, offset: usize, fields: &[String]) {
        self.push(I::LocalGet(0));
        self.host("vec_len");
        self.seq([val(offset + fields.len()), I::I64Ne]);
        self.trap_if();
        for (i, field) in fields.iter().enumerate() {
            self.seq([I::LocalGet(0), val(offset + i)]);
            self.host("vec_get");
            self.validate_argument(field);
        }
    }

    // The host accessors enforce the outer object type. Keep the original
    // value intact; the common WASM helper signature has one i64 result.
    pub(super) fn argument_body(&mut self, ty: &str) {
        self.push(I::LocalGet(0));
        self.validate(ty);
        if let Some(fields) = self.contract.records.get(ty) {
            if self.simple_record(ty) {
                let mut sorted = fields.iter().collect::<Vec<_>>();
                sorted.sort();
                if sorted.len() > 2 {
                    // Certora models map_get but not linear-memory writes.
                    // Use sparse unpack only to preserve a missing field's
                    // trap, then validate each retrieved value with map_get.
                    self.unpack(fields, data::Unpack::Raw);
                    self.push(I::Drop);
                    for i in 0..sorted.len() {
                        self.scratch_field(i);
                        self.seq([I::I64Const(2), I::I64Eq]);
                        self.trap_if();
                    }
                }
                for (field, ty) in sorted {
                    self.push(I::LocalGet(0));
                    self.symbol(field);
                    self.host("map_get");
                    self.validate(ty);
                }
                self.push(I::I64Const(2));
                self.push(I::End);
                return;
            }
            self.unpack(fields, data::Unpack::Validator);
            self.push(I::End);
            return;
        } else if let Some(Schema::Tuple(fields)) = self.contract.schemas.get(ty) {
            self.check_fields(0, fields);
        } else if let Some(fields) = crate::ir::tuple_fields(ty) {
            self.check_fields(0, &fields.map(String::from).collect::<Vec<_>>());
        } else {
            let variants = self.contract.variants(ty).unwrap();
            let cases = match self.contract.schemas.get(ty) {
                Some(Schema::Union(cases)) => cases.as_slice(),
                _ => &[],
            };
            let len = self.slot();
            self.push(I::LocalGet(0));
            self.host("vec_len");
            self.push(I::LocalSet(len));
            let tag = self.slot();
            self.seq([I::LocalGet(0), val(0)]);
            self.host("vec_get");
            self.push(I::LocalSet(tag));
            for (i, name) in variants.iter().enumerate() {
                self.push(I::LocalGet(tag));
                self.symbol(name);
                self.compare("Symbol", "==");
                self.push(I::If(BlockType::Empty));
                let fields = cases
                    .get(i)
                    .map_or(&[][..], |(_, fields)| fields.as_slice());
                self.seq([I::LocalGet(len), val(1 + fields.len()), I::I64Ne]);
                self.trap_if();
                for (i, field) in fields.iter().enumerate() {
                    self.seq([I::LocalGet(0), val(1 + i)]);
                    self.host("vec_get");
                    self.validate_argument(field);
                }
                self.seq([I::LocalGet(0), I::Return, I::End]);
            }
            self.seq([I::Unreachable, I::End]);
            return;
        }
        self.seq([I::LocalGet(0), I::End]);
    }
}
