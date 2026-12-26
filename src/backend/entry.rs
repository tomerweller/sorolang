use super::{builtins::val, *};

impl Lower<'_> {
    pub(super) fn needs_validator(&self, ty: &Type) -> bool {
        match ty {
            Type::Tuple(_) => true,
            Type::Named(name) => {
                self.contract.records.contains_key(name)
                    || self.contract.enums.contains_key(name)
                    || matches!(
                        self.contract.schemas.get(name),
                        Some(Schema::Tuple(_) | Schema::Union(_))
                    )
            }
            _ => false,
        }
    }

    // Consume a host value. Only fixed-shape aggregates need a traversal;
    // Vec and Map keep the usual lazy element checks.
    pub(super) fn validate_argument(&mut self, ty: &Type) {
        if self.needs_validator(ty) {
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

    fn check_fields(&mut self, offset: usize, fields: &[Type]) {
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
    pub(super) fn argument_body(&mut self, ty: &Type) {
        self.push(I::LocalGet(0));
        self.validate(ty);
        if self.contract.record(ty).is_some() {
            self.unpack(ty, data::Unpack::Validator);
            self.push(I::End);
            return;
        } else if let Some(fields) = ty.tuple_fields(self.contract) {
            self.check_fields(0, fields);
        } else {
            let variants = self.contract.variants(ty).unwrap();
            let len = self.slot();
            self.push(I::LocalGet(0));
            self.host("vec_len");
            self.push(I::LocalSet(len));
            let tag = self.slot();
            self.seq([I::LocalGet(0), val(0)]);
            self.host("vec_get");
            self.push(I::LocalSet(tag));
            for label in &variants {
                self.push(I::LocalGet(tag));
                self.symbol(label.name());
                self.compare(&Type::Symbol, Comparison::Eq);
                self.push(I::If(BlockType::Empty));
                let fields: &[Type] = match label {
                    Label::Union(_, fields) => fields,
                    _ => &[],
                };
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
