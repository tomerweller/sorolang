use super::{builtins::val, *};

impl Lower<'_> {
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
        } else if self.contract.records.contains_key(ty)
            || self.contract.enums.contains_key(ty)
            || matches!(
                self.contract.schemas.get(ty),
                Some(Schema::Tuple(_) | Schema::Union(_))
            )
            || crate::ir::tuple_fields(ty).is_some()
        {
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
            self.unpack(fields, data::Unpack::Validator);
            self.push(I::Drop);
        } else if let Some(Schema::Tuple(fields)) = self.contract.schemas.get(ty) {
            self.check_fields(0, fields);
        } else if let Some(fields) = crate::ir::tuple_fields(ty) {
            self.check_fields(0, &fields.map(String::from).collect::<Vec<_>>());
        } else {
            let tag = self.slot();
            self.seq([I::LocalGet(0), val(0)]);
            self.host("vec_get");
            self.push(I::LocalSet(tag));
            let variants = self.contract.variants(ty).unwrap();
            for (i, name) in variants.iter().enumerate() {
                self.push(I::LocalGet(tag));
                self.symbol(name);
                self.compare("Symbol", "==");
                self.push(I::If(BlockType::Empty));
                let fields = match self.contract.schemas.get(ty) {
                    Some(Schema::Union(cases)) => cases[i].1.as_slice(),
                    _ => &[],
                };
                self.check_fields(1, fields);
                self.seq([I::LocalGet(0), I::Return, I::End]);
            }
            self.seq([I::Unreachable, I::End]);
            return;
        }
        self.seq([I::LocalGet(0), I::End]);
    }
}
