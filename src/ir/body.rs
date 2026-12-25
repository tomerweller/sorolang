//! Executable bodies. Only the checker constructs these from source expressions.
use super::{Arc, Map, Op, Storage, Type};

/// Index in the enclosing contract's function table.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct FuncId(pub usize);

/// Lexical slot within one function. Parameters occupy the first slots;
/// each binding takes the next slot until its enclosing scope ends.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
pub struct LocalId(pub usize);

// The shared 128-bit WASM helper takes the ASCII opcode as its selector.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, serde::Serialize)]
#[repr(u8)]
pub enum Arithmetic {
    Add = b'+',
    Sub = b'-',
    Mul = b'*',
    Div = b'/',
    Rem = b'%',
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum Logic {
    Not,
    And,
    Or,
}

// Locks record storage declarations once by name, and the resolved target
// names of calls and callbacks in expression order. Only lexical slots are
// stable within a body; function table indices depend on unrelated code.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub enum Kind {
    Builtin(Op),
    // The wire method may differ from the qualified interface name in `op`.
    Call(String),
    TryCall(String),
    Literal,
    Local(LocalId),
    Read {
        name: String,
        #[serde(skip)]
        slot: Arc<Storage>,
    },
    Default,
    Require,
    Fail,
    Checked(Arithmetic),
    LocalCall(#[serde(skip)] FuncId),
    Construct,
    Field(usize),
    Variant,
    NumericVariant(u32),
    Match,
    Branch,
    Compare(Comparison),
    Logic(Logic),
    // Non-value operands carry the type of the referenced result, payload
    // field, or variant type. They never execute as standalone expressions.
    Callback(#[serde(skip)] FuncId),
    Arm {
        discriminant: Option<u32>,
    },
    Binding(LocalId),
    TypeName,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub at: usize,
    pub kind: Kind,
    pub ty: Type,
    /// Canonical spelling for literals, operators and names.
    pub op: String,
    pub args: Vec<Expr>,
}

impl Expr {
    pub(super) fn new(
        at: usize,
        op: impl Into<String>,
        kind: Kind,
        ty: Type,
        args: Vec<Expr>,
    ) -> Self {
        Self {
            at,
            op: op.into(),
            kind,
            ty,
            args,
        }
    }

    pub fn is_atom(&self) -> bool {
        matches!(self.kind, Kind::Local(_) | Kind::Literal)
    }

    pub fn callback(&self) -> FuncId {
        let Kind::Callback(id) = self.kind else {
            unreachable!("expected loop callback")
        };
        id
    }

    pub fn storage(&self) -> (&str, &Storage) {
        let Kind::Read { name, slot } = &self.kind else {
            unreachable!("expected storage operand")
        };
        (name, slot)
    }

    fn remap(&mut self, ids: &Map<FuncId, FuncId>) {
        if let Kind::LocalCall(id) | Kind::Callback(id) = &mut self.kind {
            *id = ids[id];
        }
        for arg in &mut self.args {
            arg.remap(ids);
        }
    }
}

#[derive(Clone, Debug, PartialEq, serde::Serialize)]
pub struct StorageRef {
    pub name: String,
    #[serde(skip)]
    pub slot: Arc<Storage>,
}

/// `extend instance` has no storage key; all other storage targets are resolved.
pub type Stmt = crate::syntax::Stmt<Expr, StorageRef, Option<StorageRef>>;

fn remap_block(body: &mut [Stmt], ids: &Map<FuncId, FuncId>) {
    for stmt in body {
        for expr in stmt.expressions_mut() {
            expr.remap(ids);
        }
        if let crate::syntax::StmtKind::If {
            then_body,
            else_body,
            ..
        } = &mut stmt.kind
        {
            remap_block(then_body, ids);
            if let Some(otherwise) = else_body {
                remap_block(otherwise, ids);
            }
        }
    }
}

impl super::Contract {
    pub(super) fn retain_reachable(&mut self, reachable: &super::Set<String>) {
        if reachable.len() == self.functions.len() {
            return;
        }
        let mut ids = Map::new();
        let mut original = 0;
        self.functions.retain(|f| {
            let id = FuncId(original);
            original += 1;
            if !reachable.contains(&f.name) {
                return false;
            }
            ids.insert(id, FuncId(ids.len()));
            true
        });
        for f in &mut self.functions {
            remap_block(&mut f.body, &ids);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ir, modules,
        syntax::{self, StmtKind::*},
    };

    fn checked(src: &str) -> ir::Typed {
        syntax::parse(src, std::path::Path::new("."))
            .and_then(modules::expand)
            .and_then(ir::check)
            .unwrap()
    }

    #[test]
    fn pruning_preserves_direct_calls_callbacks_and_storage_targets() {
        let mut ir = checked(
            r#"contract Steps {
            persistent counts[i:u32]: u32 key ['Count', i]
            fn unused() -> u32 { return 0 }
            pub fn run(limit:u32) -> u32 {
                if limit == 0 { return count(limit) }
                else { return repeat_while(limit,0,keep,step) }
            }
            fn keep(n:u32,i:u32) -> bool { return n < 3 }
            fn dead() -> bool { return false }
            fn step(n:u32,i:u32) -> u32 {
                write counts[i] = n
                return count(i)
            }
            fn count(i:u32) -> u32 { return read counts[i] ?? 0 }
        }"#,
        );
        let bytes = crate::backend::emit(&ir, 30).unwrap();
        let functions = &mut ir.contract.functions;
        assert_eq!(functions.len(), 4);
        let If {
            then_body,
            else_body: Some(other),
            ..
        } = &mut functions[0].body[0].kind
        else {
            panic!()
        };
        assert_eq!(
            syntax::single_return(then_body).unwrap().kind,
            Kind::LocalCall(FuncId(3))
        );
        let Return(run) = &mut other[0].kind else {
            panic!()
        };
        assert_eq!(run.args[2].kind, Kind::Callback(FuncId(1)));
        assert_eq!(run.args[3].kind, Kind::Callback(FuncId(2)));
        run.args[2].op.clear();
        run.args[3].op.clear();
        let step = &mut functions[2].body;
        let Return(call) = &mut step[1].kind else {
            panic!()
        };
        assert_eq!(call.kind, Kind::LocalCall(FuncId(3)));
        call.op.clear();
        let slot = &ir.contract.storage["counts"];
        let Write { target, .. } = &step[0].kind else {
            panic!()
        };
        assert!(Arc::ptr_eq(&target.slot, slot));
        let Return(read) = &mut functions[3].body[0].kind else {
            panic!()
        };
        let key = &mut read.args[0];
        assert!(matches!(&key.kind, Kind::Read {slot: target, ..} if Arc::ptr_eq(target, slot)));
        key.op.clear();
        assert_eq!(bytes, crate::backend::emit(&ir, 30).unwrap());
    }

    #[test]
    fn storage_and_contextual_fallback_keep_the_declared_vector_type() {
        let ir = checked(
            r#"contract Batches {
                persistent batches[id:u32]: [u64] key ['Batch', id]
                pub fn save(id:u32, values:[u64]) -> [u64] {
                    write batches[id] = values
                    return read batches[id] ?? []
                }
            }"#,
        );
        let f = &ir.contract.functions[0];
        let slot = &ir.contract.storage["batches"];
        assert_eq!(slot.class, syntax::StorageClass::Persistent);
        assert!(matches!(&slot.key, syntax::StorageKey::Tagged(tag) if tag == "Batch"));
        assert_eq!(slot.ty, Type::U64.vector());
        assert_eq!(f.params[1].1, slot.ty);
        assert_eq!(f.output, slot.ty);
        let Write { target, value, .. } = &f.body[0].kind else {
            panic!()
        };
        assert!(Arc::ptr_eq(&target.slot, slot));
        assert_eq!(value.kind, Kind::Local(LocalId(1)));
        let Return(result) = &f.body[1].kind else {
            panic!()
        };
        assert_eq!(result.kind, Kind::Default);
        assert!(
            matches!(&result.args[0].kind, Kind::Read { slot: read, .. } if Arc::ptr_eq(read, slot))
        );
        assert_eq!(result.args[0].ty, slot.ty.clone().optional());
        assert_eq!(result.args[1].kind, Kind::Builtin(Op::EmptyVec));
        assert_eq!(result.args[1].ty, slot.ty);
    }

    #[test]
    fn lowering_uses_checked_operators() {
        let mut ir = checked(
            r#"contract Operators {
                pub fn test(x:u32, y:u32) -> bool {
                    return !(x + 1 >= y) || (x != 0 && y / x < 3)
                }
            }"#,
        );
        let bytes = crate::backend::emit(&ir, 30).unwrap();
        fn erase(e: &mut Expr) {
            if matches!(e.kind, Kind::Checked(_) | Kind::Compare(_) | Kind::Logic(_)) {
                e.op.clear();
            }
            e.args.iter_mut().for_each(erase);
        }
        let Return(result) = &mut ir.contract.functions[0].body[0].kind else {
            panic!()
        };
        assert_eq!(result.kind, Kind::Logic(Logic::Or));
        erase(result);
        assert_eq!(bytes, crate::backend::emit(&ir, 30).unwrap());
    }

    #[test]
    fn lowering_resolves_field_and_local_slots_in_each_branch() {
        let mut ir = checked(
            r#"contract Slots {
                record Pair { left: u32, right: u32 }
                pub fn pick(p: Pair, first: bool) -> u32 {
                    if first { let x = p.left; return x }
                    else { let x = p.right; return x }
                }
            }"#,
        );
        let bytes = crate::backend::emit(&ir, 30).unwrap();
        let If {
            then_body,
            else_body: Some(other),
            ..
        } = &mut ir.contract.functions[0].body[0].kind
        else {
            panic!()
        };
        for (index, body) in [then_body, other].into_iter().enumerate() {
            let [bind, ret] = body.as_mut_slice() else {
                panic!()
            };
            let Let { value, .. } = &mut bind.kind else {
                panic!()
            };
            assert_eq!(value.kind, Kind::Field(index));
            assert_eq!(value.args[0].kind, Kind::Local(LocalId(0)));
            value.op.clear();
            value.args[0].op.clear();
            let Return(result) = &mut ret.kind else {
                panic!()
            };
            assert_eq!(result.kind, Kind::Local(LocalId(2)));
            result.op.clear();
        }
        assert_eq!(bytes, crate::backend::emit(&ir, 30).unwrap());
    }

    #[test]
    fn match_arms_bindings_and_variant_types_are_explicit() {
        let ir = checked(
            r#"contract Cases {
            errors { Missing = 1 }
            union U { Empty, Value(u32) }
            pub fn classify(n:u32) -> u32 {
                return match U.Value(n) { Empty => fail Missing, Value(x) => x }
            }
        }"#,
        );
        let m = syntax::single_return(&ir.contract.functions[0].body).unwrap();
        assert_eq!(m.kind, Kind::Match);
        let base = &m.args[0].args[0];
        assert_eq!(base.kind, Kind::TypeName);
        assert_eq!(base.ty, Type::Named("U".into()));
        assert_eq!(m.args[1].args[0].kind, Kind::Fail);
        assert_eq!(m.args[1].args[0].ty, Type::U32);
        let arm = &m.args[2];
        assert_eq!(arm.kind, Kind::Arm { discriminant: None });
        assert_eq!(arm.ty, Type::U32);
        assert_eq!(arm.args[0].kind, Kind::Local(LocalId(1)));
        assert_eq!(arm.args[1].kind, Kind::Binding(LocalId(1)));
        assert_eq!(arm.args[1].ty, Type::U32);
    }

    #[test]
    fn checked_bodies_support_full_expression_depth() {
        let ir = checked(&format!(
            "contract C {{ pub fn f() -> u32 {{ return 1{} }} }}",
            " + 1".repeat(64)
        ));
        assert_eq!(
            syntax::single_return(&ir.contract.functions[0].body)
                .unwrap()
                .ty,
            Type::U32
        );
    }
}
