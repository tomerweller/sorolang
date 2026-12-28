//! Executable bodies. Only the checker constructs these from source expressions.
use super::{Arc, Map, Op, Storage, Type};
use soroban_env_common::{I256, U256};
use std::fmt;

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

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Literal {
    Bool(bool),
    Symbol(String),
    Text(String),
    U32(u32),
    I32(i32),
    U64(u64),
    I64(i64),
    U128(u128),
    I128(i128),
    U256(U256),
    I256(I256),
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(v) => write!(f, "{v}"),
            Self::Symbol(v) => write!(f, "'{v}'"),
            Self::Text(v) => write!(f, "\"{v}\""),
            Self::U32(v) => write!(f, "{v}"),
            Self::I32(v) => write!(f, "{v}"),
            Self::U64(v) => write!(f, "{v}"),
            Self::I64(v) => write!(f, "{v}"),
            Self::U128(v) => write!(f, "{v}"),
            Self::I128(v) => write!(f, "{v}"),
            Self::U256(v) => write!(f, "{v}"),
            Self::I256(v) => write!(f, "{v}"),
        }
    }
}

// The enclosing expression carries the exact type, including integer width.
impl serde::Serialize for Literal {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

impl Literal {
    /// Evaluate lossless integer casts before they introduce helper calls.
    pub(super) fn widen(&self, to: &Type) -> Option<Self> {
        use Literal::*;
        Some(match (self, to) {
            (U32(n), Type::I128) => I128((*n).into()),
            (I32(n), Type::I128) => I128((*n).into()),
            (U64(n), Type::I128) => I128((*n).into()),
            (I64(n), Type::I128) => I128((*n).into()),
            (U32(n), Type::U256) => U256((*n).into()),
            (U32(n), Type::I256) => I256((*n).into()),
            (I32(n), Type::I256) => I256((*n).into()),
            (U128(n), Type::U256) => U256((*n).into()),
            (I128(n), Type::I256) => I256((*n).into()),
            _ => return None,
        })
    }

    pub fn sign(&self) -> Option<std::cmp::Ordering> {
        Some(match self {
            Self::U32(v) => v.cmp(&0),
            Self::I32(v) => v.cmp(&0),
            Self::U64(v) => v.cmp(&0),
            Self::I64(v) => v.cmp(&0),
            Self::U128(v) => v.cmp(&0),
            Self::I128(v) => v.cmp(&0),
            Self::U256(v) => v.cmp(&U256::ZERO),
            Self::I256(v) => v.cmp(&I256::ZERO),
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub enum Failure {
    Contract { name: String, code: u32 },
    Trap,
    Message(String),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Contract { name, .. } => f.write_str(name),
            Self::Trap => f.write_str("trap"),
            Self::Message(text) => write!(f, "\"{text}\""),
        }
    }
}

/// Payload types are needed even for a union arm that discards its fields.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub enum Label {
    // Ordinary enums encode the symbol. Only the fixed Outcome fast path
    // uses the declaration index to lower a direct match.
    Enum(String, #[serde(skip)] usize),
    Union(String, Vec<Type>),
    Numeric(String, u32),
    Some,
    None,
}

impl Label {
    pub fn name(&self) -> &str {
        match self {
            Self::Enum(n, _) | Self::Union(n, _) | Self::Numeric(n, _) => n,
            Self::Some => "Some",
            Self::None => "None",
        }
    }
}

#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub struct Method {
    pub qualified: String,
    pub wire: String,
}

// Locks bind storage and call targets by name in the dependency table.
// Function indices depend on declaration order; lexical slots do not.
#[derive(Debug, Clone, PartialEq, serde::Serialize)]
pub enum Kind {
    Builtin(Op),
    Call(Method),
    TryCall(Method),
    Literal(Literal),
    Local(LocalId),
    Read {
        name: String,
        #[serde(skip)]
        slot: Arc<Storage>,
    },
    Default,
    Require(Failure),
    Fail(Failure),
    Checked(Arithmetic),
    LocalCall(#[serde(skip)] FuncId),
    Construct,
    Field(usize),
    Project(usize),
    Variant(Label),
    Match,
    Branch,
    Compare(Comparison),
    Logic(Logic),
    // Non-value operands never execute as standalone expressions.
    Callback(#[serde(skip)] FuncId),
    Arm {
        label: Label,
        bindings: Vec<LocalId>,
    },
    Bytes(Vec<u8>),
}

#[derive(Debug, Clone, serde::Serialize)]
pub struct Expr {
    #[serde(skip)]
    pub at: usize,
    pub kind: Kind,
    pub ty: Type,
    pub args: Vec<Expr>,
}

impl Expr {
    pub(super) fn new(at: usize, kind: Kind, ty: Type, args: Vec<Expr>) -> Self {
        Self { at, kind, ty, args }
    }

    pub fn is_atom(&self) -> bool {
        matches!(self.kind, Kind::Local(_) | Kind::Literal(_))
    }

    pub fn u32_literal(&self) -> Option<u32> {
        match self.kind {
            Kind::Literal(Literal::U32(n)) => Some(n),
            _ => None,
        }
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
pub type Stmt = crate::syntax::Stmt<Expr, StorageRef, Option<StorageRef>, Failure>;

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
        let ir = checked(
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
        let functions = &ir.contract.functions;
        assert_eq!(functions.len(), 4);
        let If {
            then_body,
            else_body: Some(other),
            ..
        } = &functions[0].body[0].kind
        else {
            panic!()
        };
        assert_eq!(
            syntax::single_return(then_body).unwrap().kind,
            Kind::LocalCall(FuncId(3))
        );
        let Return(run) = &other[0].kind else {
            panic!()
        };
        assert_eq!(run.args[2].kind, Kind::Callback(FuncId(1)));
        assert_eq!(run.args[3].kind, Kind::Callback(FuncId(2)));
        let step = &functions[2].body;
        let Return(call) = &step[1].kind else {
            panic!()
        };
        assert_eq!(call.kind, Kind::LocalCall(FuncId(3)));
        let slot = &ir.contract.storage["counts"];
        let Write { target, .. } = &step[0].kind else {
            panic!()
        };
        assert!(Arc::ptr_eq(&target.slot, slot));
        let Return(read) = &functions[3].body[0].kind else {
            panic!()
        };
        let key = &read.args[0];
        assert!(matches!(&key.kind, Kind::Read {slot: target, ..} if Arc::ptr_eq(target, slot)));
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
        let ir = checked(
            r#"contract Operators {
                pub fn test(x:u32, y:u32) -> bool {
                    return !(x + 1 >= y) || (x != 0 && y / x < 3)
                }
            }"#,
        );
        let Return(result) = &ir.contract.functions[0].body[0].kind else {
            panic!()
        };
        assert_eq!(result.kind, Kind::Logic(Logic::Or));
        let add = &result.args[0].args[0].args[0];
        assert_eq!(add.kind, Kind::Checked(Arithmetic::Add));
        assert_eq!(add.args[1].kind, Kind::Literal(Literal::U32(1)));
        assert_eq!(result.args[1].args[1].kind, Kind::Compare(Comparison::Lt));
    }

    #[test]
    fn lowering_resolves_field_and_local_slots_in_each_branch() {
        let ir = checked(
            r#"contract Slots {
                record Pair { left: u32, right: u32 }
                pub fn pick(p: Pair, first: bool) -> u32 {
                    if first { let x = p.left; return x }
                    else { let x = p.right; return x }
                }
            }"#,
        );
        let If {
            then_body,
            else_body: Some(other),
            ..
        } = &ir.contract.functions[0].body[0].kind
        else {
            panic!()
        };
        for (index, body) in [then_body, other].into_iter().enumerate() {
            let [bind, ret] = body.as_slice() else {
                panic!()
            };
            let Let { value, .. } = &bind.kind else {
                panic!()
            };
            assert_eq!(value.kind, Kind::Field(index));
            assert_eq!(value.args[0].kind, Kind::Local(LocalId(0)));
            let Return(result) = &ret.kind else { panic!() };
            assert_eq!(result.kind, Kind::Local(LocalId(2)));
        }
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
        let label = Label::Union("Value".into(), vec![Type::U32]);
        assert_eq!(m.args[0].kind, Kind::Variant(label.clone()));
        assert_eq!(m.args[0].ty, Type::Named("U".into()));
        assert_eq!(m.args[0].args.len(), 1);
        assert_eq!(
            m.args[1].args[0].kind,
            Kind::Fail(Failure::Contract {
                name: "Missing".into(),
                code: 1
            })
        );
        assert_eq!(m.args[1].args[0].ty, Type::U32);
        let arm = &m.args[2];
        assert_eq!(
            arm.kind,
            Kind::Arm {
                label,
                bindings: vec![LocalId(1)]
            }
        );
        assert_eq!(arm.ty, Type::U32);
        assert_eq!(arm.args[0].kind, Kind::Local(LocalId(1)));
    }

    #[test]
    fn labels_keep_declaration_order_codes_and_discarded_payload_types() {
        let ir = checked(
            r#"contract Cases {
            enum Color { Red, Blue }
            enum Rate: u32 { Low = 1, High = 42 }
            union Data { Empty, Full(bool, u64) }
            pub fn color(c: Color) -> bool { return match c { Blue => true, Red => false } }
            pub fn rate(r: Rate) -> bool { return match r { High => true, Low => false } }
            pub fn data(d: Data) -> bool { return match d { Full(..) => true, Empty => false } }
            pub fn option(x: u32?) -> u32 { return match x { None => 0, Some(y) => y } }
        }"#,
        );
        let label = |i: usize| {
            let result = syntax::single_return(&ir.contract.functions[i].body).unwrap();
            let Kind::Arm { label, bindings } = &result.args[1].kind else {
                panic!()
            };
            assert!(bindings.is_empty());
            label.clone()
        };
        assert_eq!(label(0), Label::Enum("Blue".into(), 1));
        assert_eq!(label(1), Label::Numeric("High".into(), 42));
        assert_eq!(
            label(2),
            Label::Union("Full".into(), vec![Type::Bool, Type::U64])
        );
        assert_eq!(label(3), Label::None);
        crate::backend::emit(&ir).unwrap();
    }

    #[test]
    fn projections_and_failures_carry_checked_operands() {
        let ir = checked(
            r#"contract Values {
            errors { Missing = 7 }
            instance item: u32
            pub fn run() -> u32 {
                check true else "invalid"
                let pair = (1, 2)
                check pair[1u32] == 2 else trap
                return read item else Missing
            }
        }"#,
        );
        let body = &ir.contract.functions[0].body;
        assert!(
            matches!(&body[0].kind, Check { error: Failure::Message(s), .. } if s == "invalid")
        );
        let Check {
            condition,
            error: Failure::Trap,
        } = &body[2].kind
        else {
            panic!()
        };
        let projection = &condition.args[0];
        assert_eq!(projection.kind, Kind::Project(1));
        assert_eq!(projection.args.len(), 1);
        let Return(read) = &body[3].kind else {
            panic!()
        };
        assert!(matches!(
            read.kind,
            Kind::Require(Failure::Contract { code: 7, .. })
        ));
        crate::backend::emit(&ir).unwrap();
    }

    #[test]
    fn literals_are_decoded_during_checking() {
        let ir = checked(
            r#"contract Constants {
            pub fn values() -> (i64, u128, Bytes2, Symbol, String) {
                return (-9223372036854775808i64, 18446744073709551616u128, hex("aB00"), 'ready', "a\nb")
            }
        }"#,
        );
        let tuple = syntax::single_return(&ir.contract.functions[0].body).unwrap();
        let a = &tuple.args;
        assert_eq!(a[0].kind, Kind::Literal(Literal::I64(i64::MIN)));
        assert_eq!(a[1].kind, Kind::Literal(Literal::U128(1 << 64)));
        assert_eq!(a[2].args[0].kind, Kind::Bytes(vec![0xab, 0]));
        assert_eq!(a[3].kind, Kind::Literal(Literal::Symbol("ready".into())));
        assert_eq!(a[4].kind, Kind::Literal(Literal::Text("a\nb".into())));
        crate::backend::emit(&ir).unwrap();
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
