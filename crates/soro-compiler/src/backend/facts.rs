//! Reuse pure host objects and aggregate keys within one invocation.
//! Only a contiguous run of known operands can be replaced. In particular,
//! inlining can put arbitrary effects between two arguments of a key helper.
use super::*;
use optimize::Body;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Const(i64),
    Local(u32, u32),
    Host(&'static str, Vec<Rc<Term>>),
    Key(u32, Vec<Rc<Term>>),
}

type Facts = BTreeMap<Rc<Term>, usize>;

struct Scope {
    start: usize,
    before: Facts,
    first: Option<Option<Facts>>,
}

const PURE: &[&str] = &[
    "symbol_new_from_linear_memory",
    "string_new_from_linear_memory",
    "bytes_new_from_linear_memory",
    "get_ledger_timestamp",
    "get_ledger_sequence",
    "get_ledger_network_id",
    "get_current_contract_address",
    "get_max_live_until_ledger",
    "vec_len",
    "map_len",
    "bytes_len",
];

/// A repeated aggregate shape has a shared helper that only stores its
/// arguments in scratch and constructs a vector. Single uses are inlined.
fn key_helper(body: &Body) -> Option<usize> {
    let [
        args @ ..,
        Op::Host("vec_new_from_linear_memory"),
        Op::Wasm(I::End),
    ] = body.ops.as_slice()
    else {
        return None;
    };
    args.iter()
        .all(|op| {
            matches!(
                op,
                Op::Wasm(I::I32Const(_) | I::LocalGet(_) | I::I64Const(_) | I::I64Store(_))
            )
        })
        .then_some(body.arity as usize)
}

pub(super) fn reuse(bodies: &mut [Body], literals: usize) {
    let helpers: Vec<_> = bodies.iter().map(key_helper).collect();
    for body in bodies {
        rewrite(body, &helpers, literals);
    }
}

fn rewrite(body: &mut Body, helpers: &[Option<usize>], literals: usize) {
    let ops = &body.ops;
    let mut version = vec![0u32; body.slots as usize];
    let mut facts = Facts::new();
    let mut scopes: Vec<Scope> = vec![];
    let mut dead = false;
    let mut keep = BTreeMap::new();
    let mut replace = BTreeMap::new();
    // This is just the known suffix, never the whole WASM operand stack.
    let mut operands: Vec<(usize, Rc<Term>)> = vec![];
    for (i, op) in ops.iter().enumerate() {
        let arity = match op {
            Op::Host(n) if PURE.contains(n) => Some(crate::abi::import(n).2),
            Op::LocalCall(t) => helpers[*t as usize],
            _ => None,
        };
        if let Some(arity) = arity.filter(|&n| !dead && operands.len() >= n) {
            let at = operands.len() - arity;
            let start = operands.get(at).map_or(i, |o| o.0);
            let args: Vec<_> = operands.drain(at..).map(|(_, t)| t).collect();
            let term = match op {
                Op::Host(n) => {
                    // Memory below the literal pool is mutable scratch.
                    if n.ends_with("linear_memory")
                        && !matches!(args.as_slice(), [p, _] if matches!(**p, Term::Const(p) if p >> 32 >= literals as i64))
                    {
                        operands.clear();
                        continue;
                    }
                    Term::Host(n, args)
                }
                Op::LocalCall(t) => Term::Key(*t, args),
                _ => unreachable!(),
            };
            let term = Rc::new(term);
            if let Some(&first) = facts.get(&term) {
                let slot = *keep.entry(first).or_insert_with(|| {
                    let slot = body.slots;
                    body.slots += 1;
                    slot
                });
                replace.insert(start, (i, slot));
            } else {
                facts.insert(term.clone(), i);
            }
            operands.push((start, term));
            continue;
        }
        match op {
            Op::Wasm(I::I64Const(n)) if !dead => {
                operands.push((i, Rc::new(Term::Const(*n))));
                continue;
            }
            Op::Wasm(I::LocalGet(l)) if !dead => {
                operands.push((i, Rc::new(Term::Local(*l, version[*l as usize]))));
                continue;
            }
            Op::Wasm(I::LocalSet(l) | I::LocalTee(l)) => version[*l as usize] += 1,
            Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => {
                if matches!(op, Op::Wasm(I::Loop(_))) {
                    // A later iteration can start with any local the loop sets.
                    let mut depth = 1;
                    for inner in &ops[i + 1..] {
                        match inner {
                            Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => depth += 1,
                            Op::Wasm(I::End) => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            Op::Wasm(I::LocalSet(l) | I::LocalTee(l)) => version[*l as usize] += 1,
                            _ => {}
                        }
                    }
                }
                scopes.push(Scope {
                    start: i,
                    before: facts.clone(),
                    first: None,
                });
            }
            Op::Wasm(I::Else) => {
                let scope = scopes.last_mut().unwrap();
                let first = std::mem::replace(&mut facts, scope.before.clone());
                scope.first = Some((!dead).then_some(first));
                dead = false;
            }
            Op::Wasm(I::End) => {
                let Some(scope) = scopes.pop() else { break };
                let conditional = matches!(ops[scope.start], Op::Wasm(I::If(_)));
                let branches = ops[scope.start..i]
                    .iter()
                    .any(|op| matches!(op, Op::Wasm(I::Br(_) | I::BrIf(_))));
                // Facts from one arm survive only if the other cannot reach us.
                facts = match (conditional, scope.first, dead) {
                    _ if branches => scope.before,
                    (true, Some(Some(first)), true) => first,
                    (true, Some(None), false) | (false, _, false) => facts,
                    _ => scope.before,
                };
                dead = false;
            }
            Op::Wasm(I::Return | I::Unreachable | I::Br(_)) => dead = true,
            _ => {}
        }
        operands.clear();
    }
    if replace.is_empty() {
        return;
    }
    let mut out = Vec::with_capacity(ops.len());
    let mut skip = 0;
    for (i, op) in ops.iter().enumerate() {
        if i < skip {
            continue;
        }
        if let Some(&(last, slot)) = replace.get(&i)
            && keep.range(i..=last).next().is_none()
        {
            out.push(Op::Wasm(I::LocalGet(slot)));
            skip = last + 1;
        } else {
            out.push(op.clone());
            if let Some(&slot) = keep.get(&i) {
                out.push(Op::Wasm(I::LocalTee(slot)));
            }
        }
    }
    body.ops = out;
}
