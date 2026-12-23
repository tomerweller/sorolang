//! Reuse what an invocation already knows: host objects built from the same
//! inputs, storage keys, entries known to exist and values already read.
//!
//! This interprets a body's operand stack symbolically. Structured control
//! flow gives dominance for free: a fact learned inside an arm or a loop is
//! forgotten when it ends, and one learned before it holds within.
use super::*;
use optimize::Body;
use std::collections::BTreeSet;
use std::rc::Rc;

/// A value determined by its inputs. Locals carry the number of times they
/// have been assigned, so two equal expressions denote equal values.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Term {
    Const(i64),
    Address(i32),
    Local(u32, u32),
    Host(&'static str, Vec<Rc<Term>>),
    Call(u32, Vec<Rc<Term>>),
    Vector(Vec<Rc<Term>>),
}

/// An operand and the instructions that compute it, first to last. The last
/// one leaves it on the stack.
#[derive(Clone)]
struct Operand {
    start: usize,
    end: usize,
    term: Option<Rc<Term>>,
    /// Those instructions do more than compute it: they bind a local, or an
    /// inlined function did something else in between. They must stay.
    fixed: bool,
}

/// Whether anything happens between or after operands that instruction `i`
/// takes, or while computing them.
fn fixed(taken: &[Operand], i: usize) -> bool {
    let next = taken.iter().skip(1).map(|o| o.start);
    taken.iter().any(|o| o.fixed)
        || taken
            .iter()
            .zip(next.chain([i]))
            .any(|(o, next)| o.end + 1 != next)
}

/// What a call may do to storage, transitively.
#[derive(Clone, Copy, Default, PartialEq)]
pub(super) struct Effects {
    pub writes: bool,
    pub deletes: bool,
    /// Only builds a host object from its arguments.
    pub pure: bool,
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
/// Terms worth keeping: a dispatch at least, against two local accesses.
fn worthwhile(t: &Term) -> bool {
    matches!(t, Term::Host(..) | Term::Call(..) | Term::Vector(_))
}

enum Edit {
    Replace(usize, Vec<Op>),
    Keep(u32),
}

fn effects(bodies: &[Body], reentrant: bool) -> Vec<Effects> {
    let direct = |b: &Body| {
        let mut e = Effects::default();
        for op in &b.ops {
            match op {
                Op::Host("put_contract_data") => e.writes = true,
                Op::Host("del_contract_data") => e.deletes = true,
                Op::Host(n) if reentrant && calls_out(n) => (e.writes, e.deletes) = (true, true),
                _ => {}
            }
        }
        // A key helper: store the parameters, then make the vector.
        e.pure = matches!(
            b.ops.as_slice(),
            [.., Op::Host("vec_new_from_linear_memory"), Op::Wasm(I::End)]
        ) && b.ops[..b.ops.len() - 2].iter().all(|op| {
            matches!(
                op,
                Op::Wasm(I::I32Const(_) | I::LocalGet(_) | I::I64Const(_) | I::I64Store(_))
            )
        });
        e
    };
    let mut out = bodies.iter().map(direct).collect::<Vec<_>>();
    loop {
        let before = out.clone();
        for (i, b) in bodies.iter().enumerate() {
            for op in &b.ops {
                if let Op::LocalCall(t) = op {
                    let callee = out[*t as usize];
                    out[i].writes |= callee.writes;
                    out[i].deletes |= callee.deletes;
                }
            }
        }
        if out == before {
            return out;
        }
    }
}

fn calls_out(n: &str) -> bool {
    matches!(
        n,
        "call"
            | "try_call"
            | "require_auth"
            | "require_auth_for_args"
            | "create_contract"
            | "create_contract_with_constructor"
            | "delegate_account_auth"
    )
}

/// Operands taken and left by an instruction, unless it needs special care.
fn arity(op: &I<'static>) -> Option<(usize, usize)> {
    Some(match op {
        I::I64Const(_) | I::I32Const(_) | I::LocalGet(_) | I::GlobalGet(_) | I::MemorySize(_) => {
            (0, 1)
        }
        I::Drop | I::LocalSet(_) | I::GlobalSet(_) | I::BrIf(_) => (1, 0),
        I::I64Eqz
        | I::I32Eqz
        | I::I32WrapI64
        | I::I64ExtendI32U
        | I::I64ExtendI32S
        | I::I64Clz
        | I::I32Clz
        | I::I64Extend8S
        | I::I64Load(_)
        | I::I64Load8U(_)
        | I::I64Load32U(_)
        | I::I32Load(_)
        | I::I32Load8U(_)
        | I::LocalTee(_)
        | I::MemoryGrow(_)
        | I::I64Ctz => (1, 1),
        I::I64Store(_) | I::I64Store8(_) | I::I64Store32(_) | I::I32Store(_) | I::I32Store8(_) => {
            (2, 0)
        }
        I::I64Eq
        | I::I64Ne
        | I::I64LtS
        | I::I64LtU
        | I::I64GtS
        | I::I64GtU
        | I::I64LeS
        | I::I64LeU
        | I::I64GeS
        | I::I64GeU
        | I::I64Add
        | I::I64Sub
        | I::I64Mul
        | I::I64DivS
        | I::I64DivU
        | I::I64RemS
        | I::I64RemU
        | I::I64And
        | I::I64Or
        | I::I64Xor
        | I::I64Shl
        | I::I64ShrS
        | I::I64ShrU
        | I::I32Eq
        | I::I32Ne
        | I::I32Add
        | I::I32Sub
        | I::I32Mul
        | I::I32And
        | I::I32Or
        | I::I32Xor
        | I::I32Shl
        | I::I32ShrU
        | I::I32ShrS
        | I::I32LtU
        | I::I32LtS
        | I::I32GtU
        | I::I32GtS
        | I::I32GeU
        | I::I32GeS
        | I::I32LeU
        | I::I32LeS => (2, 1),
        I::Select => (3, 1),
        _ => return None,
    })
}

/// A key, its storage class, the threshold and the target. The instance has
/// no key.
type Extension = (Option<Rc<Term>>, i64, i64, i64);

#[derive(Clone, Default)]
struct Facts {
    /// What a local was assigned, by version.
    names: BTreeMap<(u32, u32), Rc<Term>>,
    /// The instruction that first computed each term.
    known: BTreeMap<Rc<Term>, usize>,
    present: BTreeSet<(Rc<Term>, i64)>,
    /// The instruction that left the result of a presence test. It holds
    /// until a write or deletion, whichever way it came out.
    tested: BTreeMap<(Rc<Term>, i64), usize>,
    /// Entries whose lifetime was extended, with the arguments. Lifetimes
    /// never shrink, so doing the same again has no effect.
    extended: BTreeSet<Extension>,
    /// Extensions that ran if the entry existed at the time.
    extended_if_present: BTreeSet<Extension>,
    /// The instruction that left each entry's value, on the stack.
    values: BTreeMap<(Rc<Term>, i64), usize>,
}

impl Facts {
    /// Forget what a write may change. Two keys can name the same entry.
    fn write(&mut self) {
        self.values.clear();
        self.tested.clear();
        // This may have created an entry with the shortest lifetime.
        self.extended_if_present.clear();
    }
    fn delete(&mut self) {
        self.write();
        self.present.clear();
        self.extended.clear();
    }
    fn touch(&mut self, e: Effects) {
        if e.deletes {
            self.delete();
        } else if e.writes {
            self.write();
        }
    }
}

struct Scope {
    facts: Facts,
    height: usize,
    /// Produces a value at its end.
    result: bool,
    /// The entry whose presence decides an `if`.
    guard: Option<(Rc<Term>, i64)>,
    end: usize,
    /// Facts at the end of the first arm, unless it never gets there.
    first: Option<Option<Facts>>,
}

/// `literals` is the first static address that is never written.
pub(super) fn reuse(bodies: &mut [Body], literals: usize, reentrant: bool) {
    let effects = effects(bodies, reentrant);
    let arities = bodies.iter().map(|b| b.arity as usize).collect::<Vec<_>>();
    for body in bodies {
        if let Some(ops) = rewrite(body, &effects, &arities, literals, reentrant) {
            body.ops = ops;
        }
    }
}

fn rewrite(
    body: &mut Body,
    effects: &[Effects],
    arities: &[usize],
    literals: usize,
    reentrant: bool,
) -> Option<Vec<Op>> {
    let ops = &body.ops;
    // Where each construct ends, and which locals it assigns.
    let mut ends = vec![ops.len(); ops.len()];
    let mut open = vec![];
    for (i, op) in ops.iter().enumerate() {
        match op {
            Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => open.push(i),
            Op::Wasm(I::End) => {
                if let Some(start) = open.pop() {
                    ends[start] = i;
                }
            }
            _ => {}
        }
    }
    let assigned = |a: usize, b: usize| {
        ops[a..b].iter().filter_map(|op| match op {
            Op::Wasm(I::LocalSet(l) | I::LocalTee(l)) => Some(*l),
            _ => None,
        })
    };
    let mut version = vec![0u32; body.slots as usize];
    let mut facts = Facts::default();
    let mut stack: Vec<Operand> = vec![];
    let mut scopes: Vec<Scope> = vec![];
    let mut stores: Vec<(i32, Operand)> = vec![];
    let mut edits: BTreeMap<usize, Edit> = BTreeMap::new();
    let mut slots: BTreeMap<usize, u32> = BTreeMap::new();
    let mut next = body.slots;
    let mut dead = false;
    let mut guard: Option<(Rc<Term>, i64)> = None;
    let opaque = |start, end| Operand {
        start,
        end,
        term: None,
        fixed: false,
    };
    // Use `slot` instead of the result of instruction `i`, whose operands
    // begin at `start`.
    let reuse = |start: usize, i: usize, taken: usize, fixed: bool, value: I<'static>| {
        if fixed {
            let mut new = vec![Op::Wasm(I::Drop); taken];
            new.push(Op::Wasm(value));
            (i, Edit::Replace(i, new))
        } else {
            (start, Edit::Replace(i, vec![Op::Wasm(value)]))
        }
    };
    for (i, op) in ops.iter().enumerate() {
        if dead
            && !matches!(
                op,
                Op::Wasm(I::End | I::Else | I::If(_) | I::Loop(_) | I::Block(_))
            )
        {
            continue;
        }
        let condition = guard.take();
        match op {
            Op::Exit(_) | Op::Convert(_) | Op::Place(..) => return None,
            Op::End => stack.push(opaque(i, i)),
            Op::Wasm(I::If(ty)) => {
                if !dead {
                    stack.pop()?;
                }
                scopes.push(Scope {
                    facts: facts.clone(),
                    height: stack.len(),
                    result: !matches!(ty, BlockType::Empty),
                    guard: condition.clone(),
                    end: ends[i],
                    first: None,
                });
                if let Some(k) = condition {
                    facts.present.insert(k);
                }
            }
            Op::Wasm(kind @ (I::Loop(ty) | I::Block(ty))) => {
                if matches!(kind, I::Loop(_)) {
                    // The body may run again after everything it does.
                    for l in assigned(i, ends[i]) {
                        version[l as usize] += 1;
                    }
                    let mut touched = Effects::default();
                    for op in &ops[i..ends[i]] {
                        match op {
                            Op::Host("put_contract_data") => touched.writes = true,
                            Op::Host("del_contract_data") => touched.deletes = true,
                            Op::Host(n) if reentrant && calls_out(n) => touched.deletes = true,
                            Op::LocalCall(t) => {
                                touched.writes |= effects[*t as usize].writes;
                                touched.deletes |= effects[*t as usize].deletes;
                            }
                            _ => {}
                        }
                    }
                    facts.touch(touched);
                }
                scopes.push(Scope {
                    facts: facts.clone(),
                    height: stack.len(),
                    result: !matches!(ty, BlockType::Empty),
                    guard: None,
                    end: ends[i],
                    first: None,
                });
            }
            Op::Wasm(I::Else) => {
                let scope = scopes.last_mut()?;
                stack.truncate(scope.height);
                let first = std::mem::replace(&mut facts, scope.facts.clone());
                scope.first = Some((!dead).then_some(first));
                dead = false;
            }
            Op::Wasm(I::End) => {
                let Some(scope) = scopes.pop() else { break };
                let start = (0..i).rev().find(|&s| ends[s] == i)?;
                stack.truncate(scope.height);
                if scope.result {
                    stack.push(opaque(start, i));
                }
                debug_assert_eq!(scope.end, i);
                let conditional = matches!(ops[start], Op::Wasm(I::If(_)));
                let branches = ops[start..i]
                    .iter()
                    .any(|op| matches!(op, Op::Wasm(I::Br(_) | I::BrIf(_))));
                // A failure that leaves the function cannot reach this point,
                // so the other path's facts still hold.
                let certain = match (conditional, &scope.first, dead) {
                    _ if branches => None,
                    (true, None, true) => Some(scope.facts.clone()),
                    (true, Some(Some(first)), true) => Some(first.clone()),
                    (true, Some(None), false) | (false, _, false) => Some(facts.clone()),
                    _ => None,
                };
                if let Some(certain) = certain {
                    facts = certain;
                    dead = false;
                    continue;
                }
                let inner = std::mem::replace(&mut facts, scope.facts);
                // Anything the construct did may have happened.
                let mut touched = Effects::default();
                for op in &ops[start..i] {
                    match op {
                        Op::Host("put_contract_data") => touched.writes = true,
                        Op::Host("del_contract_data") => touched.deletes = true,
                        Op::Host(n) if reentrant && calls_out(n) => touched.deletes = true,
                        Op::LocalCall(t) => {
                            touched.writes |= effects[*t as usize].writes;
                            touched.deletes |= effects[*t as usize].deletes;
                        }
                        _ => {}
                    }
                }
                facts.touch(touched);
                if let Some((key, class)) = scope.guard
                    && matches!(ops[start], Op::Wasm(I::If(_)))
                    && !branches
                    && !(touched.writes || touched.deletes)
                {
                    // The first arm ran exactly if the entry exists.
                    let first = scope.first.unwrap_or(Some(inner)).unwrap_or_default();
                    let own = first.extended.into_iter();
                    let own = own.filter(|e| e.0.as_ref() == Some(&key) && e.1 == class);
                    facts.extended_if_present.extend(own);
                }
                dead = false;
            }
            Op::Wasm(I::Return | I::Unreachable | I::Br(_)) => dead = true,
            Op::Wasm(w) => {
                let (pops, pushes) = arity(w)?;
                let at = stack.len().checked_sub(pops)?;
                let taken = stack.split_off(at);
                match w {
                    I::I64Const(n) => stack.push(Operand {
                        term: Some(Term::Const(*n).into()),
                        ..opaque(i, i)
                    }),
                    I::I32Const(n) => stack.push(Operand {
                        term: Some(Term::Address(*n).into()),
                        ..opaque(i, i)
                    }),
                    I::LocalGet(l) => {
                        let local = (*l, version[*l as usize]);
                        let term = facts.names.get(&local).cloned();
                        stack.push(Operand {
                            term: Some(
                                term.unwrap_or_else(|| Term::Local(local.0, local.1).into()),
                            ),
                            ..opaque(i, i)
                        });
                    }
                    I::LocalSet(l) | I::LocalTee(l) => {
                        version[*l as usize] += 1;
                        if let Some(t) = &taken[0].term {
                            let local = (*l, version[*l as usize]);
                            facts.names.insert(local, t.clone());
                        }
                        if matches!(w, I::LocalTee(_)) {
                            stack.push(Operand {
                                fixed: true,
                                end: i,
                                ..taken[0].clone()
                            });
                        }
                    }
                    I::I32WrapI64 => {
                        if let Some(Term::Host("has_contract_data", args)) =
                            taken[0].term.as_deref()
                            && let Term::Const(class) = &*args[1]
                        {
                            guard = Some((args[0].clone(), *class));
                        }
                        stack.push(opaque(taken[0].start, i));
                    }
                    I::I64Store(m) if m.offset == 0 => {
                        let mut taken = taken.into_iter();
                        let (address, value) = (taken.next()?, taken.next()?);
                        match address.term.as_deref() {
                            Some(Term::Address(a)) => {
                                stores.push((
                                    *a,
                                    Operand {
                                        start: address.start,
                                        end: value.end,
                                        fixed: fixed(
                                            &[address.clone(), value.clone()],
                                            value.end + 1,
                                        ),
                                        term: value.term,
                                    },
                                ));
                            }
                            _ => stores.clear(),
                        }
                        continue;
                    }
                    _ => {
                        let start = taken.first().map_or(i, |o| o.start);
                        if pushes == 1 {
                            stack.push(opaque(start, i));
                        }
                    }
                }
                if !matches!(w, I::I64Const(_)) {
                    stores.clear();
                }
            }
            Op::LocalCall(t) => {
                let at = stack.len().checked_sub(arities[*t as usize])?;
                let taken = stack.split_off(at);
                let start = taken.first().map_or(i, |o| o.start);
                let fixed = fixed(&taken, i);
                let e = effects[*t as usize];
                facts.touch(e);
                let term = (e.pure && taken.iter().all(|o| o.term.is_some())).then(|| {
                    Rc::new(Term::Call(
                        *t,
                        taken.into_iter().map(|o| o.term.unwrap()).collect(),
                    ))
                });
                stack.push(Operand {
                    start,
                    end: i,
                    term,
                    fixed,
                });
                stores.clear();
            }
            Op::Host(n) => {
                let n = *n;
                let at = stack.len().checked_sub(crate::abi::import(n).2)?;
                let taken = stack.split_off(at);
                let mut start = taken.first().map_or(i, |o| o.start);
                let mut fixed = fixed(&taken, i);
                let terms = taken
                    .iter()
                    .map(|o| o.term.clone())
                    .collect::<Option<Vec<_>>>();
                let mut term = None;
                match n {
                    "has_contract_data" | "get_contract_data" => {
                        if let Some([key, class]) = terms.as_deref()
                            && let Term::Const(c) = &**class
                        {
                            let k = (key.clone(), *c);
                            if n == "has_contract_data" {
                                if facts.present.contains(&k) {
                                    edits.extend([reuse(start, i, 2, fixed, I::I64Const(1))]);
                                } else if let Some(&first) = facts.tested.get(&k) {
                                    let slot = *slots.entry(first).or_insert_with(|| {
                                        next += 1;
                                        next - 1
                                    });
                                    edits.insert(first, Edit::Keep(slot));
                                    edits.extend([reuse(start, i, 2, fixed, I::LocalGet(slot))]);
                                } else {
                                    facts.tested.insert(k, i);
                                }
                                term =
                                    Some(Rc::new(Term::Host(n, vec![key.clone(), class.clone()])));
                            } else if let Some(&first) = facts.values.get(&k) {
                                let slot = *slots.entry(first).or_insert_with(|| {
                                    next += 1;
                                    next - 1
                                });
                                edits.insert(first, Edit::Keep(slot));
                                edits.extend([reuse(start, i, 2, fixed, I::LocalGet(slot))]);
                            } else {
                                facts.values.insert(k.clone(), i);
                                facts.present.insert(k);
                            }
                        }
                    }
                    "put_contract_data" => {
                        facts.write();
                        if let (Some(key), Some(Term::Const(c))) =
                            (&taken[0].term, taken[2].term.as_deref())
                        {
                            let k = (key.clone(), *c);
                            facts.present.insert(k.clone());
                            facts.values.insert(k, taken[1].end);
                        }
                    }
                    "extend_contract_data_ttl"
                    | "extend_current_contract_instance_and_code_ttl" => {
                        let entry = match terms.as_deref() {
                            Some([key, class, t, e]) => Some((Some(key), Some(class), t, e)),
                            Some([t, e]) => Some((None, None, t, e)),
                            _ => None,
                        };
                        if let Some((key, class, t, e)) = entry
                            && let (Term::Const(t), Term::Const(e)) = (&**t, &**e)
                            && let Some(class) = class.map_or(Some(2), |c| match **c {
                                Term::Const(c) => Some(c),
                                _ => None,
                            })
                        {
                            let entry = (key.cloned(), class, *t, *e);
                            let present =
                                key.is_none_or(|k| facts.present.contains(&(k.clone(), class)));
                            if facts.extended.contains(&entry)
                                || present && facts.extended_if_present.contains(&entry)
                            {
                                let count = taken.len();
                                edits.extend([reuse(start, i, count, fixed, I::I64Const(2))]);
                            } else {
                                facts.extended.insert(entry);
                                // It fails on an entry that does not exist.
                                facts.present.extend(key.map(|k| (k.clone(), class)));
                            }
                        }
                    }
                    // The code entry changes, and with it the lifetime.
                    "update_current_contract_wasm" => facts.delete(),
                    "del_contract_data" => {
                        facts.delete();
                    }
                    "vec_new_from_linear_memory" => {
                        let n = stores.len();
                        let whole = matches!(terms.as_deref(), Some([p, len])
                            if **p == Term::Const(4) && **len == Term::Const(((n as i64) << 32) | 4));
                        let mut parts = std::mem::take(&mut stores);
                        parts.reverse();
                        let exact = parts
                            .iter()
                            .enumerate()
                            .all(|(j, (a, o))| *a == 8 * j as i32 && o.term.is_some());
                        if whole && n > 0 && exact {
                            start = parts[0].1.start;
                            // The stores follow the last value.
                            let parts = parts.iter().map(|(_, o)| o.clone());
                            let parts = parts.collect::<Vec<_>>();
                            fixed |= self::fixed(&parts, taken[0].start - n);
                            term = Some(Rc::new(Term::Vector(
                                parts.into_iter().map(|o| o.term.unwrap()).collect(),
                            )));
                        }
                    }
                    _ if PURE.contains(&n) => {
                        // Only static contents are fixed for the invocation.
                        let fixed = !n.ends_with("linear_memory")
                            || matches!(terms.as_deref(), Some([p, _])
                                if matches!(**p, Term::Const(p) if p >> 32 >= literals as i64));
                        if fixed && let Some(terms) = terms {
                            term = Some(Rc::new(Term::Host(n, terms)));
                        }
                    }
                    _ => {
                        if reentrant && calls_out(n) {
                            facts.delete();
                        }
                    }
                }
                stack.push(Operand {
                    start,
                    end: i,
                    term,
                    fixed,
                });
                stores.clear();
            }
        }
        // Reuse an equal term, or remember this one.
        if let Some(top) = stack.last()
            && matches!(op, Op::Host(_) | Op::LocalCall(_))
            && let Some(t) = top.term.clone()
            && worthwhile(&t)
            && !matches!(*t, Term::Host("has_contract_data", _))
        {
            match facts.known.get(&t) {
                Some(&first) => {
                    let slot = *slots.entry(first).or_insert_with(|| {
                        next += 1;
                        next - 1
                    });
                    edits.insert(first, Edit::Keep(slot));
                    let count = match op {
                        Op::Host(n) => crate::abi::import(n).2,
                        Op::LocalCall(t) => arities[*t as usize],
                        _ => unreachable!(),
                    };
                    let slot = I::LocalGet(slot);
                    edits.extend([reuse(top.start, i, count, top.fixed, slot)]);
                }
                None => {
                    facts.known.insert(t, i);
                }
            }
        }
    }
    if edits.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(ops.len());
    let mut skip = 0;
    for (i, op) in ops.iter().enumerate() {
        if i < skip {
            continue;
        }
        match edits.get(&i) {
            Some(Edit::Replace(last, new)) => {
                out.extend(new.iter().cloned());
                skip = last + 1;
            }
            Some(Edit::Keep(slot)) => {
                out.push(op.clone());
                out.push(Op::Wasm(I::LocalTee(*slot)));
            }
            None => out.push(op.clone()),
        }
    }
    body.slots = next;
    Some(take_known_branches(out))
}

/// `if` on a known presence always takes its first arm. A block keeps the
/// depth of any branch inside it and costs nothing.
fn take_known_branches(ops: Vec<Op>) -> Vec<Op> {
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    let mut i = 0;
    while i < ops.len() {
        if let [
            Op::Wasm(I::I64Const(1)),
            Op::Wasm(I::I32WrapI64),
            Op::Wasm(I::If(ty)),
            ..,
        ] = &ops[i..]
        {
            let (mut depth, mut middle, mut end) = (0, None, i + 2);
            for (j, op) in ops.iter().enumerate().skip(i + 2) {
                match op {
                    Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => depth += 1,
                    Op::Wasm(I::Else) if depth == 1 => middle = Some(j),
                    Op::Wasm(I::End) => {
                        depth -= 1;
                        if depth == 0 {
                            end = j;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let mut arm = vec![Op::Wasm(I::Block(*ty))];
            arm.extend_from_slice(&ops[i + 3..middle.unwrap_or(end)]);
            arm.push(Op::Wasm(I::End));
            let branches = arm
                .iter()
                .any(|op| matches!(op, Op::Wasm(I::Br(_) | I::BrIf(_))));
            if !branches {
                arm.remove(0);
                arm.pop();
            }
            out.extend(take_known_branches(arm));
            i = end + 1;
            continue;
        }
        out.push(ops[i].clone());
        i += 1;
    }
    out
}
