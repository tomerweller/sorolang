//! Give repeated instruction runs one shared body. A call costs 67 fuel, so
//! this only looks at code that no loop can reach.
use super::*;
use optimize::{Body, bytes, encode};
use std::hash::{DefaultHasher, Hasher};

const LONGEST: usize = 48;

/// A run that behaves like a function: it takes operands and locals, leaves
/// one i64 and assigns nothing that is read later.
#[derive(Clone)]
struct Run {
    body: usize,
    start: usize,
    end: usize,
    operands: usize,
    /// Locals read before they are assigned, in order of first use.
    inputs: Vec<u32>,
    size: usize,
    /// Equal for runs with the same normalized encoding, rarely otherwise.
    hash: u64,
}

/// Whether each operand and result is an i64, or None for control flow.
fn types(op: &Op) -> Option<(&'static [bool], Option<bool>)> {
    const T: bool = true;
    const F: bool = false;
    Some(match op {
        Op::Host(n) => {
            const ALL: [bool; 8] = [true; 8];
            (&ALL[..crate::abi::import(n).2], Some(T))
        }
        Op::End => (&[], Some(F)),
        Op::Wasm(i) => match i {
            I::I64Const(_) | I::LocalGet(_) => (&[], Some(T)),
            I::I32Const(_) => (&[], Some(F)),
            I::LocalSet(_) => (&[T], None),
            I::LocalTee(_) | I::I64Clz | I::I64Extend8S | I::I64ExtendI32S => match i {
                I::I64ExtendI32S => (&[F], Some(T)),
                _ => (&[T], Some(T)),
            },
            I::I64Eqz | I::I32WrapI64 => (&[T], Some(F)),
            I::I32Eqz => (&[F], Some(F)),
            I::I64ExtendI32U => (&[F], Some(T)),
            I::I64Load(_) => (&[F], Some(T)),
            I::I64Store(_) => (&[F, T], None),
            I::I64Eq
            | I::I64Ne
            | I::I64LtS
            | I::I64LtU
            | I::I64GtS
            | I::I64GtU
            | I::I64LeS
            | I::I64LeU
            | I::I64GeS
            | I::I64GeU => (&[T, T], Some(F)),
            I::I64Add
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
            | I::I64ShrU => (&[T, T], Some(T)),
            I::I32Eq | I::I32Ne | I::I32And | I::I32Or | I::I32Add | I::I32Sub => {
                (&[F, F], Some(F))
            }
            _ => return None,
        },
        _ => return None,
    })
}

/// Whether every address and length a memory function takes is a literal
/// here. Those that read or fill an object take it first; it may be computed.
fn constant_arguments(before: &[Op], host: &str) -> bool {
    let object = ["unpack", "copy", "index_in"]
        .iter()
        .any(|n| host.contains(n));
    let numbers = crate::abi::import(host).2 - usize::from(object);
    before.len() >= numbers
        && before[before.len() - numbers..]
            .iter()
            .all(|op| matches!(op, Op::Wasm(I::I64Const(_))))
}

/// Encode an operation with locals named by first use, so that runs
/// differing only in their slots match.
fn normalize(op: &Op, names: &mut Vec<u32>, out: &mut Vec<u8>) {
    let mut name = |l: &u32| {
        let known = names.iter().position(|m| m == l);
        known.unwrap_or_else(|| {
            names.push(*l);
            names.len() - 1
        }) as u32
    };
    let renamed = match op {
        Op::Wasm(I::LocalGet(l)) => I::LocalGet(name(l)),
        Op::Wasm(I::LocalSet(l)) => I::LocalSet(name(l)),
        Op::Wasm(I::LocalTee(l)) => I::LocalTee(name(l)),
        op => return encode(op, out),
    };
    encode(&Op::Wasm(renamed), out)
}

impl Run {
    fn key(&self, bodies: &[Body]) -> Vec<u8> {
        let (mut names, mut out) = (vec![], vec![]);
        for op in &bodies[self.body].ops[self.start..=self.end] {
            normalize(op, &mut names, &mut out);
        }
        // Which locals are inputs also depends on the code around them.
        out.push(self.operands as u8);
        let place = |l| names.iter().position(|m| m == l).unwrap() as u8;
        out.extend(self.inputs.iter().map(place));
        out
    }
}

/// What each run that contains an instruction needs to know about it.
struct Step {
    size: usize,
    types: Option<(&'static [bool], Option<bool>)>,
    /// Identifies it, except for the locals it names.
    hash: u64,
}

impl Step {
    fn new(op: &Op) -> Self {
        let mut code = vec![];
        normalize(op, &mut vec![], &mut code);
        let mut hasher = DefaultHasher::new();
        hasher.write(&code);
        Self {
            size: bytes(op),
            types: types(op),
            hash: hasher.finish(),
        }
    }
}

fn mix(hash: u64, next: u64) -> u64 {
    (hash.rotate_left(5) ^ next).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// All runs starting at `start`, shortest first.
fn runs(
    index: usize,
    body: &Body,
    steps: &[Step],
    after: &optimize::Sets,
    start: usize,
    arities: &[u32],
    found: &mut Vec<Run>,
) {
    let mut stack: Vec<bool> = vec![];
    let mut operands = 0;
    let mut scopes: Vec<(usize, Option<bool>)> = vec![];
    let mut names: Vec<u32> = vec![];
    let mut inputs: Vec<u32> = vec![];
    let mut assigned: Vec<u32> = vec![];
    let mut hash = 0;
    let mut size = 0;
    let window = body.ops.iter().zip(steps).enumerate();
    for (end, (op, step)) in window.skip(start).take(LONGEST) {
        size += step.size;
        let mut pop = |stack: &mut Vec<bool>, floor: usize, want: bool| {
            if stack.len() > floor {
                return stack.pop() == Some(want);
            }
            // Take it from below the run, as a parameter.
            if floor > 0 || !want {
                return false;
            }
            operands += 1;
            true
        };
        let floor = scopes.last().map_or(0, |s| s.0);
        match op {
            Op::Wasm(I::If(ty)) => {
                if !pop(&mut stack, floor, false) {
                    return;
                }
                let result = match ty {
                    BlockType::Empty => None,
                    BlockType::Result(t) => Some(*t == I64),
                    _ => return,
                };
                scopes.push((stack.len(), result));
            }
            Op::Wasm(I::Else | I::End) => {
                let Some(&(height, result)) = scopes.last() else {
                    return;
                };
                stack.truncate(height);
                if matches!(op, Op::Wasm(I::End)) {
                    scopes.pop();
                    stack.extend(result);
                }
            }
            Op::Wasm(I::Unreachable) if !scopes.is_empty() => {}
            Op::LocalCall(t) => {
                for _ in 0..arities[*t as usize] {
                    if !pop(&mut stack, floor, true) {
                        return;
                    }
                }
                stack.push(true);
            }
            Op::Wasm(I::Drop) => {
                if stack.len() > floor {
                    stack.pop();
                } else {
                    return;
                }
            }
            // Buffer addresses stay constant where they are used, so that
            // proofs can bound them.
            Op::Host(n)
                if n.ends_with("linear_memory")
                    && !constant_arguments(&body.ops[start..end], n) =>
            {
                return;
            }
            _ => {
                let Some((takes, gives)) = step.types else {
                    return;
                };
                for want in takes.iter().rev() {
                    if !pop(&mut stack, floor, *want) {
                        return;
                    }
                }
                stack.extend(gives);
            }
        }
        hash = mix(hash, step.hash);
        if let Op::Wasm(i @ (I::LocalGet(l) | I::LocalSet(l) | I::LocalTee(l))) = op {
            let writes = !matches!(i, I::LocalGet(_));
            let known = names.iter().position(|m| m == l);
            hash = mix(hash, known.unwrap_or(names.len()) as u64);
            if known.is_none() {
                names.push(*l);
                // An assignment inside an arm may not happen, so a later
                // read could see the caller's value.
                if !writes || !scopes.is_empty() {
                    inputs.push(*l);
                }
            }
            if writes {
                assigned.push(*l);
            }
        }
        if scopes.is_empty()
            && stack == [true]
            && end > start + 2
            && operands + inputs.len() <= 6
            && assigned.iter().all(|l| !after.contains(end, *l))
        {
            let hash = inputs.iter().fold(mix(hash, operands as u64), |h, l| {
                mix(h, names.iter().position(|m| m == l).unwrap() as u64)
            });
            found.push(Run {
                body: index,
                start,
                end,
                operands,
                inputs: inputs.clone(),
                size,
                hash,
            });
        }
    }
}

/// All runs in code that no loop in the body can reach.
fn candidates(index: usize, body: &Body, arities: &[u32]) -> Vec<Run> {
    let mut found = vec![];
    if !body.cold {
        return found;
    }
    let (after, _) = body.liveness();
    let steps = body.ops.iter().map(Step::new).collect::<Vec<_>>();
    let mut depth = 0;
    let mut loops = vec![];
    for start in 0..body.ops.len() {
        match &body.ops[start] {
            Op::Wasm(I::Loop(_)) => {
                // A loop without a branch back is only a fuel scope.
                let mut level = 0;
                let repeats = body.ops[start..]
                    .iter()
                    .take_while(|op| {
                        level += match op {
                            Op::Wasm(I::Loop(_) | I::If(_) | I::Block(_)) => 1,
                            Op::Wasm(I::End) => -1,
                            _ => 0,
                        };
                        level > 0
                    })
                    .any(|op| matches!(op, Op::Wasm(I::Br(_) | I::BrIf(_))));
                loops.push(repeats);
                depth += usize::from(repeats);
            }
            Op::Wasm(I::If(_) | I::Block(_)) => loops.push(false),
            Op::Wasm(I::End) => depth -= usize::from(loops.pop() == Some(true)),
            _ => {}
        }
        if depth == 0 {
            runs(index, body, &steps, &after, start, arities, &mut found);
        }
    }
    found
}

pub(super) fn outline(bodies: &mut Vec<Body>) {
    let limit = bodies.len();
    // Only bodies that a round edits need another look.
    let mut found: Vec<Option<Vec<Run>>> = vec![None; limit];
    for _ in 0..12 {
        let arities = bodies.iter().map(|b| b.arity).collect::<Vec<_>>();
        for (i, runs) in found.iter_mut().enumerate() {
            runs.get_or_insert_with(|| candidates(i, &bodies[i], &arities));
        }
        // Stable, so equal runs stay in program order.
        let mut all = found.iter().flatten().flatten().collect::<Vec<_>>();
        all.sort_by_key(|run| run.hash);
        // Rank by bytes saved: each use becomes a call and its arguments.
        let mut ranked = vec![];
        for group in all.chunk_by(|a, b| a.hash == b.hash) {
            if group.len() == 1 {
                continue;
            }
            let mut uses: Vec<&Run> = vec![];
            for &run in group {
                let clear = uses
                    .last()
                    .is_none_or(|u| u.body != run.body || u.end < run.start);
                if clear {
                    uses.push(run);
                }
            }
            let first = &uses[0];
            let call = 2 + 2 * first.inputs.len();
            let body = first.size + 2 * first.operands + 6;
            let gain = (uses.len() * first.size.saturating_sub(call)) as i64 - body as i64;
            if gain >= 8 && uses.len() > 1 {
                let key = first.key(bodies);
                if uses[1..].iter().all(|u| u.key(bodies) == key) {
                    ranked.push((gain, key, uses));
                }
            }
        }
        if ranked.is_empty() {
            return;
        }
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut taken: Vec<Vec<(usize, usize)>> = vec![vec![]; limit];
        let mut edits: Vec<Vec<(usize, usize, Vec<Op>)>> = vec![vec![]; limit];
        let mut added = vec![];
        let best = ranked[0].0;
        for (gain, _, uses) in ranked {
            // Overlapping choices change the counts, so revisit small ones.
            if gain * 3 < best || added.len() >= 24 {
                break;
            }
            let free = |u: &&Run| taken[u.body].iter().all(|&(a, b)| u.end < a || u.start > b);
            let uses = uses.into_iter().filter(free).collect::<Vec<_>>();
            if uses.len() < 2 {
                continue;
            }
            let first = &uses[0];
            let call = 2 + 2 * first.inputs.len();
            if uses.len() * first.size.saturating_sub(call) < first.size + 2 * first.operands + 14 {
                continue;
            }
            let index = (bodies.len() + added.len()) as u32;
            let arity = (first.operands + first.inputs.len()) as u32;
            let mut slots = arity;
            let mut names: BTreeMap<u32, u32> = BTreeMap::new();
            for (j, l) in first.inputs.iter().enumerate() {
                names.insert(*l, (first.operands + j) as u32);
            }
            let mut ops = (0..first.operands as u32)
                .map(|p| Op::Wasm(I::LocalGet(p)))
                .collect::<Vec<_>>();
            for op in &bodies[first.body].ops[first.start..=first.end] {
                let mut name = |l: &u32| {
                    *names.entry(*l).or_insert_with(|| {
                        slots += 1;
                        slots - 1
                    })
                };
                ops.push(match op {
                    Op::Wasm(I::LocalGet(l)) => Op::Wasm(I::LocalGet(name(l))),
                    Op::Wasm(I::LocalSet(l)) => Op::Wasm(I::LocalSet(name(l))),
                    Op::Wasm(I::LocalTee(l)) => Op::Wasm(I::LocalTee(name(l))),
                    op => op.clone(),
                });
            }
            ops.push(Op::Wasm(I::End));
            added.push(Body {
                arity,
                slots,
                ops,
                cold: false,
                any: false,
            });
            for u in uses {
                let mut new = u
                    .inputs
                    .iter()
                    .map(|l| Op::Wasm(I::LocalGet(*l)))
                    .collect::<Vec<_>>();
                new.push(Op::LocalCall(index));
                taken[u.body].push((u.start, u.end));
                edits[u.body].push((u.start, u.end, new));
            }
        }
        if added.is_empty() {
            return;
        }
        for (i, mut list) in edits.into_iter().enumerate() {
            if !list.is_empty() {
                found[i] = None;
            }
            list.sort_by_key(|e| std::cmp::Reverse(e.0));
            for (start, end, new) in list {
                bodies[i].ops.splice(start..=end, new);
            }
        }
        bodies.extend(added);
    }
}
