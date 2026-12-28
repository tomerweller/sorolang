//! Whole-module passes over lowered bodies, before imports are assigned.
//!
//! Lowering emits straightforward code and calls a shared function whenever
//! it needs a multi-instruction primitive. Only here is every body visible,
//! so only here do we decide what to merge, inline, share or discard. Each
//! pass preserves traps and the order of observable effects.
use super::*;

pub(super) struct Body {
    pub arity: u32,
    pub slots: u32,
    pub ops: Vec<Op>,
    /// No loop can reach it, so size matters more than speed.
    pub cold: bool,
}

pub(super) struct Program {
    pub bodies: Vec<Body>,
    /// Exported names in declaration order.
    pub exports: Vec<(String, usize)>,
    /// Addresses from here on hold only static data.
    pub literals: usize,
    /// Functions that proofs call by position: never merged or discarded.
    pub pinned: Vec<usize>,
}

pub(super) fn encode(op: &Op, out: &mut Vec<u8>) {
    let mut tagged = |tag: u8, n: usize| {
        out.push(tag);
        out.extend(n.to_le_bytes());
    };
    match op {
        Op::Wasm(i) => {
            out.push(0);
            i.encode(out);
        }
        Op::LocalCall(i) => tagged(1, *i as usize),
        Op::Exit(n) => tagged(3, *n),
        Op::Host(name) => {
            out.push(5);
            out.extend(name.as_bytes());
            out.push(0);
        }
        Op::ArithDomain | Op::Convert(_) | Op::Place(..) => {
            unreachable!("helpers are resolved before optimization")
        }
    }
}

fn key(ops: &[Op]) -> Vec<u8> {
    let mut out = vec![];
    ops.iter().for_each(|op| encode(op, &mut out));
    out
}

impl Program {
    /// Everything but the passes that only make code more compact.
    pub(super) fn simplify(&mut self, arithmetic: &Operations) {
        self.discard_unreachable();
        self.select_imports(arithmetic);
        self.dedupe();
        self.inline_single_use();
        facts::reuse(&mut self.bodies, self.literals);
        for body in &mut self.bodies {
            body.tidy();
        }
    }

    pub(super) fn compact(&mut self) {
        // Each use costs a call, so leave small modules alone.
        let large = self.bodies.iter().map(|b| b.ops.len()).sum::<usize>() >= 1_000;
        if large {
            outline::outline(&mut self.bodies);
            for body in &mut self.bodies {
                body.tidy();
            }
        }
        for body in &mut self.bodies {
            share_exits(&mut body.ops);
        }
        self.pin();
    }

    /// Move pinned functions to the front, where proof rules expect them.
    fn pin(&mut self) {
        let mut order = self.pinned.clone();
        order.extend((0..self.bodies.len()).filter(|i| !self.pinned.contains(i)));
        let mut place = vec![0; order.len()];
        for (new, &old) in order.iter().enumerate() {
            place[old] = new;
        }
        let mut bodies = std::mem::take(&mut self.bodies)
            .into_iter()
            .map(Some)
            .collect::<Vec<_>>();
        self.bodies = order.iter().map(|&i| bodies[i].take().unwrap()).collect();
        self.calls(|i| *i = place[*i as usize] as u32);
        for (_, i) in &mut self.exports {
            *i = place[*i];
        }
        self.pinned = (0..self.pinned.len()).collect();
    }

    fn calls(&mut self, mut f: impl FnMut(&mut u32)) {
        for body in &mut self.bodies {
            for op in &mut body.ops {
                if let Op::LocalCall(i) = op {
                    f(i);
                }
            }
        }
    }

    /// Give identical functions one body, including exported ones. Merging
    /// callees can make their callers identical, so repeat until stable.
    fn dedupe(&mut self) {
        loop {
            let mut seen = BTreeMap::new();
            let canonical = self
                .bodies
                .iter()
                .enumerate()
                .map(|(i, b)| {
                    let own = self.pinned.contains(&i).then_some(i);
                    *seen
                        .entry((own, b.arity, b.slots, key(&b.ops)))
                        .or_insert(i)
                })
                .collect::<Vec<_>>();
            if canonical.iter().enumerate().all(|(i, &c)| i == c) {
                break;
            }
            self.calls(|i| *i = canonical[*i as usize] as u32);
            for (_, i) in &mut self.exports {
                *i = canonical[*i];
            }
            self.discard_unreachable();
        }
    }

    fn discard_unreachable(&mut self) {
        let mut live = vec![false; self.bodies.len()];
        let mut pending = self.pinned.clone();
        pending.extend(self.exports.iter().map(|(_, i)| *i));
        while let Some(i) = pending.pop() {
            if !std::mem::replace(&mut live[i], true) {
                pending.extend(self.bodies[i].ops.iter().filter_map(|op| match op {
                    Op::LocalCall(i) => Some(*i as usize),
                    _ => None,
                }));
            }
        }
        let mut next = 0;
        let renumber = live
            .iter()
            .map(|&l| {
                next += usize::from(l);
                next.wrapping_sub(1)
            })
            .collect::<Vec<_>>();
        let mut keep = live.iter();
        self.bodies.retain(|_| *keep.next().unwrap());
        for i in &mut self.pinned {
            *i = renumber[*i];
        }
        self.calls(|i| *i = renumber[*i as usize] as u32);
        for (_, i) in &mut self.exports {
            *i = renumber[*i];
        }
    }

    /// A function with one caller only adds a call, its frame and its header.
    fn inline_single_use(&mut self) {
        let mut uses = vec![0; self.bodies.len()];
        self.calls(|i| uses[*i as usize] += 1);
        for (_, i) in &self.exports {
            uses[*i] = usize::MAX;
        }
        for i in &self.pinned {
            uses[*i] = usize::MAX;
        }
        // Callees first. A cycle of single-use functions is unreachable from
        // any export, so it has already been discarded.
        fn visit(p: &mut Program, uses: &[usize], done: &mut [bool], i: usize) {
            if std::mem::replace(&mut done[i], true) {
                return;
            }
            let targets = p.bodies[i].ops.iter().filter_map(|op| match op {
                Op::LocalCall(t) => Some(*t as usize),
                _ => None,
            });
            for t in targets.collect::<Vec<_>>() {
                visit(p, uses, done, t);
            }
            let ops = std::mem::take(&mut p.bodies[i].ops);
            let mut out = Vec::with_capacity(ops.len());
            let mut loops = vec![];
            for op in ops {
                match &op {
                    Op::Wasm(I::Loop(_)) => loops.push(true),
                    Op::Wasm(I::Block(_) | I::If(_)) => loops.push(false),
                    Op::Wasm(I::End) => {
                        loops.pop();
                    }
                    Op::LocalCall(t) if uses[*t as usize] == 1 => {
                        let base = p.bodies[i].slots;
                        let callee = &p.bodies[*t as usize];
                        let result = base + callee.slots;
                        splice(&mut out, callee, base, loops.contains(&true));
                        p.bodies[i].slots = result + 1;
                        continue;
                    }
                    _ => {}
                }
                out.push(op);
            }
            p.bodies[i].ops = out;
        }
        let mut done = vec![false; self.bodies.len()];
        for i in 0..self.bodies.len() {
            visit(self, &uses, &mut done, i);
        }
        self.discard_unreachable();
    }

    /// Host call sites reachable from an export, averaged over all exports.
    /// Counts both arms of a branch and one iteration of a loop.
    pub(super) fn typical_calls(&self) -> u64 {
        self.average_calls(|ops| ops.iter().filter(|op| matches!(op, Op::Host(_))).count())
    }

    /// No more than `typical_calls` after `compact`, which can only merge
    /// failing arms that do the same.
    pub(super) fn fewest_calls(&self) -> u64 {
        self.average_calls(|ops| {
            let mut arms = std::collections::BTreeSet::new();
            let (mut calls, mut i) = (0, 0);
            while i < ops.len() {
                if let Some(n) = guard(ops, i) {
                    // Compacting can also rename locals.
                    let same = ops[i + 1..][..n].iter().map(|op| match op {
                        Op::Wasm(I::LocalGet(_)) => Op::Wasm(I::LocalGet(0)),
                        op => op.clone(),
                    });
                    let same = same.collect::<Vec<_>>();
                    if arms.insert(key(&same)) {
                        calls += same.iter().filter(|op| matches!(op, Op::Host(_))).count();
                    }
                    i += n;
                }
                calls += usize::from(matches!(ops[i], Op::Host(_)));
                i += 1;
            }
            calls
        })
    }

    fn average_calls(&self, own: impl Fn(&[Op]) -> usize) -> u64 {
        fn visit(p: &Program, own: &[u64], i: usize, known: &mut Vec<Option<u64>>) -> u64 {
            if let Some(n) = known[i] {
                return n;
            }
            known[i] = Some(0);
            let n = p.bodies[i].ops.iter().fold(own[i], |n, op| match op {
                Op::LocalCall(t) => n.saturating_add(visit(p, own, *t as usize, known)),
                _ => n,
            });
            known[i] = Some(n);
            n
        }
        let own = self.bodies.iter().map(|b| own(&b.ops) as u64);
        let own = own.collect::<Vec<_>>();
        let mut known = vec![None; self.bodies.len()];
        let exports = self.exports.iter();
        // A short chain of helpers can double its call count at each level.
        // Each estimate already fits u64, so their average does too.
        let total = exports
            .map(|(_, i)| u128::from(visit(self, &own, *i, &mut known)))
            .sum::<u128>();
        (total / self.exports.len().max(1) as u128) as u64
    }

    pub(super) fn hosts(&self) -> std::collections::BTreeSet<&'static str> {
        let ops = self.bodies.iter().flat_map(|b| &b.ops);
        ops.filter_map(|op| match op {
            Op::Host(n) => Some(*n),
            _ => None,
        })
        .collect()
    }

    /// Instantiation charges for every import on every invocation, about as
    /// much as 22 host calls. Prefer a function the module has anyway when it
    /// gives the same result and the same error.
    fn select_imports(&mut self, arithmetic: &Operations) {
        let hosts = self.hosts();
        // Tagged 0 - 1 and 0 / 0 raise the same host error. Only choose a
        // fallback if none is imported: subtraction costs less on failure,
        // while signed division keeps signed-only modules one byte smaller.
        let sub = ("u256_sub", 12, 268);
        let div = ("i256_div", 13, 13);
        let unsigned = arithmetic
            .unsigned
            .iter()
            .any(|op| matches!(op, Arithmetic::Sub | Arithmetic::Div | Arithmetic::Rem));
        let (raiser, a, b) = [div, sub, ("u256_div", 12, 12), ("u256_rem_euclid", 12, 12)]
            .into_iter()
            .find(|(n, ..)| hosts.contains(n))
            .unwrap_or(if unsigned { sub } else { div });
        let empty = hosts.contains("bytes_new_from_linear_memory");
        // A literal converted to bytes never needs to be a string first.
        let text = |ops: &[Op]| {
            matches!(
                ops,
                [
                    Op::Host("string_new_from_linear_memory"),
                    Op::Host("string_to_bytes")
                ]
            )
        };
        let count = |name: &str| {
            let ops = self.bodies.iter().flat_map(|b| &b.ops);
            ops.filter(|op| matches!(op, Op::Host(n) if *n == name))
                .count()
        };
        let pairs = self
            .bodies
            .iter()
            .flat_map(|b| b.ops.windows(2))
            .filter(|w| text(w))
            .count();
        let dropped = ["string_new_from_linear_memory", "string_to_bytes"]
            .into_iter()
            .filter(|&n| count(n) == pairs)
            .count();
        let bytes = pairs > 0 && (empty || dropped > 0);
        // Limbs order i128 values too, without a comparison import.
        let limbs = hosts.contains("obj_cmp:i128")
            && !hosts.contains("obj_cmp")
            && hosts.contains("obj_to_i128_hi64")
            && hosts.contains("obj_to_i128_lo64");
        let compare = self.bodies.len() as u32;
        let mut scratch = Vec::new();
        for body in &mut self.bodies {
            std::mem::swap(&mut scratch, &mut body.ops);
            let mut ops = scratch.drain(..).peekable();
            body.ops.reserve(ops.len());
            while let Some(op) = ops.next() {
                match op {
                    Op::ArithDomain => body.ops.extend([
                        Op::Wasm(I::I64Const(a)),
                        Op::Wasm(I::I64Const(b)),
                        Op::Host(raiser),
                    ]),
                    Op::Host("bytes_new") if empty => body.ops.extend([
                        Op::Wasm(I::I64Const(4)),
                        Op::Wasm(I::I64Const(4)),
                        Op::Host("bytes_new_from_linear_memory"),
                    ]),
                    Op::Host("string_new_from_linear_memory")
                        if bytes && matches!(ops.peek(), Some(Op::Host("string_to_bytes"))) =>
                    {
                        ops.next();
                        body.ops.push(Op::Host("bytes_new_from_linear_memory"));
                    }
                    Op::Host("obj_cmp:i128") if limbs => body.ops.push(Op::LocalCall(compare)),
                    Op::Host("obj_cmp:i128") => body.ops.push(Op::Host("obj_cmp")),
                    op => body.ops.push(op),
                }
            }
        }
        if limbs {
            self.bodies.push(compare_limbs());
        }
    }
}

#[test]
fn host_call_estimates_saturate_on_doubling_call_graphs() {
    let body = |ops| Body {
        arity: 0,
        slots: 0,
        ops,
        cold: true,
    };
    let mut bodies = vec![body(vec![Op::Host("get_ledger_sequence")])];
    for i in 0..65 {
        bodies.push(body(vec![Op::LocalCall(i), Op::LocalCall(i)]));
    }
    let program = Program {
        bodies,
        exports: vec![("a".into(), 64), ("b".into(), 65)],
        pinned: vec![],
        literals: 0,
    };
    assert_eq!(program.fewest_calls(), u64::MAX);
    assert_eq!(program.typical_calls(), u64::MAX);
}

/// Inputs in stack order and optional result. Each flag is true for i64,
/// false for i32, as in the outliner's operand stack.
pub(super) type StackTypes = (&'static [bool], Option<bool>);

/// Fixed signatures for outlining.
pub(super) fn stack_types(op: &I<'_>) -> Option<StackTypes> {
    const I32: bool = false;
    const I64: bool = true;
    Some(match op {
        I::I64Const(_) | I::LocalGet(_) => (&[], Some(I64)),
        I::I32Const(_) => (&[], Some(I32)),
        I::LocalSet(_) => (&[I64], None),
        I::LocalTee(_) | I::I64Clz => (&[I64], Some(I64)),
        I::I64Eqz | I::I32WrapI64 => (&[I64], Some(I32)),
        I::I32Eqz => (&[I32], Some(I32)),
        I::I64ExtendI32S | I::I64ExtendI32U | I::I64Load(_) => (&[I32], Some(I64)),
        I::I64Store(_) => (&[I32, I64], None),
        I::I64Eq
        | I::I64Ne
        | I::I64LtS
        | I::I64LtU
        | I::I64GtS
        | I::I64GtU
        | I::I64LeS
        | I::I64LeU
        | I::I64GeS
        | I::I64GeU => (&[I64, I64], Some(I32)),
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
        | I::I64ShrU => (&[I64, I64], Some(I64)),
        I::I32Eq | I::I32Ne | I::I32And | I::I32Or | I::I32Add | I::I32Sub => {
            (&[I32, I32], Some(I32))
        }
        _ => return None,
    })
}

/// Fuel for a call, before anything the callee does.
const CALL: usize = 67;

/// Fuel for one instruction, charged with the rest of its scope.
pub(super) fn op_fuel(op: &Op) -> usize {
    match op {
        Op::LocalCall(_) | Op::Host(_) => CALL,
        Op::Wasm(I::I64Load(_) | I::I64Load32U(_) | I::I64Load8U(_)) => 3,
        Op::Wasm(I::I64Store(_) | I::I64Store32(_) | I::I64Store8(_)) => 2,
        Op::Wasm(I::GlobalGet(_) | I::GlobalSet(_) | I::MemorySize(_) | I::MemoryGrow(_)) => 4,
        Op::Wasm(I::Block(_) | I::Loop(_) | I::End) => 0,
        _ => 1,
    }
}

/// The engine charges a whole scope on entry: a function, a loop or one arm
/// of an if. Code that follows an exit or a trap in the same scope is paid
/// for even when it does not run. Nested scopes pay for themselves.
fn scope_fuel(ops: &[Op]) -> usize {
    let mut nested = vec![];
    let mut fuel = 0;
    for op in ops {
        let cost = op_fuel(op);
        if !nested.contains(&true) {
            fuel += cost;
        }
        match op {
            Op::Wasm(I::Block(_)) => nested.push(false),
            Op::Wasm(I::If(_) | I::Loop(_)) => nested.push(true),
            Op::Wasm(I::End) => {
                nested.pop();
            }
            _ => {}
        }
    }
    fuel
}

/// Copy a callee into its only call site. Its parameters are on the stack.
fn splice(out: &mut Vec<Op>, callee: &Body, base: u32, in_loop: bool) {
    for p in (0..callee.arity).rev() {
        out.push(Op::Wasm(I::LocalSet(base + p)));
    }
    if in_loop {
        // A call starts with zeroed locals. The caller's own are zeroed only
        // once, so later iterations need an explicit reset.
        let (_, entry) = callee.liveness();
        for l in callee.arity..callee.slots {
            if entry.contains(0, l) {
                out.push(Op::Wasm(I::I64Const(0)));
                out.push(Op::Wasm(I::LocalSet(base + l)));
            }
        }
    }
    let result = base + callee.slots;
    let (last, body) = callee.ops.split_last().unwrap();
    assert!(matches!(last, Op::Wasm(I::End)));
    let returns = body.iter().any(|op| matches!(op, Op::Wasm(I::Return)));
    if returns {
        out.push(Op::Wasm(I::Block(BlockType::Empty)));
    }
    // The call was prepaid with the rest of its scope. A longer body needs a
    // scope of its own so that paths which stop earlier do not pay for it.
    let scoped = scope_fuel(body) > CALL;
    if scoped {
        out.push(Op::Wasm(I::Loop(BlockType::Empty)));
    }
    let mut depth = u32::from(scoped);
    let value = |out: &mut Vec<Op>| {
        if !ends_unreachable(out) {
            out.push(Op::Wasm(I::LocalSet(result)));
        }
    };
    for op in body {
        let op = match op {
            Op::Wasm(I::LocalGet(l)) => Op::Wasm(I::LocalGet(l + base)),
            Op::Wasm(I::LocalSet(l)) => Op::Wasm(I::LocalSet(l + base)),
            Op::Wasm(I::LocalTee(l)) => Op::Wasm(I::LocalTee(l + base)),
            Op::Wasm(I::Return) => {
                out.push(Op::Wasm(I::LocalSet(result)));
                Op::Wasm(I::Br(depth))
            }
            op => {
                match op {
                    Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => depth += 1,
                    Op::Wasm(I::End) => depth -= 1,
                    _ => {}
                }
                op.clone()
            }
        };
        out.push(op);
    }
    if returns || scoped {
        value(out);
        for _ in 0..u32::from(returns) + u32::from(scoped) {
            out.push(Op::Wasm(I::End));
        }
        out.push(Op::Wasm(I::LocalGet(result)));
    }
}

fn ends_unreachable(ops: &[Op]) -> bool {
    matches!(
        ops.last(),
        Some(Op::Wasm(I::Unreachable | I::Return | I::Br(_)))
    )
}

/// One set of locals per row, in a single allocation.
pub(super) struct Sets {
    words: usize,
    bits: Vec<u64>,
}

impl Sets {
    fn new(rows: usize, locals: u32) -> Self {
        let words = locals.div_ceil(64) as usize;
        Self {
            words,
            bits: vec![0; rows * words],
        }
    }
    fn row(&self, i: usize) -> &[u64] {
        &self.bits[i * self.words..][..self.words]
    }
    fn insert(&mut self, i: usize, l: u32) {
        self.bits[i * self.words + l as usize / 64] |= 1 << (l % 64);
    }
    pub(super) fn contains(&self, i: usize, l: u32) -> bool {
        self.bits[i * self.words + l as usize / 64] >> (l % 64) & 1 == 1
    }
    fn iter(&self, i: usize) -> impl Iterator<Item = u32> + '_ {
        self.row(i).iter().enumerate().flat_map(|(w, &bits)| {
            let mut rest = bits;
            std::iter::from_fn(move || {
                let b = (rest != 0).then(|| rest.trailing_zeros())?;
                rest &= rest - 1;
                Some(w as u32 * 64 + b)
            })
        })
    }
}

impl Body {
    fn tidy(&mut self) {
        peephole(&mut self.ops);
        self.allocate_locals();
        peephole(&mut self.ops);
    }

    /// Locals live after each instruction, and on entry (one row).
    pub(super) fn liveness(&self) -> (Sets, Sets) {
        let n = self.ops.len();
        // Resolve every structured branch to an instruction index.
        let mut ends = vec![n; n];
        let mut elses = vec![None; n];
        let mut open = vec![];
        for (i, op) in self.ops.iter().enumerate() {
            match op {
                Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => open.push(i),
                Op::Wasm(I::Else) => elses[*open.last().unwrap()] = Some(i),
                Op::Wasm(I::End) => {
                    if let Some(start) = open.pop() {
                        ends[start] = i;
                        if let Some(e) = elses[start] {
                            ends[e] = i;
                        }
                    }
                }
                _ => {}
            }
        }
        let mut next: Vec<[Option<usize>; 2]> = vec![[None; 2]; n];
        for (i, op) in self.ops.iter().enumerate() {
            let target = |d: &u32| {
                let depth = open.len().checked_sub(1 + *d as usize)?;
                let start: usize = open[depth];
                Some(if matches!(self.ops[start], Op::Wasm(I::Loop(_))) {
                    start
                } else {
                    ends[start]
                })
            };
            let after = (i + 1 < n).then_some(i + 1);
            next[i] = match op {
                Op::Wasm(I::Return | I::Unreachable) => [None; 2],
                Op::Wasm(I::Br(d)) => [target(d), None],
                Op::Wasm(I::BrIf(d)) => [after, target(d)],
                Op::Wasm(I::If(_)) => [after, Some(elses[i].map_or(ends[i], |e| e + 1))],
                Op::Wasm(I::Else) => [Some(ends[i]), None],
                _ => [after, None],
            };
            match op {
                Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => open.push(i),
                Op::Wasm(I::End) => {
                    open.pop();
                }
                _ => {}
            }
        }
        let mut before = Sets::new(n.max(1), self.slots);
        let mut after = Sets::new(n, self.slots);
        let mut live = vec![0; before.words];
        // Without a branch back to a loop, one backward pass is exact.
        let repeats = next
            .iter()
            .enumerate()
            .any(|(i, to)| to.iter().flatten().any(|&s| s <= i));
        let mut changed = true;
        while changed {
            changed = false;
            for i in (0..n).rev() {
                live.fill(0);
                for s in next[i].iter().flatten() {
                    for (a, b) in live.iter_mut().zip(before.row(*s)) {
                        *a |= b;
                    }
                }
                after.bits[i * after.words..][..after.words].copy_from_slice(&live);
                match &self.ops[i] {
                    Op::Wasm(I::LocalGet(l)) => live[*l as usize / 64] |= 1 << (l % 64),
                    Op::Wasm(I::LocalSet(l) | I::LocalTee(l)) => {
                        live[*l as usize / 64] &= !(1 << (l % 64));
                    }
                    _ => {}
                }
                if live != before.row(i) {
                    before.bits[i * before.words..][..before.words].copy_from_slice(&live);
                    changed = repeats;
                }
            }
        }
        before.bits.truncate(before.words);
        (after, before)
    }

    /// Discard unread values, then let locals with disjoint lifetimes share
    /// a slot. Copies between them disappear.
    fn allocate_locals(&mut self) {
        let (after, _) = self.liveness();
        for (i, op) in self.ops.iter_mut().enumerate() {
            match op {
                Op::Wasm(I::LocalSet(l)) if !after.contains(i, *l) => *op = Op::Wasm(I::Drop),
                Op::Wasm(I::LocalTee(l)) if !after.contains(i, *l) => *op = Op::Wasm(I::Nop),
                _ => {}
            }
        }
        self.ops.retain(|op| !matches!(op, Op::Wasm(I::Nop)));
        peephole(&mut self.ops);
        let (after, entry) = self.liveness();
        let n = self.slots;
        let mut clash = Sets::new(n as usize, n);
        let mut conflict = |a: u32, b: u32| {
            if a != b {
                clash.insert(a as usize, b);
                clash.insert(b as usize, a);
            }
        };
        // Parameters arrive together; other entry values must start at zero.
        for a in 0..self.arity {
            for b in (0..self.arity).chain(entry.iter(0)) {
                conflict(a, b);
            }
        }
        for a in entry.iter(0) {
            for b in entry.iter(0) {
                conflict(a, b);
            }
        }
        let mut copies = vec![vec![]; n as usize];
        for (i, op) in self.ops.iter().enumerate() {
            if let Op::Wasm(I::LocalSet(l) | I::LocalTee(l)) = op {
                let source = match i.checked_sub(1).map(|i| &self.ops[i]) {
                    Some(Op::Wasm(I::LocalGet(s) | I::LocalTee(s))) => Some(*s),
                    _ => None,
                };
                if let Some(s) = source {
                    copies[*l as usize].push(s);
                    copies[s as usize].push(*l);
                }
                for other in after.iter(i).filter(|o| Some(*o) != source) {
                    conflict(*l, other);
                }
            }
        }
        let mut color = vec![None; n as usize];
        for p in 0..self.arity {
            color[p as usize] = Some(p);
        }
        let mut used = self.arity;
        let order = self
            .ops
            .iter()
            .filter_map(|op| match op {
                Op::Wasm(I::LocalGet(l) | I::LocalSet(l) | I::LocalTee(l)) => Some(*l),
                _ => None,
            })
            .collect::<Vec<_>>();
        for l in order {
            if color[l as usize].is_some() {
                continue;
            }
            let free = |c: u32| {
                clash
                    .iter(l as usize)
                    .all(|other| color[other as usize] != Some(c))
            };
            let preferred = copies[l as usize]
                .iter()
                .filter_map(|&s| color[s as usize])
                .find(|&c| free(c));
            let c = preferred.unwrap_or_else(|| (0..=used).find(|&c| free(c)).unwrap());
            used = used.max(c + 1);
            color[l as usize] = Some(c);
        }
        for op in &mut self.ops {
            if let Op::Wasm(I::LocalGet(l) | I::LocalSet(l) | I::LocalTee(l)) = op {
                *l = color[*l as usize].unwrap();
            }
        }
        self.slots = used;
    }
}

/// Encoded size. Unresolved indices and addresses take their usual width.
pub(super) fn bytes(op: &Op) -> usize {
    match op {
        Op::Wasm(i) => {
            let mut out = vec![];
            i.encode(&mut out);
            out.len()
        }
        _ => 2,
    }
}

/// Order two i128 values, at least one of them an object, like `obj_cmp`.
fn compare_limbs() -> Body {
    let mut ops = vec![];
    // Slots 2 and 3 hold the high words; 0 and 1 become the low words.
    for v in 0..2 {
        ops.extend([
            Op::Wasm(I::LocalGet(v)),
            Op::Wasm(I::I64Const(64)),
            Op::Wasm(I::I64And),
            Op::Wasm(I::I64Eqz),
            Op::Wasm(I::If(BlockType::Empty)),
            Op::Wasm(I::LocalGet(v)),
            Op::Wasm(I::I64Const(63)),
            Op::Wasm(I::I64ShrS),
            Op::Wasm(I::LocalSet(v + 2)),
            Op::Wasm(I::LocalGet(v)),
            Op::Wasm(I::I64Const(8)),
            Op::Wasm(I::I64ShrS),
            Op::Wasm(I::LocalSet(v)),
            Op::Wasm(I::Else),
            Op::Wasm(I::LocalGet(v)),
            Op::Host("obj_to_i128_hi64"),
            Op::Wasm(I::LocalSet(v + 2)),
            Op::Wasm(I::LocalGet(v)),
            Op::Host("obj_to_i128_lo64"),
            Op::Wasm(I::LocalSet(v)),
            Op::Wasm(I::End),
        ]);
    }
    let order = |a, b, gt: I<'static>, lt: I<'static>| {
        [
            I::LocalGet(a),
            I::LocalGet(b),
            gt,
            I::I64ExtendI32U,
            I::LocalGet(a),
            I::LocalGet(b),
            lt,
            I::I64ExtendI32U,
            I::I64Sub,
        ]
        .map(Op::Wasm)
    };
    ops.extend(
        [
            I::LocalGet(2),
            I::LocalGet(3),
            I::I64Ne,
            I::If(BlockType::Empty),
        ]
        .map(Op::Wasm),
    );
    ops.extend(order(2, 3, I::I64GtS, I::I64LtS));
    ops.extend([I::Return, I::End].map(Op::Wasm));
    ops.extend(order(0, 1, I::I64GtU, I::I64LtU));
    ops.push(Op::Wasm(I::End));
    Body {
        arity: 2,
        slots: 4,
        ops,
        cold: false,
    }
}

/// Fold adjacent stack operations until nothing changes.
fn peephole(ops: &mut Vec<Op>) {
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    for op in ops.drain(..) {
        out.push(op);
        loop {
            let n = out.len();
            // Unused projections from scratch cannot trap: the module
            // always allocates at least one page when it unpacks records.
            if let [
                ..,
                Op::Wasm(I::I32Const(0)),
                Op::Wasm(I::I64Load(place)),
                Op::Wasm(I::Drop),
            ] = out.as_slice()
                && place.offset <= (WASM_PAGE_BYTES - 8) as u64
            {
                out.truncate(n - 3);
                continue;
            }
            let replacement = match &out[n.saturating_sub(2)..] {
                [Op::Wasm(a), Op::Wasm(b)] => match (a, b) {
                    (I::LocalSet(a), I::LocalGet(b)) if a == b => Some(Some(I::LocalTee(*a))),
                    (I::LocalGet(a), I::LocalSet(b)) if a == b => Some(None),
                    (I::LocalGet(a), I::LocalTee(b)) if a == b => Some(Some(I::LocalGet(*a))),
                    (I::LocalTee(a), i @ (I::LocalTee(b) | I::LocalSet(b))) if a == b => {
                        Some(Some(i.clone()))
                    }
                    (I::LocalTee(a), I::Drop) => Some(Some(I::LocalSet(*a))),
                    (I::LocalGet(_) | I::I64Const(_) | I::I32Const(_), I::Drop) => Some(None),
                    (I::I64ExtendI32U, I::I32WrapI64) => Some(None),
                    (I::I64ExtendI32U, I::I64Eqz) => Some(Some(I::I32Eqz)),
                    (I::I64Eq, I::I32Eqz) => Some(Some(I::I64Ne)),
                    (I::I64Ne, I::I32Eqz) => Some(Some(I::I64Eq)),
                    (I::I64LtS, I::I32Eqz) => Some(Some(I::I64GeS)),
                    (I::I64GeS, I::I32Eqz) => Some(Some(I::I64LtS)),
                    (I::I64GtS, I::I32Eqz) => Some(Some(I::I64LeS)),
                    (I::I64LeS, I::I32Eqz) => Some(Some(I::I64GtS)),
                    (I::I64LtU, I::I32Eqz) => Some(Some(I::I64GeU)),
                    (I::I64GeU, I::I32Eqz) => Some(Some(I::I64LtU)),
                    (I::I64GtU, I::I32Eqz) => Some(Some(I::I64LeU)),
                    (I::I64LeU, I::I32Eqz) => Some(Some(I::I64GtU)),
                    _ => None,
                },
                _ => None,
            };
            let Some(replacement) = replacement else {
                break;
            };
            out.truncate(n - 2);
            let Some(i) = replacement else { break };
            out.push(Op::Wasm(i));
        }
    }
    *ops = out;
}

/// The length of a guard's failing arm, if `ops[i]` is a guard. The arm has no
/// state of its own: constants, host calls and reads of the function's locals.
fn guard(ops: &[Op], i: usize) -> Option<usize> {
    if !matches!(ops[i], Op::Wasm(I::If(BlockType::Empty))) {
        return None;
    }
    for (n, op) in ops[i + 1..].iter().enumerate() {
        match op {
            Op::Wasm(I::Unreachable | I::Return) => {
                return matches!(ops.get(i + n + 2), Some(Op::Wasm(I::End))).then_some(n + 1);
            }
            Op::Wasm(I::I64Const(_) | I::Drop | I::LocalGet(_)) | Op::Host(_) => {}
            _ => return None,
        }
    }
    None
}

/// Leave the function from one place per distinct failure. A guard becomes
/// one forward branch instead of its own copy of the failing arm.
fn share_exits(ops: &mut Vec<Op>) {
    // `return` in an arm must supply its own result.
    let valid = |tail: &[Op]| tail.len() > 1 || matches!(tail, [Op::Wasm(I::Unreachable)]);
    let mut tails: Vec<(Vec<u8>, Vec<Op>, usize)> = vec![];
    for i in 0..ops.len() {
        if let Some(n) = guard(ops, i) {
            let tail = &ops[i + 1..i + 1 + n];
            if valid(tail) {
                let k = key(tail);
                match tails.iter_mut().find(|t| t.0 == k) {
                    Some(t) => t.2 += 1,
                    None => tails.push((k, tail.to_vec(), 1)),
                }
            }
        }
    }
    // if/end plus the arm, against br_if; then block/end plus one arm. Tails
    // that call the host sit in a loop, which charges only when reached.
    let scoped = |tail: &[Op]| tail.len() > 1;
    tails.retain(|(_, tail, uses)| {
        let size = tail.iter().map(bytes).sum::<usize>();
        uses * (1 + size) > 3 + size + if scoped(tail) { 3 } else { 1 }
    });
    if tails.is_empty() {
        return;
    }
    let mut out = vec![];
    for _ in &tails {
        out.push(Op::Wasm(I::Block(BlockType::Empty)));
    }
    let mut i = 0;
    while i < ops.len() - 1 {
        if let Some(n) = guard(ops, i) {
            let k = key(&ops[i + 1..i + 1 + n]);
            if let Some(exit) = tails.iter().position(|t| t.0 == k) {
                out.push(Op::Exit(exit));
                i += n + 2;
                continue;
            }
        }
        out.push(ops[i].clone());
        i += 1;
    }
    if !ends_unreachable(&out) {
        out.push(Op::Wasm(I::Return));
    }
    let count = tails.len();
    for (j, (_, tail, _)) in tails.into_iter().enumerate() {
        out.push(Op::Wasm(I::End));
        let scoped = scoped(&tail);
        if scoped {
            out.push(Op::Wasm(I::Loop(BlockType::Empty)));
        }
        out.extend(tail);
        if scoped {
            out.push(Op::Wasm(I::End));
        }
        // Without a value at the end of an inner scope, control must not
        // appear to continue from it.
        if scoped && j + 1 == count {
            out.push(Op::Wasm(I::Unreachable));
        }
    }
    out.push(Op::Wasm(I::End));
    // Resolve each exit now that the nesting is final. The guard's branch
    // depth counts the constructs still open inside the outermost blocks.
    let mut depth = 0usize;
    for op in &mut out {
        match op {
            Op::Wasm(I::If(_) | I::Loop(_) | I::Block(_)) => depth += 1,
            Op::Wasm(I::End) => depth = depth.saturating_sub(1),
            Op::Exit(exit) => *op = Op::Wasm(I::BrIf((depth - count + *exit) as u32)),
            _ => {}
        }
    }
    *ops = out;
}
