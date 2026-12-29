//! Resolve ledger keys that are known before executing the release WASM.
use super::{RuleBuilder, builder::ReadMode, val_sort};
use crate::{
    certora::support::key_shape_support,
    ir::{Expr, Kind, Stmt, Type},
    spec::{RuleValue, Term},
    syntax::{RuleStep, StmtKind, Storage},
};
use soroban_env_common::Tag;
use std::collections::BTreeSet;
use wasm_encoder::{Instruction as I, ValType};

#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
enum Index {
    Local(u32),
    Literal(i64),
}

type Arguments = Vec<Option<Index>>;
type Slots = BTreeSet<(String, Option<Vec<Index>>)>;
type Step = RuleStep<Term, RuleValue, Type>;

// Carry tagged parameters and literals through aliases, branches and helpers.
// Keep unresolved reads: constructor freshness requires the full set.
fn block(
    body: &[Stmt],
    bounded_i128: bool,
    mut env: Arguments,
    pending: &mut Vec<(usize, Arguments)>,
    slots: &mut Slots,
) {
    for stmt in body {
        // Expression-local slots start past the end of this arm's bindings.
        let resolve = |e: &Expr| match &e.kind {
            Kind::Local(id) => *env.get(id.0)?,
            Kind::Literal(lit) => RuleBuilder::literal_word(lit, bounded_i128).map(Index::Literal),
            _ => None,
        };
        let mut exprs: Vec<_> = stmt.expressions().collect();
        while let Some(e) = exprs.pop() {
            exprs.extend(&e.args);
            match &e.kind {
                Kind::Read { name, .. } => {
                    slots.insert((name.clone(), e.args.iter().map(resolve).collect()));
                }
                Kind::LocalCall(id) | Kind::Callback(id) => {
                    pending.push((id.0, e.args.iter().map(resolve).collect()))
                }
                _ => {}
            }
        }
        match &stmt.kind {
            StmtKind::Extend {
                target: Some(target),
                keys,
                ..
            } => {
                slots.insert((target.name.clone(), keys.iter().map(resolve).collect()));
            }
            StmtKind::Let { value, .. } => env.push(resolve(value)),
            StmtKind::If {
                then_body,
                else_body,
                ..
            } => {
                block(then_body, bounded_i128, env.clone(), pending, slots);
                if let Some(otherwise) = else_body {
                    block(otherwise, bounded_i128, env.clone(), pending, slots);
                }
            }
            _ => {}
        }
    }
}

impl RuleBuilder<'_> {
    fn index(&self, key: &Term, ty: &Type) -> Option<Index> {
        if let Term::Literal(lit) = key {
            // Encode a ledger key at its declared width.
            Self::encode_literal_val(lit, val_sort(ty)?, self.imp.bounded_i128).map(Index::Literal)
        } else {
            self.eval_key_val(key).map(Index::Local)
        }
    }

    fn indices(&self, st: &Storage, keys: &[Term]) -> Option<Vec<Index>> {
        if keys.len() != st.indices.len() {
            return None;
        }
        keys.iter()
            .zip(&st.indices)
            .map(|(k, ty)| self.index(k, ty))
            .collect()
    }

    fn key_local(&mut self, key: Index) -> u32 {
        match key {
            Index::Local(id) => id,
            Index::Literal(word) => {
                let id = self.local(ValType::I64);
                self.seq(&[I::I64Const(word), I::LocalSet(id)]);
                id
            }
        }
    }

    fn key_locals(&mut self, keys: &[Index]) -> Vec<u32> {
        keys.iter().map(|&key| self.key_local(key)).collect()
    }

    pub(super) fn storage_indices(&mut self, st: &Storage, keys: &[Term]) -> Option<Vec<u32>> {
        Some(self.key_locals(&self.indices(st, keys)?))
    }

    fn release_reads(&self, method: &str, args: &[u32], later: &[Step]) -> Option<Slots> {
        let functions = &self.contract.functions;
        let find = |name: &str| functions.iter().position(|f| f.name == name);
        let inputs: Arguments = args
            .iter()
            .map(|&local| Some(Index::Local(local)))
            .collect();
        let mut pending = vec![(find(method)?, inputs)];
        for step in later {
            if let Step::Call { method, args, .. } = step {
                let id = find(method)?;
                let args = args
                    .iter()
                    .zip(&functions[id].params)
                    .map(|(arg, (_, ty))| {
                        if let RuleValue::Expr(t) = arg {
                            self.index(t, ty)
                        } else {
                            None
                        }
                    })
                    .collect();
                pending.push((id, args));
            }
        }
        let mut seen = BTreeSet::new();
        let mut slots = Slots::new();
        while let Some((id, mut actual)) = pending.pop() {
            if !seen.insert((id, actual.clone())) {
                continue;
            }
            if seen.len() > 1024 {
                return None;
            }
            let f = &functions[id];
            // A callback's loop arguments are unknown before execution.
            actual.resize(f.params.len(), None);
            block(
                &f.body,
                self.imp.bounded_i128,
                actual,
                &mut pending,
                &mut slots,
            );
        }
        Some(slots)
    }

    // A constructor success witness must never rely on pre-existing entries.
    pub(super) fn fresh_constructor(&mut self, args: &[u32]) -> Option<()> {
        let slots = self.release_reads("__constructor", args, &[])?;
        for (field, keys) in &slots {
            let st = self.contract.storage.get(field)?;
            let locals = self.key_locals(keys.as_ref()?);
            let key = self.emit_storage_key(st, &locals)?;
            self.assume_empty(st, key);
        }
        for (name, st) in &self.contract.storage {
            if st.indices.is_empty()
                && !slots.contains(&(name.clone(), Some(vec![])))
                && let Some(key) = self.emit_storage_key(st, &[])
            {
                self.assume_empty(st, key);
            }
        }
        Some(())
    }

    // Sunbeam can supply arbitrary bits for initial entries. The release's
    // compact immediate-or-object checks operate on tags in the host range.
    // Bound just those inputs, once pre-call locals exist. Never assume the
    // declared type or restrict what the contract can write.
    pub(super) fn begin_calls(&mut self, method: &str, args: &[u32], later: &[Step]) -> Option<()> {
        if self.reads == ReadMode::PostState {
            return Some(());
        }
        self.reads = ReadMode::PostState;
        if method == "__constructor" {
            return Some(());
        }
        // Only forward existing inputs and exactly encodable literals. Reads,
        // call results and expressions with checks must stay at their step.
        for step in later {
            if let Step::Let {
                name,
                ty,
                value: RuleValue::Expr(t @ (Term::Param(_) | Term::Literal(_))),
            } = step
                && let Some(index) = self.index(t, ty)
            {
                let local = self.key_local(index);
                self.param_vals.insert(name.clone(), (local, ty.clone()));
            }
        }
        let mut slots = self.release_reads(method, args, later)?;
        let storage = &self.contract.storage;
        for (name, keys) in std::mem::take(&mut self.initial_tags) {
            let indices = self.indices(&storage[&name], &keys);
            slots.insert((name, indices));
        }
        for (name, keys, _) in self.snapshots.keys() {
            slots.remove(&(name.clone(), self.indices(&storage[name], keys)));
        }
        for (name, keys) in slots {
            // Leave computed keys unconstrained when they aren't available
            // yet. The post-state type checks still run.
            let Some(keys) = keys else { continue };
            let st = &storage[&name];
            if !matches!(st.ty, Type::U64 | Type::I64 | Type::I128 | Type::Symbol)
                || key_shape_support(st).is_err()
            {
                continue;
            }
            let indices = self.key_locals(&keys);
            let (_, val) = self.emit_read_storage(&name, &indices, None, false)?;
            self.seq(&[
                I::LocalGet(val),
                I::I64Const(Tag::val_mask()),
                I::I64And,
                I::I64Const(Tag::ObjectCodeUpperBound as i64),
                I::I64LtU,
            ]);
            self.assume_i32();
        }
        Some(())
    }
}
