//! Lower supported guarantees to rule bodies and reachability witnesses.
mod arithmetic;
mod builder;
mod initial;
mod rules;
mod terms;

pub(super) use arithmetic::literal;
pub(super) use builder::RuleBuilder;

use super::{
    Bundle, HarnessRule, Rule, RuleKind, SkippedClaim,
    wasm::{Linker, assemble, parse_module, verify_rule_memory_isolation},
};
use crate::{
    guarantees::{Channel, ClaimId, ClaimOrigin, Guarantees},
    ir::{Contract, Type},
    spec::Term,
    syntax::RuleStep,
};
use sha2::{Digest, Sha256};
use soroban_env_common::Tag;
use std::collections::{BTreeMap, BTreeSet};
use terms::collect_reads;
use wasm_encoder::{Instruction as I, ValType};

#[derive(Default)]
struct Imports {
    bounded_i128: bool,
    symbolic_objects: BTreeMap<Type, u32>,
    satisfy_fn: Option<u32>,
    assert_fn: u32,
    assume_fn: u32,
    requested_fn: u32,
    auth_count: u32,
    auth_principal: u32,
    auth_scope: u32,
    event_count: u32,
    event_topics: u32,
    event_data: u32,
    map_new: u32,
    map_put: u32,
    mux_address: u32,
    mux_id: u32,
    call_count: u32,
    upgrade_count: u32,
    upgrade_hash: u32,
    expect_error: Option<u32>,
    map_get_fn: Option<u32>,
    has_data_fn: u32,
    get_data_fn: u32,
    obj_cmp_fn: u32,
    vec_from_mem_fn: u32,
    sym_from_mem_fn: u32,
    obj_to_u64_fn: u32,
    obj_to_i64_fn: u32,
    i128_lo64_fn: u32,
    i128_from_pieces: u32,
    i128_hi64_fn: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ValSort {
    U32,
    I32,
    U64,
    I64,
    I128,
    Bool,
    Address,
}

pub(super) fn val_sort(ty: &Type) -> Option<ValSort> {
    match ty {
        Type::U32 => Some(ValSort::U32),
        Type::I32 => Some(ValSort::I32),
        Type::U64 => Some(ValSort::U64),
        Type::I64 => Some(ValSort::I64),
        Type::I128 => Some(ValSort::I128),
        Type::Bool => Some(ValSort::Bool),
        Type::Address => Some(ValSort::Address),
        _ => None,
    }
}

const U64_TAGS: [Tag; 2] = [Tag::U64Small, Tag::U64Object];
const I64_TAGS: [Tag; 2] = [Tag::I64Small, Tag::I64Object];
const I128_TAGS: [Tag; 2] = [Tag::I128Small, Tag::I128Object];

// Types passed through the harness as Soroban Vals. Some, like Symbol,
// can be forwarded without being decoded as specification operands.
fn input_tags(ty: &Type) -> &'static [Tag] {
    match ty {
        Type::U64 => &U64_TAGS,
        Type::I64 => &I64_TAGS,
        Type::I128 => &I128_TAGS,
        Type::Address => &[Tag::AddressObject],
        Type::MuxedAddress => &[Tag::AddressObject, Tag::MuxedAddressObject],
        Type::Bytes | Type::Fixed(32) => &[Tag::BytesObject],
        Type::String => &[Tag::StringObject],
        Type::Symbol => &[Tag::SymbolSmall, Tag::SymbolObject],
        _ => &[],
    }
}

fn param_wasm_type(ty: &Type) -> Option<ValType> {
    match ty {
        Type::U32 | Type::I32 | Type::Bool => Some(ValType::I32),
        _ if !input_tags(ty).is_empty() => Some(ValType::I64),
        _ => None,
    }
}

// These symbolic bindings are allocated by Sunbeam instead of being passed
// as raw WASM parameters. Keep the import order stable.
fn symbolic_object_imports() -> [(Type, &'static str); 2] {
    [
        (Type::Fixed(32), "CVT_nondet_bytes_n_32"),
        (Type::map(Type::Val, Type::Val), "CVT_nondet_map"),
    ]
}

fn is_int_sort(s: ValSort) -> bool {
    matches!(
        s,
        ValSort::U32 | ValSort::I32 | ValSort::U64 | ValSort::I64 | ValSort::I128
    )
}

fn read_cache_key(name: &str, keys: &[Term], default: Option<&Term>) -> builder::ReadKey {
    (name.into(), keys.to_vec(), default.cloned())
}

fn sanitize_id(name: &str) -> String {
    // Source identifiers never start with a digit. Length-prefix each
    // internal component so a.b_c and a_b.c remain distinct in WASM exports.
    let Some(path) = name.strip_prefix('$') else {
        return name.to_owned();
    };
    path.split('$')
        .map(|part| format!("{}_{part}", part.len()))
        .collect::<Vec<_>>()
        .join("_")
}

struct BundleContext<'a> {
    contract: &'a Contract,
    imp: &'a Imports,
    fn_index: &'a BTreeMap<String, u32>,
    rule_data: Vec<u8>,
    rule_symbols: BTreeMap<String, usize>,
}

impl<'a> BundleContext<'a> {
    fn builder(&mut self) -> RuleBuilder<'_> {
        RuleBuilder::new(
            self.contract,
            self.imp,
            &mut self.rule_data,
            &mut self.rule_symbols,
        )
    }
}

pub(super) fn build_bundle(release: &super::Release) -> Result<Bundle, String> {
    let c = &release.ir.contract;
    let guarantees = &release.guarantees;
    let release_wasm = &release.wasm;
    let bounded_i128 = release.bounded_i128;
    let parsed = parse_module(release_wasm)?;
    let inventory = guarantees.report_claims();
    let mut identities = BTreeSet::new();
    for row in &inventory {
        if !identities.insert(&row.id) {
            return Err(format!(
                "verification incomplete: ambiguous obligation [{}] {}",
                row.id.method,
                row.id.statement()
            ));
        }
    }
    let mut linker = Linker::new(&parsed)?;

    use ValType::{I32, I64};
    let mut symbolic_objects = BTreeMap::new();
    for (ty, import) in symbolic_object_imports() {
        if guarantees
            .rules
            .values()
            .flat_map(|r| &r.steps)
            .any(|s| matches!(s, RuleStep::Symbolic {ty: t, ..} if t == &ty))
        {
            symbolic_objects.insert(ty, linker.resolve("env", import, &[], &[I64])?);
        }
    }
    let imp = Imports {
        bounded_i128,
        symbolic_objects,
        map_get_fn: (!c.records.is_empty())
            .then(|| linker.host("map_get"))
            .transpose()?,
        satisfy_fn: (!guarantees.rules.is_empty())
            .then(|| linker.resolve("env", "CERTORA_satisfy_c", &[I32], &[]))
            .transpose()?,
        assert_fn: linker.resolve("env", "CERTORA_assert_c", &[I32], &[])?,
        assume_fn: linker.resolve("env", "CERTORA_assume_c", &[I32], &[])?,
        requested_fn: linker.resolve("env", "CERTORA_SOROBAN_requested", &[I64], &[I64])?,
        auth_count: linker.resolve("env", "CERTORA_SOROBAN_auth_count", &[], &[I64])?,
        auth_principal: linker.resolve("env", "CERTORA_SOROBAN_auth_principal", &[I64], &[I64])?,
        auth_scope: linker.resolve("env", "CERTORA_SOROBAN_auth_scope", &[I64], &[I64])?,
        event_count: linker.resolve("env", "CERTORA_SOROBAN_event_count", &[], &[I64])?,
        event_topics: linker.resolve("env", "CERTORA_SOROBAN_event_topics", &[I64], &[I64])?,
        event_data: linker.resolve("env", "CERTORA_SOROBAN_event_data", &[I64], &[I64])?,
        map_new: linker.host("map_new")?,
        map_put: linker.host("map_put")?,
        mux_address: linker.host("get_address_from_muxed_address")?,
        mux_id: linker.host("get_id_from_muxed_address")?,
        call_count: linker.resolve("env", "CERTORA_SOROBAN_call_count", &[], &[I64])?,
        upgrade_count: linker.resolve("env", "CERTORA_SOROBAN_upgrade_count", &[], &[I64])?,
        upgrade_hash: linker.resolve("env", "CERTORA_SOROBAN_upgrade_hash", &[I64], &[I64])?,
        expect_error: guarantees
            .policies
            .iter()
            .any(|p| p.expected_error().is_some())
            .then(|| linker.resolve("env", "CERTORA_SOROBAN_expect_error", &[I64], &[I64]))
            .transpose()?,
        has_data_fn: linker.host("has_contract_data")?,
        get_data_fn: linker.host("get_contract_data")?,
        // Only equality of addresses, canonical Vals and constructed records
        // is needed here. Contract instructions retain the ordered obj_cmp.
        obj_cmp_fn: linker.resolve("env", "CERTORA_SOROBAN_digest_cmp", &[I64, I64], &[I64])?,
        vec_from_mem_fn: linker.host("vec_new_from_linear_memory")?,
        sym_from_mem_fn: linker.host("symbol_new_from_linear_memory")?,
        obj_to_u64_fn: linker.host("obj_to_u64")?,
        obj_to_i64_fn: linker.host("obj_to_i64")?,
        i128_lo64_fn: linker.host("obj_to_i128_lo64")?,
        i128_from_pieces: linker.host("obj_from_i128_pieces")?,
        i128_hi64_fn: linker.host("obj_to_i128_hi64")?,
    };

    let mut fn_index = BTreeMap::new();
    // Only policy targets and predicates keep pinned internal definitions.
    for (i, f) in crate::backend::pinned(c).into_iter().enumerate() {
        fn_index.insert(c.functions[f].name.clone(), linker.defined(i as u32));
    }
    let entries = linker.entries();
    for f in c.functions.iter().filter(|f| f.public) {
        let index = entries
            .get(&f.name)
            .ok_or_else(|| format!("missing export `{}`", f.name))?;
        fn_index.insert(f.name.clone(), *index);
    }

    let mut ctx = BundleContext {
        contract: c,
        imp: &imp,
        fn_index: &fn_index,
        rule_data: vec![],
        rule_symbols: BTreeMap::new(),
    };
    let mut rules = vec![];
    let mut rule_bodies: Vec<HarnessRule> = vec![];
    let mut skipped = vec![];
    let mut needs_memory = false;

    // Named scenarios have independent assumptions. Never apply them to an
    // inferred method rule, a policy or an invariant.
    for (name, scenario) in &guarantees.rules {
        for witness in [false, true] {
            let (params, body, mem) = ctx
                .build_scenario(scenario, witness)
                .map_err(|why| format!("verification incomplete: rule {name}: {why}"))?;
            needs_memory |= mem;
            let prefix = if witness { "witness" } else { "rule" };
            let export = format!("__certora_{prefix}_{}", sanitize_id(name));
            rule_bodies.push((export.clone(), params, body));
            rules.push(Rule {
                name: export,
                kind: if witness {
                    RuleKind::Reachability
                } else {
                    RuleKind::Method
                },
                method: "*".into(),
                claims: vec![ClaimId::scenario(scenario.statement(name))],
                expect_violation: false,
            });
        }
    }

    // 1. Policy rules: when predicate fails, guarded function must not return
    // normally, and each distinct violating predicate must itself be satisfiable.
    let mut policy_sat_seen: BTreeSet<(String, bool)> = BTreeSet::new();
    for policy in &guarantees.policies {
        if let Some((rule, params, func, mem)) = ctx.build_policy_rule(policy) {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
            if policy_sat_seen.insert((policy.predicate.clone(), policy.negated))
                && let Some((sat, s_params, s_func, s_mem)) = ctx.build_policy_sat_rule(policy)
            {
                needs_memory |= s_mem;
                rule_bodies.push((sat.name.clone(), s_params, s_func));
                rules.push(sat);
            }
        } else {
            skipped.push(SkippedClaim {
                id: policy.formal_id(),
                reason: "policy parameter types not supported in Certora rule".into(),
                required: true,
            });
        }
    }

    // 2. Method postcondition rules + reachability witnesses.
    for (method_name, method) in &guarantees.methods {
        let supported: Vec<_> = method
            .claims
            .iter()
            .filter(|c| c.channel() == Channel::Formal)
            .collect();
        // Unsupported authored postconditions must fail the proof request.
        // Unsupported generated ones are already classified as runtime checks.
        if let Some(reason) = supported.iter().find_map(|c| c.unsupported) {
            return Err(format!("spec {method_name}: {reason}"));
        }
        if supported.is_empty() {
            skipped.push(SkippedClaim {
                id: ClaimId::uncovered(method_name),
                reason: "no method postcondition or successful-return witness".into(),
                required: false,
            });
            continue;
        }
        if let Some((rule, params, func, mem)) =
            ctx.build_method_rule(method_name, method, &supported, false)
        {
            needs_memory |= mem;
            rule_bodies.push((rule.name.clone(), params, func));
            rules.push(rule);
            let (reach, r_params, r_func, r_mem) = ctx
                .build_method_rule(method_name, method, &supported, true)
                .ok_or_else(|| {
                    format!(
                        "verification incomplete: missing successful-return witness for {method_name}"
                    )
                })?;
            needs_memory |= r_mem;
            rule_bodies.push((reach.name.clone(), r_params, r_func));
            rules.push(reach);
        } else {
            for claim in supported {
                skipped.push(SkippedClaim {
                    id: claim.id(method_name),
                    reason: "method expression or ABI not supported in Certora rule".into(),
                    required: claim.origin == ClaimOrigin::Explicit,
                });
            }
        }
    }

    // 3. Invariant rules: base/initialization, pre-state non-vacuity witness,
    // and inductive preservation across EVERY public non-constructor entry point.
    for (inv_idx, inv) in guarantees.invariants.iter().enumerate() {
        if inv.channel() != Channel::Formal {
            continue;
        }
        let required = inv.origin != ClaimOrigin::Inferred;
        let inv_claim = inv.id();
        if let Some(reason) = inv.unsupported {
            if inv.origin == ClaimOrigin::Explicit {
                return Err(format!("invariant: {reason}"));
            }
            skipped.push(SkippedClaim {
                id: inv_claim,
                reason: reason.into(),
                required,
            });
            continue;
        }
        // A bounded preservation step is useful evidence, but is not an
        // inductive proof unless the transition also preserves its domain.
        let mut reads = vec![];
        collect_reads(&inv.term, &mut reads);
        if bounded_i128
            && inv.origin != ClaimOrigin::Explicit
            && reads
                .iter()
                .any(|(name, _)| c.storage[name].ty == Type::I128)
        {
            skipped.push(SkippedClaim {
                id: inv_claim.clone(),
                required: false,
                reason:
                    "bounded i128 step only: closure of the pre-state domain is not established"
                        .into(),
            });
        }
        let mut missing_parts: Vec<String> = vec![];

        // 3a. Base / initialization rule (empty storage, plus __constructor if present).
        let ctor = guarantees.methods.get("__constructor");
        if let Some((init_rule, init_params, init_func, init_mem)) =
            ctx.build_invariant_init_rule(inv_idx, inv, ctor, false)
        {
            needs_memory |= init_mem;
            rule_bodies.push((init_rule.name.clone(), init_params, init_func));
            rules.push(init_rule);
            if ctor.is_some() {
                let (reach, r_params, r_func, r_mem) = ctx
                    .build_invariant_init_rule(inv_idx, inv, ctor, true)
                    .ok_or_else(|| {
                        format!(
                            "verification incomplete: missing initialization witness for invariant {inv_idx}"
                        )
                    })?;
                needs_memory |= r_mem;
                rule_bodies.push((reach.name.clone(), r_params, r_func));
                rules.push(reach);
            }
        } else {
            missing_parts.push(if ctor.is_some() {
                "__constructor".into()
            } else {
                "initial".into()
            });
        }

        // 3b. Pre-state satisfiability witness (rejects vacuous invariants like `invariant false`).
        if let Some((sat, s_params, s_func, s_mem)) = ctx.build_invariant_sat_rule(inv_idx, inv) {
            needs_memory |= s_mem;
            rule_bodies.push((sat.name.clone(), s_params, s_func));
            rules.push(sat);
        } else {
            missing_parts.push("satisfiability".into());
        }

        // 3c. Inductive step across EVERY public non-constructor entry point.
        for (method_name, method) in &guarantees.methods {
            if method_name == "__constructor" {
                continue;
            }
            if let Some((rule, params, func, mem)) =
                ctx.build_invariant_rule(inv_idx, inv, method_name, method)
            {
                needs_memory |= mem;
                rule_bodies.push((rule.name.clone(), params, func));
                rules.push(rule);
            } else {
                missing_parts.push(method_name.clone());
                skipped.push(SkippedClaim {
                    id: inv_claim.clone().at_method(method_name),
                    reason: "method parameter types not supported in Certora invariant rule".into(),
                    required,
                });
            }
        }
        if !missing_parts.is_empty() {
            skipped.push(SkippedClaim {
                id: inv_claim,
                reason: format!(
                    "partial invariant preservation only; uncovered entries: {}",
                    missing_parts.join(", ")
                ),
                required,
            });
        }
    }

    if needs_memory {
        verify_rule_memory_isolation(&parsed, &ctx.rule_data)?;
    }

    let wasm = assemble(linker, rule_bodies, ctx.rule_data, needs_memory)?;
    let release_sha256 = hex::encode(Sha256::digest(release_wasm));

    Ok(Bundle {
        requirements: inventory
            .into_iter()
            .filter(|r| r.channel != Channel::Formal)
            .collect(),
        wasm,
        release_sha256,
        rules,
        skipped,
        bounded_i128: bounded_i128 && uses_i128(c, guarantees),
        full_width_i128: !bounded_i128 && uses_i128(c, guarantees),
    })
}

fn type_uses_i128(ty: &Type) -> bool {
    *ty == Type::I128 || ty.children().any(type_uses_i128)
}

fn uses_i128(c: &Contract, guarantees: &Guarantees) -> bool {
    // Classify the entire bundle conservatively, including unused declarations
    // and symbolic values that occur only in a rule.
    guarantees.rules.values().any(|rule| {
        rule.params.iter().any(|(_, ty)| type_uses_i128(ty))
            || rule.steps.iter().any(|step| match step {
                RuleStep::Symbolic { ty, .. } | RuleStep::Let { ty, .. } => type_uses_i128(ty),
                RuleStep::Call { .. } | RuleStep::Assume(_) => false,
            })
    }) || c
        .functions
        .iter()
        .chain(c.interfaces.values())
        .any(|f| type_uses_i128(&f.output) || f.params.iter().any(|(_, ty)| type_uses_i128(ty)))
        || c.storage
            .values()
            .any(|st| type_uses_i128(&st.ty) || st.indices.iter().any(type_uses_i128))
        || c.records
            .values()
            .any(|fields| fields.iter().any(|(_, ty)| type_uses_i128(ty)))
        || c.schemas
            .values()
            .any(|schema| schema.types().iter().any(|ty| type_uses_i128(ty)))
}

/// Emit a minimal probe module that runs `RuleBuilder::presence` on Soroban
/// independently of contract lowering.
#[doc(hidden)]
pub fn presence_probe(field: &str, indices: &[&str]) -> Vec<u8> {
    use soroban_env_common::{StorageType, Val, meta};
    use wasm_encoder::{
        CodeSection, CustomSection, EntityType, ExportKind, ExportSection, FunctionSection,
        ImportSection, MemorySection, MemoryType, Module, TypeSection, ValType::I64,
    };
    let contract = crate::syntax::parse(
        "contract Keys {
            persistent number: u32 key 4294967295
            persistent tagged[i: u32, j: u32]: u32 key ['K', i, j]
            pub fn f() {}
        }",
        std::path::Path::new("."),
    )
    .and_then(crate::ir::check)
    .unwrap()
    .contract;
    let mut types = TypeSection::new();
    let mut imports = ImportSection::new();
    let mut import = |name| {
        let (module, field, arity) = crate::abi::import(name).unwrap();
        let id = types.len();
        types.ty().function(vec![I64; arity], [I64]);
        imports.import(module, field, EntityType::Function(id));
        id
    };
    let put = import("put_contract_data");
    let imp = Imports {
        has_data_fn: import("has_contract_data"),
        vec_from_mem_fn: import("vec_new_from_linear_memory"),
        ..Default::default()
    };
    let (mut data, mut symbols) = Default::default();
    let mut rb = RuleBuilder::new(&contract, &imp, &mut data, &mut symbols);
    let key = rb.add_param(I64);
    rb.seq(&[
        I::LocalGet(key),
        I::I64Const(Val::from_u32(1).to_val().get_payload() as i64),
        I::I64Const(StorageType::Persistent as i64),
        I::Call(put),
        I::Drop,
    ]);
    let keys = indices
        .iter()
        .map(|s| Term::Literal(s.to_string()))
        .collect::<Vec<_>>();
    rb.presence(field, &keys).unwrap();
    rb.emit(I::I64ExtendI32U);
    let (params, body) = rb.finish();
    let id = types.len();
    types.ty().function(params, [I64]);
    let mut module = Module::new();
    module.section(&types).section(&imports);
    module.section(FunctionSection::new().function(id));
    module.section(MemorySection::new().memory(MemoryType {
        minimum: 1,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    }));
    module.section(
        ExportSection::new()
            .export("memory", ExportKind::Memory, 0)
            .export("probe", ExportKind::Func, id),
    );
    module.section(CodeSection::new().function(&body));
    module.section(&CustomSection {
        name: meta::ENV_META_V0_SECTION_NAME.into(),
        data: meta::XDR.as_slice().into(),
    });
    module.finish()
}
