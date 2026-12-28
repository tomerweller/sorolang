//! Additional strict runs with the whole production graph switched together.
//! The original fixed-child comparison is still required: switching children
//! can otherwise obscure a regression in the parent.
use super::*;
use Side::{Sdk, Soro, Upstream};
pub(crate) mod oz_upgrade;
mod peak;
mod sibling;

type Edge = (&'static str, &'static str);

fn edges(case: &str) -> &'static [Edge] {
    match case {
        "cross_contract/contract_b" => &[("contract_a.soro", "cross_contract/contract_a")],
        "workspace/contract_b" => &[("contract_a.soro", "workspace/contract_a")],
        "atomic_multiswap" => &[("../atomic_swap/sdk_swap.soro", "atomic_swap")],
        "deployer/deployer" => &[("contract.soro", "deployer/contract")],
        "increment_with_pause" => &[("../pause/pause.soro", "pause")],
        "privacy-pools/contract" => &[
            (
                "../groth16/bls12_381.soro",
                "groth16_verifier/contracts/bls12_381_verifier",
            ),
            ("../reference_token/reference_token.soro", "token"),
        ],
        "examples/fungible-governor/token" => {
            &[("governor.soro", "examples/fungible-governor/governor")]
        }
        "examples/fungible-governor-timelock/token" => &[
            (
                "governor_timelock.soro",
                "examples/fungible-governor-timelock/governor",
            ),
            (
                "../timelock_controller/timelock_controller.soro",
                "examples/timelock-controller",
            ),
        ],
        "examples/multisig-smart-account/factory" => &[
            (
                "multisig_account.soro",
                "examples/multisig-smart-account/account",
            ),
            (
                "account_factory.soro",
                "examples/multisig-smart-account/factory",
            ),
        ],
        "examples/confidential/factory" => &[
            (
                "compliant_token.soro",
                "examples/confidential/compliant-token",
            ),
            (
                "allowlist_policy.soro",
                "examples/confidential/allowlist-policy",
            ),
        ],
        "examples/confidential/compliant-token" => &[(
            "compliant_token.soro",
            "examples/confidential/compliant-token",
        )],
        "examples/upgradeable/upgrader" => &[
            ("upgradeable_v1.soro", "examples/upgradeable/v1"),
            ("upgradeable_v2.soro", "examples/upgradeable/v2"),
        ],
        _ => &[],
    }
}

struct Graph<'a> {
    root: &'a Implementations,
    dependencies: BTreeMap<&'static str, &'a Implementations>,
}

struct Trace {
    calls: Vec<Call>,
    mocks: BTreeMap<ContractId, Hash>,
}

// All three addresses must run the exact same module on a given side.
// Use the graph's checked executable roles for ordinary paired traces too.
pub(super) fn deep_auth(
    root: &Path,
    checks: &[Expr],
    modules: &Implementations,
) -> Result<(Vec<Call>, Vec<Call>)> {
    let graph = Graph {
        root: modules,
        dependencies: BTreeMap::new(),
    };
    assert_ne!(modules.hash(Soro), modules.hash(Sdk));
    let run = |side| -> Result<Vec<Call>> {
        let mut trace = graph.run(root, checks, side)?;
        if !trace.mocks.is_empty() {
            return Err("unexpected mock in deep authorization".into());
        }
        for call in &mut trace.calls {
            if graph.normalize(call, side, &trace.mocks)? != graph.root.case {
                return Err("unexpected executable in deep authorization".into());
            }
        }
        Ok(trace.calls)
    };
    Ok((run(Soro)?, run(Sdk)?))
}

impl Graph<'_> {
    fn modules(&self) -> impl Iterator<Item = &Implementations> {
        std::iter::once(self.root).chain(self.dependencies.values().copied())
    }

    fn needs_upstream(&self) -> bool {
        self.modules().any(|m| m.sdk != m.upstream)
    }

    // Resolve each nested frame against the compared ledger, not the role of
    // the enclosing operation. Migration runs after v1 installs v2.
    fn nested_role<'a>(
        &'a self,
        outer: &'a str,
        call: &Call,
        node: &Nested,
        mocks: &BTreeMap<ContractId, Hash>,
    ) -> Result<&'a str> {
        let (id, method) = &node.identity;
        let key = instance_key(id);
        let before = call.before.get(key.as_ref());
        let after = call.storage.get(key.as_ref());
        let entry = if outer == "examples/upgradeable/upgrader" && method.0.as_slice() == b"migrate"
        {
            after
        } else {
            before.or(after)
        };
        if let Some((ScVal::ContractInstance(instance), _)) = entry {
            if id == &call.id {
                return Ok(outer);
            }
            if mocks.contains_key(id) {
                return Ok("fixture-mock");
            }
            return match &instance.executable {
                ContractExecutable::Wasm(hash) => Ok(&self.role(hash, Soro)?.case),
                ContractExecutable::StellarAsset => Ok("stellar-asset"),
                _ => Err("unsupported nested executable".into()),
            };
        }
        // A rejected constructor has no instance on either side of the
        // rollback. Report the host frame without crediting a live target.
        if !call.success
            && node.depth == 1
            && method.0.as_slice() == b"__constructor"
            && matches!(
                (outer, call.name.as_str()),
                ("examples/multisig-smart-account/factory", "deploy")
                    | (
                        "examples/confidential/factory",
                        "deploy_token" | "deploy_allowlist"
                    )
                    | ("deployer/deployer", "deploy")
            )
        {
            return Ok("rolled-back-constructor");
        }
        Err(format!(
            "unresolved nested invocation ({}, {})",
            node.identity.0,
            node.identity.1.to_utf8_string_lossy()
        ))
    }

    fn run(&self, root: &Path, checks: &[Expr], side: Side) -> Result<Trace> {
        let bindings = self
            .dependencies
            .iter()
            .map(|(&path, modules)| (path, modules.bytes(side)))
            .collect();
        let mut t = Test::new(self.root.bytes(side), &self.root.soro.schema, root)?;
        t.paired_children = Some(&bindings);
        t.h.enable_debug().map_err(err)?;
        for check in checks {
            t.step(check)?;
        }
        t.verify_mocks()?;
        let mut mocks = BTreeMap::new();
        for id in t.mock_ids() {
            let hash = snapshot(&t.h, id, None, None)?
                .implementation
                .ok_or("missing mock")?;
            mocks.insert(id.clone(), hash);
        }
        Ok(Trace {
            calls: t.calls,
            mocks,
        })
    }

    fn role(&self, hash: &Hash, side: Side) -> Result<&Implementations> {
        self.modules()
            .find(|m| m.hash(side) == hash)
            .ok_or_else(|| format!("unregistered executable {hash}"))
    }

    fn fields(&self) -> &'static [(&'static str, &'static str)] {
        match self.root.case.as_str() {
            "examples/multisig-smart-account/factory" => {
                &[("AccountWasmHash", "multisig_account.soro")]
            }
            "examples/confidential/factory" => &[
                ("TokenWasmHash", "compliant_token.soro"),
                ("AllowlistWasmHash", "allowlist_policy.soro"),
            ],
            _ => &[],
        }
    }

    fn pair_hash(&self, hash: &mut Hash, side: Side) -> Result<()> {
        *hash = self.role(hash, side)?.hash(Soro).clone();
        Ok(())
    }

    fn pair_value(&self, value: &mut ScVal, source: &str, side: Side) -> Result<()> {
        let modules = self.dependencies[source];
        let ScVal::Bytes(bytes) = value else {
            return Err("missing role hash".into());
        };
        if bytes.0.as_slice() == modules.hash(side).0 {
            *bytes = ScBytes(modules.hash(Soro).0.to_vec().try_into().map_err(err)?);
        } else if [Soro, Sdk, Upstream]
            .iter()
            .any(|&s| bytes.0.as_slice() == modules.hash(s).0)
        {
            return Err("hash from the wrong implementation".into());
        }
        // Literal hashes supplied by the fixture must compare byte for byte.
        Ok(())
    }

    fn normalize(
        &self,
        call: &mut Call,
        side: Side,
        mocks: &BTreeMap<ContractId, Hash>,
    ) -> Result<String> {
        let role = match &call.implementation {
            Some(hash) => self.role(hash, side)?.case.clone(),
            None => {
                if !matches!(call.before.get(instance_key(&call.id).as_ref()),
                    Some((ScVal::ContractInstance(i), _)) if i.executable == ContractExecutable::StellarAsset)
                {
                    return Err(format!("unidentified target {}", call.name));
                }
                "stellar-asset".into()
            }
        };
        for code in [&mut call.before_code, &mut call.code] {
            for (key, ttl) in std::mem::take(code) {
                let mut key = key.ok_or("missing physical code key")?;
                if !mocks.values().any(|mock| mock == &key) {
                    self.pair_hash(&mut key, side)?;
                }
                if code.insert(Some(key), ttl).is_some() {
                    return Err("ambiguous code role".into());
                }
            }
        }
        for storage in [&mut call.before, &mut call.storage] {
            for (key, (value, _)) in storage.iter_mut() {
                let ScVal::ContractInstance(instance) = value else {
                    continue;
                };
                let ContractExecutable::Wasm(hash) = &mut instance.executable else {
                    continue;
                };
                if mocks
                    .iter()
                    .any(|(id, mock)| *key == *instance_key(id) && mock == hash)
                {
                    continue;
                }
                let owner = if *key == *instance_key(&call.id) {
                    if hash.0 != [0; 32] {
                        return Err("unmasked target".into());
                    }
                    &role
                } else {
                    let modules = self.role(hash, side)?;
                    *hash = modules.hash(Soro).clone();
                    &modules.case
                };
                if owner == &self.root.case
                    && let Some(map) = &mut instance.storage
                {
                    let mut items = map.to_vec();
                    for entry in &mut items {
                        for &(field, source) in self.fields() {
                            if entry.key == vector(vec![symbol(field)?])? {
                                self.pair_value(&mut entry.val, source, side)?;
                            }
                        }
                    }
                    *map = items.try_into().map_err(err)?;
                }
            }
        }
        if role == self.root.case {
            match call.name.as_str() {
                "__constructor" if call.deployment => {
                    for (arg, &(_, source)) in call.args.iter_mut().zip(self.fields()) {
                        self.pair_value(arg, source, side)?;
                    }
                }
                "pinned_account_wasm_hash" => {
                    self.pair_value(&mut call.outcome, "multisig_account.soro", side)?
                }
                "deploy" if role == "deployer/deployer" => {
                    self.pair_value(&mut call.args[0], "contract.soro", side)?
                }
                "upgrade_and_migrate" => {
                    self.pair_value(&mut call.args[2], "upgradeable_v2.soro", side)?
                }
                _ => {}
            }
        }
        let upgrade_target =
            if role == "examples/upgradeable/upgrader" && call.name == "upgrade_and_migrate" {
                let Some(ScVal::Address(ScAddress::Contract(child))) = call.args.first() else {
                    return Err("missing upgrade target".into());
                };
                let key = instance_key(child);
                for (storage, path) in [
                    (&call.before, "upgradeable_v1.soro"),
                    (&call.storage, "upgradeable_v2.soro"),
                ] {
                    let modules = self.dependencies[path];
                    if !matches!(storage.get(key.as_ref()),Some((ScVal::ContractInstance(i),_))
                    if i.executable == ContractExecutable::Wasm(modules.hash(Soro).clone()))
                    {
                        return Err(format!("wrong upgrade implementation for {path}"));
                    }
                }
                Some(child)
            } else {
                None
            };
        if let Some(child) = upgrade_target {
            let identity = (child.clone(), ScSymbol::try_from("upgrade").map_err(err)?);
            for node in &mut call.nested {
                if node.identity == identity && node.caller.as_ref() == Some(&call.id) {
                    let ScVal::Vec(Some(values)) = &mut node.data else {
                        return Err("missing nested upgrade arguments".into());
                    };
                    let mut args = values.to_vec();
                    self.pair_value(&mut args[0], "upgradeable_v2.soro", side)?;
                    *values = ScVec(args.try_into().map_err(err)?);
                }
            }
        }
        for (_, inv) in &mut call.auth {
            self.auth(inv, side, &call.id, upgrade_target)?;
        }
        Ok(role)
    }

    fn auth(
        &self,
        inv: &mut SorobanAuthorizedInvocation,
        side: Side,
        id: &ContractId,
        upgrade_target: Option<&ContractId>,
    ) -> Result<()> {
        match &mut inv.function {
            SorobanAuthorizedFunction::ContractFn(f)
                if upgrade_target.is_some_and(|child| {
                    f.contract_address == ScAddress::Contract(child.clone())
                }) && f.function_name.0.as_slice() == b"upgrade" =>
            {
                let mut args = f.args.to_vec();
                self.pair_value(&mut args[0], "upgradeable_v2.soro", side)?;
                f.args = args.try_into().map_err(err)?;
            }
            SorobanAuthorizedFunction::ContractFn(f)
                if f.contract_address == ScAddress::Contract(id.clone()) =>
            {
                let mut args = f.args.to_vec();
                match (self.root.case.as_str(), f.function_name.0.as_slice()) {
                    ("deployer/deployer", b"deploy") => {
                        self.pair_value(&mut args[0], "contract.soro", side)?
                    }
                    ("examples/upgradeable/upgrader", b"upgrade_and_migrate") => {
                        self.pair_value(&mut args[2], "upgradeable_v2.soro", side)?
                    }
                    _ => {}
                }
                f.args = args.try_into().map_err(err)?;
            }
            SorobanAuthorizedFunction::CreateContractV2HostFn(c) => {
                if let ContractExecutable::Wasm(hash) = &mut c.executable
                    && hash.0 != [0; 32]
                {
                    self.pair_hash(hash, side)?;
                }
            }
            _ => {}
        }
        let mut nested = inv.sub_invocations.to_vec();
        for child in &mut nested {
            self.auth(child, side, id, upgrade_target)?;
        }
        inv.sub_invocations = nested.try_into().map_err(err)?;
        Ok(())
    }
}

fn higher(a: &[i64; 16], b: &[i64; 16]) -> bool {
    a.iter().zip(b).any(|(v, limit)| v > limit)
}

#[test]
fn graph_shadow_failure_is_not_a_contract_failure() {
    let root = Path::new(".");
    let contract =
        syntax::parse("contract Graph { pub fn ping() -> u32 { return 1 } }", root).unwrap();
    let p = compile_contract(contract).unwrap();
    let bindings = BTreeMap::new();
    for mode in [CallMode::Normal, CallMode::Try, CallMode::ExpectFail] {
        let mut t = Test::new(&p.wasm, &p.schema, root).unwrap();
        t.paired_children = Some(&bindings);
        t.h.enable_debug().unwrap();
        let id = t.current.clone();
        t.invoke(&id, None, &[], CallMode::Normal).unwrap();
        t.h.set_shadow_budget_limits(100_000_000, 1).unwrap();
        let error = t.invoke(&id, Some("ping"), &[], mode).unwrap_err();
        assert!(error.contains("shadow_memory=true"), "{error}");
        assert_eq!(t.calls.len(), 1);
    }
}

#[test]
fn incomplete_frame_identity_is_not_a_call() {
    let tag = symbol("fn_call").unwrap();
    let id = ScVal::Bytes(ScBytes(vec![0; 32].try_into().unwrap()));
    let empty = ScVal::Symbol(ScSymbol::default());
    assert!(frame_identity(&[tag.clone(), id.clone(), empty]).is_err());
    assert!(frame_identity(&[tag.clone(), id.clone()]).is_err());
    let method = symbol("transfer").unwrap();
    assert!(frame_identity(&[tag.clone(), ScVal::Void, method.clone()]).is_err());
    // An all-zero contract ID alone does not establish a missing identity.
    assert!(frame_identity(&[tag, id, method]).is_ok());
}

#[test]
fn graph_rejects_wrong_implementations_and_unknown_nested_targets() {
    let root = repo_path("examples/soroban-examples/cross_contract");
    let modules = |file: &str, case: &str, original| {
        let src = std::fs::read_to_string(root.join(file)).unwrap();
        let contract = syntax::parse(&src, &root).unwrap();
        let program = compile_contract(contract).unwrap();
        // No reference is executed by this Soro-side negative control.
        Implementations::new(case, program, vec![1], vec![original])
    };
    let parent = modules("contract_b.soro", "b", 1);
    let child = modules("contract_a.soro", "a", 2);
    let graph = Graph {
        root: &parent,
        dependencies: BTreeMap::from([("contract_a.soro", &child)]),
    };
    assert_eq!(parent.sdk, parent.upstream);
    assert!(graph.needs_upstream(), "only the child was rebuilt");
    let suite = read_suite(&root.join("contract_b.soro"))
        .unwrap()
        .parse(&root)
        .unwrap();
    let mut trace = graph.run(&root, &suite.tests[0].checks, Soro).unwrap();
    let call = trace.calls.last_mut().unwrap();
    let active = call.implementation.clone();
    call.implementation = Some(parent.hash(Sdk).clone());
    assert!(graph.normalize(call, Soro, &trace.mocks).is_err());
    call.implementation = active;
    let role = graph.normalize(call, Soro, &trace.mocks).unwrap();
    assert_eq!(role, "b");
    let nested = &call.nested[0];
    assert_eq!(nested.outcome, ScVal::U32(12));
    let mut other = graph.run(&root, &suite.tests[0].checks, Soro).unwrap();
    let frame = &mut other.calls.last_mut().unwrap().nested[0];
    frame.counters[0] += 1;
    assert_eq!(nested.invocation(), frame.invocation());
    frame.outcome = ScVal::U32(13);
    assert_ne!(nested.invocation(), frame.invocation());
    assert_eq!(
        graph
            .nested_role(&role, call, nested, &trace.mocks)
            .unwrap(),
        "a"
    );
    let mut changed = nested.counters;
    changed[1] += 1;
    changed[0] -= 1;
    assert!(higher(&changed, &nested.counters));
    let unknown = Nested {
        depth: 1,
        identity: (ContractId(Hash([99; 32])), nested.identity.1.clone()),
        caller: None,
        data: ScVal::Void,
        outcome: ScVal::Void,
        rolled_back: false,
        counters: changed,
    };
    assert!(
        graph
            .nested_role(&role, call, &unknown, &trace.mocks)
            .is_err()
    );
    let hash = |bytes: [u8; 32]| ScVal::Bytes(ScBytes(bytes.to_vec().try_into().unwrap()));
    let mut literal = hash([4; 32]);
    graph
        .pair_value(&mut literal, "contract_a.soro", Sdk)
        .unwrap();
    assert_eq!(literal, hash([4; 32]));
    for side in [Soro, Sdk, Upstream] {
        let mut value = hash(Sha256::digest(child.bytes(side)).into());
        for other in [Soro, Sdk, Upstream] {
            let result = graph.pair_value(&mut value.clone(), "contract_a.soro", other);
            assert_eq!(result.is_ok(), child.hash(side) == child.hash(other));
        }
        graph
            .pair_value(&mut value, "contract_a.soro", side)
            .unwrap();
        assert_eq!(value, hash(child.hash(Soro).0));
    }
}

// These identities come from an independent SDK run. Comparing two traces
// alone would miss calls accidentally dropped or reordered on both sides.
type Inventory = BTreeMap<&'static str, &'static str>;

fn inventory(suite: &str, filter: &str) -> Inventory {
    let mut expected = BTreeMap::new();
    for row in include_str!("../../../conformance/graph-calls.txt")
        .lines()
        .skip(1)
    {
        let (group, row) = row.split_once('\t').unwrap();
        assert!(matches!(group, "graph" | "sibling"));
        let (label, identity) = row.split_once('\t').unwrap();
        let (case, _) = label.split_once("::").unwrap();
        if group == suite && case.contains(filter) {
            assert!(
                expected.insert(label, identity).is_none(),
                "duplicate {label}"
            );
        }
    }
    assert!(!expected.is_empty(), "no {suite} cases for {filter:?}");
    expected
}

#[derive(Default)]
struct Coverage {
    wasm: usize,
    host: usize,
    nested: usize,
    sdk: Vec<u8>,
}

impl Coverage {
    fn record(&mut self, role: &str, call: &Call, children: &[&str]) {
        let i = self.wasm + self.host;
        if role == "stellar-asset" {
            self.host += 1;
        } else {
            self.wasm += 1;
        }
        self.line((
            i,
            role,
            call.deployment,
            call.id.to_string(),
            &call.name,
            &call.inputs.args,
            call.success,
            xdr(&call.outcome),
        ));
        assert_eq!(call.nested.len(), children.len(), "nested role count");
        for (j, (node, child)) in call.nested.iter().zip(children).enumerate() {
            self.line((
                i,
                j,
                child,
                node.depth,
                node.caller.as_ref().map(ToString::to_string),
                node.identity.0.to_string(),
                node.identity.1.to_utf8_string_lossy(),
                xdr(&node.data),
                node.rolled_back,
            ));
        }
        self.nested += children.len();
    }

    fn line(&mut self, row: impl serde::Serialize) {
        serde_json::to_writer(&mut self.sdk, &row).unwrap();
        self.sdk.push(b'\n');
    }

    fn identity(&self) -> String {
        format!(
            "{}\t{}\t{}\t{}",
            self.wasm,
            self.host,
            self.nested,
            abi::sha256(&self.sdk)
        )
    }
}

fn compare_case(
    case: &str,
    path: &Path,
    expected: &mut Inventory,
    gaps: &mut Vec<String>,
) -> usize {
    fn has_child(expr: &mut Expr) -> bool {
        matches!(
            &expr.kind,
            syntax::ExprKind::NamespacedCall {
                ns: syntax::Namespace::Env,
                name,
                ..
            } if matches!(name.as_str(), helper::deploy | helper::wasm_hash)
        ) || expr.children_mut().into_iter().any(has_child)
    }
    let root = path.parent().unwrap();
    let suite = read_suite(path).unwrap().parse(root).unwrap();
    // A factory can deploy another instance of itself. Compile each
    // source once and keep the same bindings for all three runs.
    let mut modules = BTreeMap::from([(case, Implementations::load(case, path, gaps))]);
    for &(file, child) in edges(case) {
        modules
            .entry(child)
            .or_insert_with(|| Implementations::load(child, &root.join(file), gaps));
    }
    for module in modules.values() {
        module.report();
    }
    let graph = Graph {
        root: &modules[case],
        dependencies: edges(case)
            .iter()
            .map(|&(file, child)| (file, &modules[child]))
            .collect(),
    };
    let prefix = format!("{case}::");
    let mut total = 0;
    for mut test in suite.tests {
        if !test.label().starts_with(&prefix)
            || test.fixture.is_some()
            || !test.params.is_empty()
            || !test.checks.iter_mut().any(has_child)
        {
            continue;
        }
        independently(test.label(), gaps, |gaps| {
            let run = |side| {
                graph
                    .run(root, &test.checks, side)
                    .unwrap_or_else(|e| panic!("{side:?}: {e}"))
            };
            total += compare_graph(&graph, &test, run, expected, gaps);
        });
    }
    assert!(total > 0, "{case}: no measured calls");
    total
}

#[test]
#[ignore = "requires pinned Stellar and OZ references"]
fn paired_child_roles() {
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let mut expected = inventory("graph", &filter);
    let mut gaps = vec![];
    let mut total = 0;
    for suite in ["stellar", "oz"] {
        let inventory =
            std::fs::read_to_string(repo_path(format!("conformance/{suite}-tests.txt"))).unwrap();
        for line in inventory.lines() {
            let mut fields = line.split('\t');
            let case = fields.next().unwrap_or_default();
            // Deep authorization deploys two additional instances of the root WASM.
            if (edges(case).is_empty() && case != "deep_contract_auth") || !case.contains(&filter) {
                continue;
            }
            independently(case, &mut gaps, |gaps| {
                let path = repo_path("examples").join(fields.next().unwrap());
                total += compare_case(case, &path, &mut expected, gaps);
            });
        }
    }
    println!("Measured {total} graph calls");
    gaps.extend(
        expected
            .keys()
            .map(|label| format!("missing graph scenario: {label}")),
    );
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

fn check_nested(name: &str, i: usize, x: &Call, y: &Call) {
    assert_eq!(x.nested.len(), y.nested.len(), "{name} #{i} nested count");
    for (j, (l, r)) in x.nested.iter().zip(&y.nested).enumerate() {
        assert_eq!(l.invocation(), r.invocation(), "{name} #{i}.{j}");
    }
}

fn compare_graph(
    graph: &Graph<'_>,
    test: &syntax::TestCase,
    run: impl Fn(Side) -> Trace,
    expected: &mut Inventory,
    gaps: &mut Vec<String>,
) -> usize {
    let name = &test.name;
    let pin = expected
        .remove(test.label())
        .expect("unexpected or duplicate graph scenario");
    let mut a = run(Soro);
    let mut b = run(Sdk);
    let mut original = graph.needs_upstream().then(|| run(Upstream));
    let mut coverage = Coverage::default();
    for trace in std::iter::once(&a).chain(&original) {
        assert_eq!(trace.mocks, b.mocks, "{name}");
        assert_eq!(trace.calls.len(), b.calls.len(), "{name}");
    }
    for (i, (x, y)) in a.calls.iter_mut().zip(&mut b.calls).enumerate() {
        let role = graph
            .normalize(x, Soro, &a.mocks)
            .unwrap_or_else(|e| panic!("{name} #{i}: {e}"));
        let children = x
            .nested
            .iter()
            .map(|n| graph.nested_role(&role, x, n, &a.mocks).unwrap())
            .collect::<Vec<_>>();
        // Preserve SDK inputs and results before normalization pairs executable hashes.
        coverage.record(&role, y, &children);
        assert_eq!(
            graph.normalize(y, Sdk, &b.mocks).unwrap(),
            role,
            "{name} #{i}"
        );
        if let Some(trace) = &mut original {
            let z = &mut trace.calls[i];
            assert_eq!(
                graph.normalize(z, Upstream, &trace.mocks).unwrap(),
                role,
                "{name} #{i}"
            );
            assert_effects(&role, name, i, z, y);
            check_nested(name, i, z, y);
        }
        assert_effects(&role, name, i, x, y);
        check_nested(name, i, x, y);
        for (j, (l, r)) in x.nested.iter().zip(&y.nested).enumerate() {
            let child = children[j];
            let left = l.data.to_xdr(Limits::none()).unwrap();
            let row = format!(
                "NESTED {child} {name} #{i}.{j} depth={} ({}, {}) args={} outcome={} rolled_back={} {:?} {:?}",
                l.depth,
                l.identity.0,
                l.identity.1.to_utf8_string_lossy(),
                abi::sha256(&left),
                abi::sha256(&l.outcome.to_xdr(Limits::none()).unwrap()),
                l.rolled_back,
                l.counters,
                r.counters
            );
            println!("{row}");
            if higher(&l.counters, &r.counters) {
                gaps.push(row);
            }
        }
        let host = role == "stellar-asset";
        if !host {
            assert_ne!(
                x.implementation, y.implementation,
                "{name} #{i}: not a distinct role"
            );
        }
        let kind = if host { "HOST" } else { "CHILD" };
        let a = costs(x.resources.as_ref().expect("unmetered graph call"));
        let b = costs(y.resources.as_ref().expect("unmetered graph call"));
        let row = format!(
            "{kind} {role} {name} #{i} {} {} {} {a:?} {b:?}",
            x.name, a[0], b[0]
        );
        println!("{row}");
        if higher(&a, &b) {
            gaps.push(row);
        }
    }
    assert_eq!(
        coverage.identity(),
        pin,
        "changed graph observations for {name}"
    );
    coverage.wasm
}
