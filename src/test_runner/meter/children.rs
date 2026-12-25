//! Additional strict runs with the whole production graph switched together.
//! The original fixed-child comparison is still required: switching children
//! can otherwise obscure a regression in the parent.
use super::*;
pub(super) mod oz_upgrade;
mod peak;
mod sibling;

pub(in crate::test_runner) struct Nested {
    depth: usize,
    identity: (ContractId, ScSymbol),
    caller: Option<ContractId>,
    data: ScVal,
    failed: bool,
    counters: [i64; 16],
}

// A failed call need not emit fn_return. Match every meter frame against
// its entry instead, including attempted calls that were rolled back.
fn frame_identity(topics: &[ScVal]) -> Result<(ContractId, ScSymbol)> {
    let [_, ScVal::Bytes(bytes), ScVal::Symbol(method)] = topics else {
        return Err("malformed fn_call identity".into());
    };
    if method.0.is_empty() {
        return Err("missing fn_call method".into());
    }
    let hash = bytes.0.as_slice().try_into().map_err(err)?;
    Ok((ContractId(Hash(hash)), method.clone()))
}

pub(in crate::test_runner) fn nested(host: &Host) -> Result<Vec<Nested>> {
    nested_observed(host, |_, _| {})
}

fn nested_observed(
    host: &Host,
    mut observe: impl FnMut(&ContractEvent, bool),
) -> Result<Vec<Nested>> {
    let tree = host
        .get_detailed_last_invocation_resources()
        .ok_or("missing graph meter")?;
    let mut pending = vec![(0, &tree)];
    let mut result = vec![];
    let tag = symbol("fn_call")?;
    let mut entries = vec![];
    for e in host.get_diagnostic_events().map_err(err)?.0 {
        observe(&e.event, e.failed_call);
        let ContractEventBody::V0(body) = e.event.body;
        if body.topics.first() == Some(&tag) {
            let identity = frame_identity(body.topics.as_slice())?;
            entries.push((identity, e.event.contract_id, body.data, e.failed_call));
        }
    }
    let mut events = entries.into_iter().peekable();
    // Like the account probe, obtain the private meter enum on an isolated
    // empty ledger. Neither diagnostic text nor method names identify a role.
    let expected = |(id, method): &(ContractId, ScSymbol)| {
        let h = fresh()?;
        h.enable_debug().map_err(err)?;
        let name = method.to_utf8_string_lossy();
        let _ = h.call(
            object(&h, id)?,
            Symbol::try_from_val(&h, &name.as_str()).map_err(err)?,
            values(&h, &[])?,
        );
        h.get_detailed_last_invocation_resources()
            .ok_or_else(|| String::from("missing meter identity"))
    };
    if let Some((id, _, _, _)) = events.peek()
        && expected(id)?.invocation == tree.invocation
    {
        events.next();
    }
    let mut parents = vec![];
    while let Some((depth, node)) = pending.pop() {
        pending.extend(
            node.sub_call_resources
                .iter()
                .rev()
                .map(|child| (depth + 1, child)),
        );
        if depth == 0 {
            continue;
        }
        let r = &node.resources;
        let index = result.len();
        if r.instructions <= 0 {
            return Err(format!(
                "incomplete nested meter #{index}: {:?}",
                node.invocation
            ));
        }
        // The fee estimate uses the host's conversion. Retain signed raw
        // deltas (a subcall can shrink an earlier write) for the cost gates.
        let mut counters = costs(&r.clone().into());
        counters[2..8].copy_from_slice(&[
            r.disk_read_entries.into(),
            r.memory_read_entries.into(),
            r.write_entries.into(),
            r.disk_read_bytes.into(),
            r.write_bytes.into(),
            r.contract_events_size_bytes.into(),
        ]);
        counters[9] = r.persistent_entry_rent_bumps.into();
        counters[11] = r.temporary_entry_rent_bumps.into();
        let (identity, caller, data, failed) = events
            .next()
            .ok_or_else(|| format!("missing fn_call for nested #{index}: {:?}", node.invocation))?;
        parents.truncate(depth - 1);
        if depth > 1 && caller.as_ref() != parents.last() {
            return Err(format!("wrong or missing caller for nested #{index}"));
        }
        parents.push(identity.0.clone());
        if expected(&identity)?.invocation != node.invocation {
            return Err(format!(
                "fn_call and meter disagree for nested #{index}: {:?}",
                node.invocation
            ));
        }
        result.push(Nested {
            depth,
            identity,
            caller,
            data,
            failed,
            counters,
        });
    }
    if events.next().is_some() {
        return Err("unmetered nested fn_call".into());
    }
    Ok(result)
}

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

struct Pair {
    case: String,
    program: Program,
    sdk: Vec<u8>,
    left: Hash,
    right: Hash,
    protocol: u32,
}

impl Pair {
    fn load(case: &str, path: &Path, gaps: &mut Vec<String>) -> Result<Self> {
        Self::load_as(case, case, path, gaps)
    }

    fn load_as(case: &str, role: &str, path: &Path, gaps: &mut Vec<String>) -> Result<Self> {
        let sdk = std::fs::read(format!("target/reference/matched/{case}/reference.wasm"))
            .map_err(err)?;
        let protocol = wasm_protocol(&sdk)?;
        let src = std::fs::read_to_string(path).map_err(err)?;
        let root = path.parent().unwrap();
        let program = syntax::parse_suite(&src, root)
            .and_then(|(contract, _)| compile_contract(contract, protocol))
            .map_err(|(at, msg)| crate::format_error(&src, at, msg))?;
        let left = Hash(Sha256::digest(&program.wasm).into());
        let right = Hash(Sha256::digest(&sdk).into());
        if left == right || wasm_protocol(&program.wasm)? != protocol {
            return Err(format!("invalid implementation pair: {case}"));
        }
        println!("ROLE {role} protocol={protocol} {left} {right}");
        if let Err(e) = abi::check(case, &program, &sdk, &abi::sha256(&sdk), root, protocol) {
            gaps.push(format!("{role}: {e}"));
        }
        Ok(Self {
            case: role.into(),
            program,
            sdk,
            left,
            right,
            protocol,
        })
    }

    fn bytes(&self, sdk: bool) -> &[u8] {
        if sdk { &self.sdk } else { &self.program.wasm }
    }
}

struct Graph {
    root: Pair,
    dependencies: BTreeMap<&'static str, Pair>,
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
    soro: &[u8],
    sdk: &[u8],
) -> Result<(Vec<Call>, Vec<Call>)> {
    let mut gaps = vec![];
    let graph = Graph {
        root: Pair::load(
            "deep_contract_auth",
            &root.join("deep_contract_auth.soro"),
            &mut gaps,
        )?,
        dependencies: BTreeMap::new(),
    };
    if graph.root.bytes(false) != soro || graph.root.bytes(true) != sdk {
        return Err("deep authorization graph differs from paired modules".into());
    }
    if !gaps.is_empty() {
        return Err(gaps.join("\n"));
    }
    let run = |reference| -> Result<Vec<Call>> {
        let mut trace = graph.run(root, checks, reference)?;
        if !trace.mocks.is_empty() {
            return Err("unexpected mock in deep authorization".into());
        }
        for call in &mut trace.calls {
            if graph.normalize(call, reference, &trace.mocks)? != graph.root.case {
                return Err("unexpected executable in deep authorization".into());
            }
        }
        Ok(trace.calls)
    };
    Ok((run(false)?, run(true)?))
}

impl Graph {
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
                ContractExecutable::Wasm(hash) => Ok(&self.role(hash, false)?.case),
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
        Err(format!("unresolved nested invocation {:?}", node.identity))
    }

    fn run(&self, root: &Path, checks: &[Expr], sdk: bool) -> Result<Trace> {
        let bindings = self
            .dependencies
            .iter()
            .map(|(&path, pair)| (path, pair.bytes(sdk)))
            .collect();
        let mut t = Test::new(
            self.root.bytes(sdk),
            &self.root.program.schema,
            root,
            self.root.protocol,
        )?;
        t.paired_children = Some(&bindings);
        t.h.enable_debug().map_err(err)?;
        for check in checks {
            t.step(check)?;
        }
        t.verify_mocks()?;
        let mut mocks = BTreeMap::new();
        for id in t.mocks.keys() {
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

    fn role(&self, hash: &Hash, sdk: bool) -> Result<&Pair> {
        std::iter::once(&self.root)
            .chain(self.dependencies.values())
            .find(|p| if sdk { &p.right } else { &p.left } == hash)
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

    fn pair_hash(&self, hash: &mut Hash, sdk: bool) -> Result<()> {
        *hash = self.role(hash, sdk)?.left.clone();
        Ok(())
    }

    fn pair_value(&self, value: &mut ScVal, source: &str, sdk: bool) -> Result<()> {
        let pair = &self.dependencies[source];
        let expected = if sdk { &pair.right } else { &pair.left };
        let ScVal::Bytes(bytes) = value else {
            return Err("missing role hash".into());
        };
        if bytes.0.as_slice() == expected.0 {
            *bytes = ScBytes(pair.left.0.to_vec().try_into().map_err(err)?);
        } else if bytes.0.as_slice() == pair.left.0 || bytes.0.as_slice() == pair.right.0 {
            return Err("hash from the wrong implementation".into());
        }
        // Literal hashes supplied by the fixture must compare byte for byte.
        Ok(())
    }

    fn normalize(
        &self,
        call: &mut Call,
        sdk: bool,
        mocks: &BTreeMap<ContractId, Hash>,
    ) -> Result<String> {
        let role = match &call.implementation {
            Some(hash) => self.role(hash, sdk)?.case.clone(),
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
                    self.pair_hash(&mut key, sdk)?;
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
                    let pair = self.role(hash, sdk)?;
                    *hash = pair.left.clone();
                    &pair.case
                };
                if owner == &self.root.case
                    && let Some(map) = &mut instance.storage
                {
                    let mut items = map.to_vec();
                    for entry in &mut items {
                        for &(field, source) in self.fields() {
                            if entry.key == vector(vec![symbol(field)?])? {
                                self.pair_value(&mut entry.val, source, sdk)?;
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
                        self.pair_value(arg, source, sdk)?;
                    }
                }
                "pinned_account_wasm_hash" => {
                    self.pair_value(&mut call.outcome, "multisig_account.soro", sdk)?
                }
                "deploy" if role == "deployer/deployer" => {
                    self.pair_value(&mut call.args[0], "contract.soro", sdk)?
                }
                "upgrade_and_migrate" => {
                    self.pair_value(&mut call.args[2], "upgradeable_v2.soro", sdk)?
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
                    let pair = &self.dependencies[path];
                    if !matches!(storage.get(key.as_ref()),Some((ScVal::ContractInstance(i),_))
                    if i.executable == ContractExecutable::Wasm(pair.left.clone()))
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
                    self.pair_value(&mut args[0], "upgradeable_v2.soro", sdk)?;
                    *values = ScVec(args.try_into().map_err(err)?);
                }
            }
        }
        for (_, inv) in &mut call.auth {
            self.auth(inv, sdk, &call.id, upgrade_target)?;
        }
        Ok(role)
    }

    fn auth(
        &self,
        inv: &mut SorobanAuthorizedInvocation,
        sdk: bool,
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
                self.pair_value(&mut args[0], "upgradeable_v2.soro", sdk)?;
                f.args = args.try_into().map_err(err)?;
            }
            SorobanAuthorizedFunction::ContractFn(f)
                if f.contract_address == ScAddress::Contract(id.clone()) =>
            {
                let mut args = f.args.to_vec();
                match (self.root.case.as_str(), f.function_name.0.as_slice()) {
                    ("deployer/deployer", b"deploy") => {
                        self.pair_value(&mut args[0], "contract.soro", sdk)?
                    }
                    ("examples/upgradeable/upgrader", b"upgrade_and_migrate") => {
                        self.pair_value(&mut args[2], "upgradeable_v2.soro", sdk)?
                    }
                    _ => {}
                }
                f.args = args.try_into().map_err(err)?;
            }
            SorobanAuthorizedFunction::CreateContractV2HostFn(c) => {
                if let ContractExecutable::Wasm(hash) = &mut c.executable
                    && hash.0 != [0; 32]
                {
                    self.pair_hash(hash, sdk)?;
                }
            }
            _ => {}
        }
        let mut nested = inv.sub_invocations.to_vec();
        for child in &mut nested {
            self.auth(child, sdk, id, upgrade_target)?;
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
    let (contract, _) =
        syntax::parse_suite("contract Graph { pub fn ping() -> u32 { return 1 } }", root).unwrap();
    let p = compile_contract(contract, 30).unwrap();
    let bindings = BTreeMap::new();
    for mode in [CallMode::Normal, CallMode::Try, CallMode::ExpectFail] {
        let mut t = Test::new(&p.wasm, &p.schema, root, 30).unwrap();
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
    let root = Path::new("examples/soroban-examples/cross_contract");
    let pair = |file: &str, case: &str| {
        let src = std::fs::read_to_string(root.join(file)).unwrap();
        let (contract, _) = syntax::parse_suite(&src, root).unwrap();
        let program = compile_contract(contract, 30).unwrap();
        let left = Hash(Sha256::digest(&program.wasm).into());
        Pair {
            case: case.into(),
            program,
            left,
            // No reference is executed by this Soro-side negative control.
            sdk: vec![],
            right: Hash([7; 32]),
            protocol: 30,
        }
    };
    let graph = Graph {
        root: pair("contract_b.soro", "b"),
        dependencies: BTreeMap::from([("contract_a.soro", pair("contract_a.soro", "a"))]),
    };
    let (src, _) = suite_source(&root.join("contract_b.soro")).unwrap();
    let (contract, _) = syntax::parse_suite(&src, root).unwrap();
    let mut trace = graph.run(root, &contract.tests[0].checks, false).unwrap();
    let call = trace.calls.last_mut().unwrap();
    let active = call.implementation.clone();
    call.implementation = Some(graph.root.right.clone());
    assert!(graph.normalize(call, false, &trace.mocks).is_err());
    call.implementation = active;
    let role = graph.normalize(call, false, &trace.mocks).unwrap();
    assert_eq!(role, "b");
    let nested = &call.nested[0];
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
        failed: false,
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
        .pair_value(&mut literal, "contract_a.soro", true)
        .unwrap();
    assert_eq!(literal, hash([4; 32]));
    let mut wrong = hash(graph.dependencies["contract_a.soro"].left.0);
    assert!(
        graph
            .pair_value(&mut wrong, "contract_a.soro", true)
            .is_err()
    );
}

#[test]
#[ignore = "requires pinned Stellar and OZ references"]
fn paired_child_roles() {
    fn has_child(expr: &Expr) -> bool {
        matches!(expr.op.as_str(), helper::deploy | helper::wasm_hash)
            || expr.args.iter().any(has_child)
    }
    let filter = std::env::var("SORO_METER_CASE").unwrap_or_default();
    let mut gaps = vec![];
    let mut total = 0;
    for suite in ["stellar", "oz"] {
        let inventory = std::fs::read_to_string(format!("conformance/{suite}-tests.txt")).unwrap();
        for line in inventory.lines() {
            let mut fields = line.split('\t');
            let case = fields.next().unwrap_or_default();
            // Deep authorization deploys two additional instances of the root WASM.
            if (edges(case).is_empty() && case != "deep_contract_auth") || !case.contains(&filter) {
                continue;
            }
            let path = Path::new("examples").join(fields.next().unwrap());
            let root = path.parent().unwrap();
            let (src, _) = suite_source(&path).unwrap();
            let (contract, _) = syntax::parse_suite(&src, root).unwrap();
            let graph = Graph {
                root: Pair::load(case, &path, &mut gaps).unwrap(),
                dependencies: edges(case)
                    .iter()
                    .map(|&(file, child)| {
                        (
                            file,
                            Pair::load(child, &root.join(file), &mut gaps).unwrap(),
                        )
                    })
                    .collect(),
            };
            let start = total;
            for test in contract.tests {
                let name = &test.name;
                if !name.trim_matches('"').starts_with(&format!("{case}::"))
                    || test.fixture.is_some()
                    || !test.params.is_empty()
                    || !test.checks.iter().any(has_child)
                {
                    continue;
                }
                let a = graph
                    .run(root, &test.checks, false)
                    .unwrap_or_else(|e| panic!("{name} Soro: {e}"));
                let b = graph
                    .run(root, &test.checks, true)
                    .unwrap_or_else(|e| panic!("{name} SDK: {e}"));
                total += compare_graph(&graph, name, a, b, &mut gaps);
            }
            assert!(total > start, "{case}: no measured calls");
        }
    }
    println!("Measured {total} graph calls");
    assert!(total > 0);
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}

fn compare_graph(
    graph: &Graph,
    name: &str,
    mut a: Trace,
    mut b: Trace,
    gaps: &mut Vec<String>,
) -> usize {
    let mut total = 0;
    assert_eq!(a.mocks, b.mocks, "{name}");
    assert_eq!(a.calls.len(), b.calls.len(), "{name}");
    for (i, (x, y)) in a.calls.iter_mut().zip(&mut b.calls).enumerate() {
        let role = graph
            .normalize(x, false, &a.mocks)
            .unwrap_or_else(|e| panic!("{name} #{i}: {e}"));
        assert_eq!(
            graph.normalize(y, true, &b.mocks).unwrap(),
            role,
            "{name} #{i}"
        );
        assert_effects(&role, name, i, x, y);
        assert_eq!(x.nested.len(), y.nested.len(), "{name} #{i} nested count");
        for (j, (l, r)) in x.nested.iter().zip(&y.nested).enumerate() {
            assert_eq!(
                (&l.identity, l.depth, &l.caller, l.failed),
                (&r.identity, r.depth, &r.caller, r.failed),
                "{name} #{i}.{j}"
            );
            let child = graph.nested_role(&role, x, l, &a.mocks).unwrap();
            let left = l.data.to_xdr(Limits::none()).unwrap();
            let right = r.data.to_xdr(Limits::none()).unwrap();
            assert_eq!(left, right, "{name} #{i}.{j} nested fn_call data");
            let row = format!(
                "NESTED {child} {name} #{i}.{j} depth={} {:?} args={} {:?} {:?}",
                l.depth,
                l.identity,
                abi::sha256(&left),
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
            total += 1;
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
    total
}
