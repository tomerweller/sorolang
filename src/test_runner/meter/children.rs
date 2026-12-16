//! Additional strict runs with the whole production graph switched together.
//! The original fixed-child comparison is still required: switching children
//! can otherwise obscure a regression in the parent.
use super::*;

type Edge = (&'static str, &'static str);

fn edges(case: &str) -> &'static [Edge] {
    match case {
        "cross_contract/contract_b" => &[("contract_a.soro", "cross_contract/contract_a")],
        "workspace/contract_b" => &[("contract_a.soro", "workspace/contract_a")],
        "atomic_multiswap" => &[("../swap/swap.soro", "atomic_swap")],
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
        let sdk = std::fs::read(format!("target/reference/matched/{case}/reference.wasm"))
            .map_err(err)?;
        let protocol = wasm_protocol(&sdk)?;
        let src = std::fs::read_to_string(path).map_err(err)?;
        let root = path.parent().unwrap();
        let (contract, _) = syntax::parse_suite(&src, root).map_err(err)?;
        let program = compile_contract(contract, protocol)?;
        let left = Hash(Sha256::digest(&program.wasm).into());
        let right = Hash(Sha256::digest(&sdk).into());
        if left == right || wasm_protocol(&program.wasm)? != protocol {
            return Err(format!("invalid implementation pair: {case}"));
        }
        println!("ROLE {case} protocol={protocol} {left} {right}");
        if let Err(e) = abi::check(case, &program, &sdk, &abi::sha256(&sdk), root, protocol) {
            gaps.push(format!("{case}: {e}"));
        }
        Ok(Self {
            case: case.into(),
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

impl Graph {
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
        for check in checks {
            t.step(check)?;
        }
        t.verify_mocks()?;
        let mut mocks = BTreeMap::new();
        for id in t.mocks.keys() {
            let hash = snapshot(&t.h, id, None)?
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
            if edges(case).is_empty() || !case.contains(&filter) {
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
                let mut a = graph
                    .run(root, &test.checks, false)
                    .unwrap_or_else(|e| panic!("{name} Soro: {e}"));
                let mut b = graph
                    .run(root, &test.checks, true)
                    .unwrap_or_else(|e| panic!("{name} SDK: {e}"));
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
                    if a.iter().zip(b).any(|(&v, limit)| v > limit) {
                        gaps.push(row);
                    }
                }
            }
            assert!(total > start, "{case}: no measured calls");
        }
    }
    println!("Measured {total} graph calls");
    assert!(total > 0);
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}
