//! Strict upgrade tests must change implementations on *both* hosts. Only
//! executable hashes in typed upgrade positions are paired; arbitrary bytes,
//! including storage, event data and return values, remain exact comparisons.
use super::*;

pub(super) struct Upgrade {
    role: &'static str,
    dependency: Program,
    sdk: Vec<u8>,
    upstream: Vec<u8>,
    initial_path: Option<&'static str>,
    target_path: &'static str,
}

impl Upgrade {
    pub fn load(case: &str, root: &Path, gaps: &mut Vec<String>) -> Option<Self> {
        let (role, initial_path, target_path) = match case {
            "upgradeable_contract/old_contract" => (
                "upgradeable_contract/new_contract",
                None,
                "new_contract.soro",
            ),
            "examples/upgradeable/lazy-v1" => {
                ("examples/upgradeable/lazy-v2", None, "lazy_v2.soro")
            }
            "examples/upgradeable/v2" => (
                "examples/upgradeable/v1",
                Some("upgradeable_v1.soro"),
                "upgradeable_v2.soro",
            ),
            _ => return None,
        };
        let sdk = std::fs::read(repo_path(format!(
            "target/reference/matched/{role}/reference.wasm"
        )))
        .unwrap_or_else(|e| panic!("{role}: {e}"));
        let src = std::fs::read_to_string(root.join(initial_path.unwrap_or(target_path))).unwrap();
        let contract = syntax::parse(&src, root).unwrap();
        let dependency = compile_contract(contract).unwrap();
        assert_eq!(wasm_protocol(&dependency.wasm), Ok(30));
        let hash = abi::sha256(&sdk);
        if let Err(message) = abi::check(role, &dependency, &sdk, &hash, root) {
            gaps.push(format!("{role}: {message}"));
        }
        let upstream = upstream_wasm(role, "reference", &sdk);
        if upstream != sdk
            && let Err(e) = abi::check(role, &dependency, &upstream, &abi::sha256(&upstream), root)
        {
            gaps.push(format!("{role} upstream: {e}"));
        }
        Some(Self {
            upstream,
            role,
            dependency,
            sdk,
            initial_path,
            target_path,
        })
    }

    pub fn companion(&self) -> evidence::Companion {
        evidence::Companion::new(self.role, &self.dependency, &self.sdk)
    }

    pub fn run(
        &self,
        case: &str,
        root: &Path,
        checks: &[Expr],
        soro: &Program,
        rust: &[u8],
        upstream: &[u8],
    ) -> Result<(Vec<Call>, Vec<Call>)> {
        let order = |primary, dependency| {
            if self.initial_path.is_some() {
                (dependency, primary)
            } else {
                (primary, dependency)
            }
        };
        let (start, end) = order(soro.wasm.as_slice(), self.dependency.wasm.as_slice());
        let (sdk_start, sdk_end) = order(rust, self.sdk.as_slice());
        let run = |first: &[u8], last: &[u8]| {
            let mut t = Test::new(first, &soro.schema, root)?;
            t.paired_meter = true;
            t.paired_deployment = self.initial_path;
            t.paired_upgrade = Some((self.target_path, last));
            for check in checks {
                t.step(check)?;
            }
            t.verify_mocks()?;
            Ok::<_, String>(t.calls)
        };
        let mut a = run(start, end).map_err(|e| format!("Soro {case}: {e}"))?;
        let mut b = run(sdk_start, sdk_end).map_err(|e| format!("SDK {case}: {e}"))?;
        let digest = |w: &[u8]| Hash(Sha256::digest(w).into());
        let destination = digest(end);
        let sdk_destination = digest(sdk_end);
        assert_ne!(destination, sdk_destination);
        check_chain(&mut a, digest(start), &destination, &destination)?;
        check_chain(&mut b, digest(sdk_start), &sdk_destination, &destination)?;
        if upstream != rust || self.sdk != self.upstream {
            let (first, last) = order(upstream, self.upstream.as_slice());
            let mut original = run(first, last)?;
            check_chain(&mut original, digest(first), &digest(last), &destination)?;
            check_rebuild(case, "upgrade", &original, &b);
        }
        Ok((a, b))
    }
}

fn check_chain(
    calls: &mut [Call],
    mut installed: Hash,
    destination: &Hash,
    paired: &Hash,
) -> Result<()> {
    let Some(first) = calls.first() else {
        return Err("empty upgrade trace".into());
    };
    let id = first.id.clone();
    if !first.deployment || first.name != "__constructor" || installed == *destination {
        return Err("expected deployment and two distinct versions".into());
    }
    let mut exercised = false;
    for call in calls {
        if call.id != id || call.implementation.as_ref() != Some(&installed) {
            return Err(format!("wrong active implementation for {}", call.name));
        }
        exercised |= installed == *destination;
        // Preserve both the presence and the exact live-until ledger. Only
        // re-key the validated upgrade artifact, never merge two code entries.
        for code in [&mut call.before_code, &mut call.code] {
            if let Some(ttl) = code.remove(&Some(destination.clone())) {
                if code.insert(Some(paired.clone()), ttl).is_some() {
                    return Err("ambiguous upgrade code identity".into());
                }
            } else if installed == *destination || call.name == "upgrade" {
                return Err("missing destination code entry".into());
            }
        }
        if call.name == "upgrade" {
            if call.inputs.args != xdr(&vector(call.args.clone())?) {
                return Err("wrong physical upgrade arguments".into());
            }
            pair_argument(&mut call.args, destination, paired)?;
            for (_, inv) in &mut call.auth {
                if let SorobanAuthorizedFunction::ContractFn(f) = &mut inv.function
                    && f.contract_address == ScAddress::Contract(id.clone())
                    && f.function_name.0.as_slice() == b"upgrade"
                {
                    let mut args = f.args.to_vec();
                    pair_argument(&mut args, destination, paired)?;
                    f.args = args.try_into().map_err(err)?;
                }
            }
        }
        if call.success && call.name == "upgrade" && installed != *destination {
            if call.upgrade.as_ref() != Some(destination) {
                return Err("wrong upgrade destination".into());
            }
            installed = destination.clone();
            call.upgrade = Some(paired.clone());
        } else if call.upgrade.is_some() {
            return Err("unexpected executable change".into());
        }
    }
    if !exercised {
        return Err("missing post-upgrade invocation".into());
    }
    Ok(())
}

#[test]
fn rejects_wrong_upgrade_roles_and_preserves_code_expiry() {
    let root = repo_path("examples/soroban-examples/upgrade");
    let input = read_suite(&root.join("old_contract.soro")).unwrap();
    let suite = input.parse(&root).unwrap();
    let test = &suite.tests[0];
    let p = compile_contract(suite.contract).unwrap();
    let run = || measure(&p.wasm, &root, "old", &p.schema, &test.checks).unwrap();
    let mut calls = run();
    let initial = calls[0].implementation.clone().unwrap();
    let i = calls.iter().position(|c| c.upgrade.is_some()).unwrap();
    let to = calls[i].upgrade.clone().unwrap();
    let key = Hash([7; 32]);
    let ttl = calls[i].before_code[&Some(to.clone())];
    check_chain(&mut calls, initial.clone(), &to, &key).unwrap();
    assert_eq!(calls[i].before_code[&Some(key.clone())], ttl);
    assert_eq!(calls[i].upgrade.as_ref(), Some(&key));
    let mut wrong = run();
    wrong[i].args[0] = ScVal::Void;
    assert!(check_chain(&mut wrong, initial.clone(), &to, &key).is_err());
    let mut wrong = run();
    wrong[i + 1].implementation = Some(initial.clone());
    assert!(check_chain(&mut wrong, initial.clone(), &to, &key).is_err());
    let mut wrong = run();
    wrong[i].before_code.insert(Some(key.clone()), ttl);
    assert!(check_chain(&mut wrong, initial, &to, &key).is_err());
}

fn pair_argument(args: &mut [ScVal], expected: &Hash, paired: &Hash) -> Result<()> {
    let Some(ScVal::Bytes(hash)) = args.first_mut() else {
        return Err("missing upgrade hash".into());
    };
    if hash.0.as_slice() != expected.0 {
        return Err("unexpected upgrade hash".into());
    }
    *hash = ScBytes(paired.0.to_vec().try_into().map_err(err)?);
    Ok(())
}
