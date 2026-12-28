//! Upgrade tests must change implementations on *both* hosts. Only
//! executable hashes in typed upgrade positions are paired; arbitrary bytes,
//! including storage, event data and return values, remain exact comparisons.
use super::*;

pub(super) struct Upgrade {
    dependency: Implementations,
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
        let path = root.join(initial_path.unwrap_or(target_path));
        Some(Self {
            dependency: Implementations::load(role, &path, gaps),
            initial_path,
            target_path,
        })
    }

    pub fn companion(&self) -> evidence::Companion {
        self.dependency.companion()
    }

    pub fn compare(
        &self,
        root: &Path,
        name: &str,
        checks: &[Expr],
        primary: &Implementations,
    ) -> Result<Comparison> {
        let case = &primary.case;
        let (start, end) = if self.initial_path.is_some() {
            (&self.dependency, primary)
        } else {
            (primary, &self.dependency)
        };
        let destination = end.hash(Side::Soro);
        assert_ne!(destination, end.hash(Side::Sdk));
        let run = |side, target| -> Result<Vec<Call>> {
            let mut t = Test::new(start.bytes(side), &primary.soro.schema, root)?;
            t.paired_meter = true;
            t.paired_deployment = self.initial_path;
            t.paired_upgrade = Some((self.target_path, end.bytes(target)));
            for check in checks {
                t.step(check)?;
            }
            t.verify_mocks()?;
            check_chain(
                &mut t.calls,
                start.hash(side).clone(),
                end.hash(target),
                destination,
            )?;
            Ok(t.calls)
        };
        use Side::{Sdk, Soro, Upstream};
        let a = run(Soro, Soro)?;
        let b = run(Sdk, Sdk)?;
        if start.sdk != start.upstream || end.sdk != end.upstream {
            check_rebuild(case, "upgrade", &run(Upstream, Upstream)?, &b);
        }
        let (mut rows, mut regressions, gaps) = compare_trace(case, name, &a, &b);

        // Isolate the cost of the old implementation by also giving both
        // hosts the very same destination bytes. After installation the two
        // hosts run identical code, so only the first upgrade is a new pair.
        let fixed = run(Sdk, Soro)?;
        if start.sdk != start.upstream {
            check_rebuild(case, "fixed target", &run(Upstream, Soro)?, &fixed);
        }
        check_rebuild(case, "fixed target", &a, &fixed);
        let i = a.iter().position(|call| call.upgrade.is_some()).unwrap();
        for row in rows.iter_mut().take_while(|row| row.ordinal <= i) {
            let call = &fixed[row.ordinal];
            assert_eq!(call.implementation, b[row.ordinal].implementation);
            let control = evidence::Control::new(call);
            assert_eq!(control.observation, row.soro);
            if row.ordinal < i {
                assert_eq!(control.costs, row.costs.sdk);
                continue;
            }
            let costs = Costs {
                soro: row.costs.soro,
                sdk: control.costs,
            };
            if costs.higher() {
                row.disposition = Disposition::Mismatch;
                regressions.push(format!("{case} {name} #{i} fixed target {costs:?}"));
            }
            row.control = Some(control);
        }
        Ok((rows, regressions, gaps))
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
