//! Additional inherited ACL operations on the actual registry WASMs.
use super::*;
use coverage::{check_auth, events};

fn role(number: u32) -> ScVal {
    // Exercise full-length symbols, including a long common prefix.
    symbol(&format!("r{number:031}")).unwrap()
}

fn change(t: &mut RegistryHosts<'_>, n: u32, grant: bool, overflow: bool) {
    let method = if grant { "grant_role" } else { "revoke_role" };
    let event = if grant {
        "role_granted"
    } else {
        "role_revoked"
    };
    let args = [addr(3), role(n), addr(1)];
    let calls = t.invoke_registry(method, &args);
    for c in &calls {
        if overflow {
            check_auth(c, "-");
            assert!(c.events.is_empty());
        } else {
            check_auth(c, "@1");
            let topics = vector(vec![symbol(event).unwrap(), role(n), addr(3)]).unwrap();
            let data = sc_map(vec![("caller", addr(1))]);
            assert_eq!(
                c.events,
                [vector(vec![address(&c.id), topics, data]).unwrap()]
            );
        }
    }
    let expected = if overflow { error(2010) } else { ScVal::Void };
    t.compare(&format!("{method}-{n}"), calls, Some(expected));
}

fn enumerate(t: &mut RegistryHosts<'_>, label: &str, expected: &[ScVal]) {
    let calls = t.invoke_registry("get_existing_roles", &[]);
    for c in &calls {
        check_auth(c, "-");
        assert!(c.events.is_empty());
    }
    t.compare(label, calls, Some(vector(expected.to_vec()).unwrap()));
}

#[test]
#[ignore = "requires locked OZ verifier builds"]
fn registry_capacity() {
    let audit = Audit::new("registry_capacity");
    let mut t = audit.deploy("capacity");
    let mut expected = vec![symbol("manager").unwrap()];
    for n in 1..=255 {
        change(&mut t, n, true, false);
        expected.push(role(n));
    }
    enumerate(&mut t, "full", &expected);
    change(&mut t, 256, true, true);
    enumerate(&mut t, "overflow-rollback", &expected);
    // Removing the last role scans all entries; removing the first added
    // role shifts the longest suffix while retaining the manager.
    for n in [255, 1] {
        change(&mut t, n, false, false);
        expected.remove(n as usize);
        enumerate(&mut t, &format!("removed-{n}"), &expected);
    }
    for n in [256, 257] {
        change(&mut t, n, true, false);
        expected.push(role(n));
    }
    enumerate(&mut t, "refilled", &expected);
    assert_eq!(audit.scenario.borrow().lines().count(), 266);
    assert_eq!(audit.evidence.borrow().frames, 1);
    audit.check_gaps();
}

fn sequence(t: &RegistryHosts<'_>, seq: u32) {
    for h in &t.hosts {
        h.h.with_mut_ledger_info(|l| l.sequence_number = seq)
            .unwrap();
    }
}

pub(super) fn pending(id: &ContractId) -> LedgerKey {
    LedgerKey::ContractData(LedgerKeyContractData {
        contract: ScAddress::Contract(id.clone()),
        key: vector(vec![symbol("PendingAdmin").unwrap()]).unwrap(),
        durability: ContractDataDurability::Temporary,
    })
}

#[test]
#[ignore = "requires locked OZ verifier builds"]
fn registry_renounce() {
    let audit = Audit::new("registry_renounce");
    for nominated in [false, true] {
        let label = if nominated { "expired" } else { "absent" };
        let mut t = audit.deploy(label);
        if nominated {
            let calls = t.invoke_registry("transfer_admin_role", &[addr(3), ScVal::U32(1)]);
            for c in &calls {
                check_auth(c, "@1");
                assert_eq!(c.storage[&pending(&c.id)].1, Some(15));
                assert_eq!(
                    c.events,
                    events(
                        &c.id,
                        "admin_transfer_initiated,@1",
                        Some("new_admin=@3,live_until_ledger=1")
                    )
                );
            }
            t.compare(label, calls, Some(ScVal::Void));
            sequence(&t, 1);
            let calls = t.invoke_registry("renounce_admin", &[]);
            for c in &calls {
                check_auth(c, "-");
                assert!(c.events.is_empty());
                assert_eq!(c.storage[&pending(&c.id)].1, Some(15));
            }
            t.compare("still-active", calls, Some(error(2009)));
            sequence(&t, 2);
        }
        let calls = t.invoke_registry("renounce_admin", &[]);
        for c in &calls {
            let key = pending(&c.id);
            assert_eq!(c.before.contains_key(&key), nominated);
            assert!(!c.storage.contains_key(&key));
            check_auth(c, "@1");
            assert_eq!(c.events, events(&c.id, "admin_renounced,@1", None));
        }
        t.compare(label, calls, Some(ScVal::Void));
        t.call(label, "get_admin", &[], Some(ScVal::Void));
    }
    assert_eq!(audit.evidence.borrow().ordinal, 8);
    assert_eq!(audit.evidence.borrow().frames, 2);
    audit.check_gaps();
}

#[test]
#[ignore = "requires locked OZ verifier builds"]
fn registry_ttl() {
    const THRESHOLD: u32 = 1_537_920;
    const EXTEND: u32 = 1_555_200;
    let audit = Audit::new("registry_ttl");
    let manager = symbol("manager").unwrap();
    let writer = symbol("writer").unwrap();
    for seq in 0..=2 {
        let mut t = audit.fresh_hosts();
        // Start with a live-until one ledger above the threshold so no
        // unrelated executable or instance restoration masks a read bump.
        for h in &t.hosts {
            h.h.with_mut_ledger_info(|l| l.min_persistent_entry_ttl = THRESHOLD + 2)
                .unwrap();
        }
        t.call(
            &format!("ttl-{seq}"),
            "",
            &[addr(1), addr(2)],
            Some(ScVal::Void),
        );
        let calls = t.invoke_registry("set_role_admin", &[writer.clone(), manager.clone()]);
        for c in &calls {
            check_auth(c, "@1");
            assert_eq!(
                c.events,
                events(
                    &c.id,
                    "role_admin_changed,writer",
                    Some("previous_admin_role=empty_symbol,new_admin_role=manager")
                )
            );
        }
        t.compare(&format!("admin-{seq}"), calls, Some(ScVal::Void));
        sequence(&t, seq);
        let rank = vec![addr(2), manager.clone()];
        let member = sc_map(vec![("index", ScVal::U32(0)), ("role", manager.clone())]);
        for (method, args, want, tag, fields) in [
            (
                "get_existing_roles",
                vec![],
                vector(vec![manager.clone()]).unwrap(),
                "ExistingRoles",
                vec![],
            ),
            (
                "get_role_member_count",
                vec![manager.clone()],
                ScVal::U32(1),
                "RoleAccountsCount",
                vec![manager.clone()],
            ),
            (
                "get_role_member",
                vec![manager.clone(), ScVal::U32(0)],
                addr(2),
                "RoleAccounts",
                vec![member],
            ),
            ("has_role", rank.clone(), ScVal::U32(0), "HasRole", rank),
            (
                "get_role_admin",
                vec![writer.clone()],
                manager.clone(),
                "RoleAdmin",
                vec![writer.clone()],
            ),
        ] {
            let mut key = vec![symbol(tag).unwrap()];
            key.extend(fields);
            let key = vector(key).unwrap();
            let calls = t.invoke_registry(method, &args);
            for c in &calls {
                check_auth(c, "-");
                assert!(c.events.is_empty());
                let k = LedgerKey::ContractData(LedgerKeyContractData {
                    contract: ScAddress::Contract(c.id.clone()),
                    key: key.clone(),
                    durability: ContractDataDurability::Persistent,
                });
                let mut expected = c.before.clone();
                let (value, ttl) = expected.get_mut(&k).unwrap();
                assert_eq!(*value, want);
                assert_eq!(*ttl, Some(THRESHOLD + 1));
                if seq > 0 {
                    *ttl = Some(EXTEND + seq);
                }
                assert_eq!(c.storage, expected);
                assert_eq!(c.before_code, c.code);
            }
            t.compare(&format!("{method}-{seq}"), calls, Some(want));
        }
    }
    // Distinguish the explicit acceptance deadline from physical expiry.
    for (deadline, seq, outcome) in [
        (1, 2, error(2203)),
        (16, 16, ScVal::Void),
        (16, 17, error(2200)),
        (6_311_999, 1, ScVal::Void),
    ] {
        let label = format!("deadline-{deadline}-{seq}");
        let mut t = audit.deploy(&label);
        let calls = t.invoke_registry("transfer_admin_role", &[addr(3), ScVal::U32(deadline)]);
        for c in &calls {
            check_auth(c, "@1");
            assert_eq!(
                c.events,
                events(
                    &c.id,
                    "admin_transfer_initiated,@1",
                    Some(&format!("new_admin=@3,live_until_ledger={deadline}"))
                )
            );
            let k = pending(&c.id);
            assert_eq!(c.storage[&k].1, Some(deadline.max(15)));
        }
        t.compare(&label, calls, Some(ScVal::Void));
        sequence(&t, seq);
        let calls = t.invoke_registry("accept_admin_transfer", &[]);
        for c in &calls {
            if outcome == ScVal::Void {
                check_auth(c, "@3");
                assert_eq!(
                    c.events,
                    events(
                        &c.id,
                        "admin_transfer_completed,@3",
                        Some("previous_admin=@1")
                    )
                );
            } else {
                check_auth(c, "-");
                assert!(c.events.is_empty());
            }
        }
        t.compare(&label, calls, Some(outcome));
    }
    assert_eq!(audit.scenario.borrow().lines().count(), 33);
    assert_eq!(audit.evidence.borrow().frames, 7);
    audit.check_gaps();
}
