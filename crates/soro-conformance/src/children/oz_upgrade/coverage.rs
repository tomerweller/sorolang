//! Production calls, separate from native SDK test accounting.
//! Each block starts with the same fresh three-way registry deployment.
use super::*;

const PLAN: &str = include_str!("coverage.txt");
const KEYS: [&str; 6] = [
    "register",
    "withdraw",
    "transfer",
    "set_spender",
    "spender_transfer",
    "clawback",
];

// Each row is: method args result authenticated-address topics [data] [ledger=N].
// Bare numbers are u32s. bXX is a 32-byte fill; @N is a fixed contract address.
fn value(token: &str) -> ScVal {
    match token {
        "void" => ScVal::Void,
        "false" => ScVal::Bool(false),
        "empty" => bytes(&[]),
        "empty_symbol" => symbol("").unwrap(),
        "manager" | "writer" => symbol(token).unwrap(),
        "!auth" => ScVal::Error(ScError::Auth(ScErrorCode::InvalidAction)),
        s if s.starts_with('!') => error(s[1..].parse().unwrap()),
        s if s.starts_with('@') => addr(s[1..].parse().unwrap()),
        s if s.starts_with('b') && s.len() == 3 => {
            bytes(&[u8::from_str_radix(&s[1..], 16).unwrap(); 32])
        }
        s if s.starts_with("vk:") => {
            let name = &s[3..];
            assert!(KEYS.contains(&name));
            bytes(&oz_vk_committed(name))
        }
        s if s.starts_with('[') && s.ends_with(']') => vector(list(&s[1..s.len() - 1])).unwrap(),
        _ => ScVal::U32(token.parse().unwrap()),
    }
}

fn list(tokens: &str) -> Vec<ScVal> {
    if tokens == "-" {
        return vec![];
    }
    tokens.split(',').map(value).collect()
}

pub(super) fn events(id: &ContractId, topics: &str, fields: Option<&str>) -> Vec<ScVal> {
    if topics == "-" {
        assert!(fields.is_none());
        return vec![];
    }
    let mut items = topics.split(',');
    let mut expected = vec![symbol(items.next().unwrap()).unwrap()];
    expected.extend(items.map(value));
    let data = fields
        .into_iter()
        .flat_map(|s| s.split(','))
        .map(|field| {
            let (key, v) = field.split_once('=').unwrap();
            (key, value(v))
        })
        .collect();
    vec![vector(vec![address(id), vector(expected).unwrap(), sc_map(data)]).unwrap()]
}

pub(super) fn check_auth(c: &Call, signer: &str) {
    if signer == "-" {
        assert!(c.auth.is_empty());
        return;
    }
    let [(actual, inv)] = c.auth.as_slice() else {
        panic!("expected one signer")
    };
    assert!(inv.sub_invocations.is_empty());
    if c.deployment {
        assert_eq!(signer, "source");
        assert_eq!(actual, &ScAddress::Account(default_deployer()));
        let SorobanAuthorizedFunction::CreateContractV2HostFn(create) = &inv.function else {
            panic!("expected deployment authorization")
        };
        assert_eq!(create.contract_id_preimage, default_preimage());
        assert_eq!(create.constructor_args.as_slice(), c.args.as_slice());
        // Test::install authenticates the physical code and normalizes this one field.
        assert_eq!(create.executable, ContractExecutable::Wasm(Hash([0; 32])));
    } else {
        assert_eq!(ScVal::Address(actual.clone()), value(signer));
        let SorobanAuthorizedFunction::ContractFn(f) = &inv.function else {
            panic!("expected registry authorization")
        };
        assert_eq!(f.contract_address, ScAddress::Contract(c.id.clone()));
        assert_eq!(f.function_name.to_utf8_string_lossy(), c.name);
        assert_eq!(f.args.as_slice(), c.args.as_slice());
    }
}

pub(super) fn stored_key<'a>(
    storage: &'a Storage,
    id: &ContractId,
    circuit: &ScVal,
) -> Option<&'a ScVal> {
    let Some((ScVal::ContractInstance(instance), Some(_))) = storage.get(instance_key(id).as_ref())
    else {
        panic!("missing registry instance")
    };
    let key = vector(vec![symbol("VerificationKey").unwrap(), circuit.clone()]).unwrap();
    instance
        .storage
        .as_ref()
        .unwrap()
        .iter()
        .find(|e| e.key == key)
        .map(|e| &e.val)
}

// Independently check the full signer tree, ordered event data and physical
// instance slot, including package tests with no external getter.
pub(super) fn registry_effects(c: &Call) {
    if !c.success {
        check_auth(c, "-");
        assert!(c.events.is_empty());
        return;
    }
    match c.name.as_str() {
        "__constructor" => {
            check_auth(c, "source");
            assert_eq!(
                c.events,
                events(&c.id, "role_granted,manager,@2", Some("caller=@1"))
            );
        }
        GET | VERIFY => {
            check_auth(c, "-");
            assert!(c.events.is_empty());
            assert_eq!(c.before, c.storage);
            assert_eq!(c.before_code, c.code);
            let vk = stored_key(&c.before, &c.id, &c.args[0]).unwrap();
            if c.name == GET {
                assert_eq!(&c.outcome, vk);
            }
        }
        REGISTER | UPDATE => {
            let [circuit, key, signer] = c.args.as_slice() else {
                panic!("invalid write")
            };
            assert!(signer == &addr(2) || signer == &addr(3));
            check_auth(c, if signer == &addr(2) { "@2" } else { "@3" });
            let prior = stored_key(&c.before, &c.id, circuit);
            let (topic, fields) = if c.name == REGISTER {
                assert!(prior.is_none());
                (
                    "verification_key_registered",
                    vec![("verification_key", key.clone())],
                )
            } else {
                (
                    "verification_key_updated",
                    vec![
                        ("old_verification_key", prior.unwrap().clone()),
                        ("new_verification_key", key.clone()),
                    ],
                )
            };
            let topics = vector(vec![symbol(topic).unwrap(), circuit.clone()]).unwrap();
            assert_eq!(
                c.events,
                [vector(vec![address(&c.id), topics, sc_map(fields)]).unwrap()]
            );
            assert_eq!(stored_key(&c.storage, &c.id, circuit), Some(key));
        }
        _ => {} // ACL-specific expectations are defined by the scenario.
    }
}

// The deployment root is CreateContractV2, with a separately metered
// __constructor child. Regular registry methods have no children.
pub(super) fn check_frames(host: &mut Test<'_>, c: &mut Call) {
    let mut entries = 0;
    let tag = symbol("fn_call").unwrap();
    let raw = host.raw.as_mut().unwrap();
    c.nested = nested_observed(&host.h, |event, failed| {
        raw.diagnostics.push((event.clone(), failed));
        let ContractEventBody::V0(body) = &event.body;
        if body.topics.first() != Some(&tag) {
            return;
        }
        entries += 1;
        let (id, method) = frame_identity(body.topics.as_slice()).unwrap();
        assert_eq!(id, c.id);
        assert_eq!(method.to_utf8_string_lossy(), c.name);
        assert!(event.contract_id.is_none());
        let data = match c.args.as_slice() {
            [] => ScVal::Void,
            [arg] => arg.clone(),
            args => vector(args.to_vec()).unwrap(),
        };
        assert_eq!(body.data, data);
    })
    .unwrap();
    assert_eq!(entries, 1);
    assert_eq!(c.nested.len(), usize::from(c.deployment));
    if let Some(constructor) = c.nested.first() {
        assert_eq!(constructor.depth, 1);
        assert!(!constructor.rolled_back);
        assert_eq!(constructor.outcome, ScVal::Void);
        assert_eq!(constructor.identity.0, c.id);
        assert_eq!(
            constructor.identity.1.to_utf8_string_lossy(),
            "__constructor"
        );
        assert_eq!(constructor.data, vector(vec![addr(1), addr(2)]).unwrap());
        assert!(constructor.caller.is_none());
    }
}

pub(super) fn run() {
    assert_eq!(
        abi::sha256(PLAN.as_bytes()),
        "10fca3e2165184152a4191d48a759b3f31b36b3ead68fb1d2ba08d14d22c098f"
    );
    let keys = KEYS.map(oz_vk_committed);
    assert!(keys.iter().all(|k| k.len() == 1760));
    assert_eq!(
        abi::sha256(&keys.concat()),
        "1d1aa9bda27b6850130c342b6d49e701f269ec3241854dfa107e8da583aef6a0"
    );
    let audit = Audit::new("registry_coverage");
    for block in PLAN.trim().split("\n\n") {
        let mut rows = block.lines();
        let case = rows.next().unwrap();
        let mut t = audit.fresh_hosts();
        let init = "__constructor @1,@2 void source role_granted,manager,@2 caller=@1";
        let mut ledger = 0;
        for (i, row) in std::iter::once(init).chain(rows).enumerate() {
            let label = format!("{case}-{i}");
            let mut fields = row.split_ascii_whitespace().collect::<Vec<_>>();
            if let Some(seq) = fields.last().and_then(|v| v.strip_prefix("ledger=")) {
                ledger = seq.parse().unwrap();
                fields.pop();
                for h in &t.hosts {
                    h.h.with_mut_ledger_info(|l| l.sequence_number = ledger)
                        .unwrap();
                }
            }
            let [method, args, result, signer, topics, rest @ ..] = fields.as_slice() else {
                panic!("invalid row {row}")
            };
            assert!(rest.len() <= 1);
            let args = list(args);
            let expected = value(result);
            let unsigned = *result == "!auth";
            if unsigned {
                for h in &t.hosts {
                    h.enforce_auth(vec![]).unwrap();
                }
            }
            let calls = t.invoke_registry(if i == 0 { "" } else { method }, &args);
            for (host, c) in t.hosts.iter().zip(&calls) {
                if unsigned {
                    host.mock_auth().unwrap();
                }
                assert_eq!(c.ledger, ledger);
                assert_eq!(c.name, *method);
                assert_eq!(c.id, default_contract_id(&host.h).unwrap());
                check_auth(c, signer);
                assert_eq!(
                    c.events,
                    events(&c.id, topics, rest.first().copied()),
                    "{label}"
                );
                if matches!(*method, GET | VERIFY) {
                    assert_eq!(c.before, c.storage, "{label} changed registry data");
                    assert_eq!(c.before_code, c.code, "{label} changed code TTL");
                }
            }
            t.compare(&label, calls, Some(expected));
        }
    }
    assert_eq!(audit.scenario.borrow().lines().count(), 116);
    assert_eq!(audit.evidence.borrow().frames, 14);
    audit.check_gaps();
}
