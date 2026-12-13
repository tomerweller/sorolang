//! End-to-end RWA identity verification with five separately deployed Soro WASMs.
use ed25519_dalek::{Signer, SigningKey};
use soroban_sdk::{
    Address, Bytes, BytesN, Env, Error, IntoVal, Map, String, Symbol, Val, contracttype,
    testutils::Address as _, vec, xdr::ToXdr,
};

#[contracttype]
#[derive(Clone)]
enum Individual {
    Residence(u32),
}

#[contracttype]
#[derive(Clone)]
enum Relation {
    Individual(Individual),
}

#[contracttype]
#[derive(Clone)]
struct Country {
    country: Relation,
    metadata: Option<Map<Symbol, String>>,
}

#[test]
fn signed_claim_survives_wallet_recovery_but_not_key_removal() {
    let e = Env::default();
    e.mock_all_auths();
    let admin = Address::generate(&e);
    let manager = Address::generate(&e);
    let wallet = Address::generate(&e);
    let recovered = Address::generate(&e);
    let wasm = |src| soro::compile(src).unwrap();
    let registry = e.register(
        wasm(include_str!(
            "../examples/openzeppelin/identity_registry.soro"
        ))
        .as_slice(),
        (&admin, &manager),
    );
    let topics = e.register(
        wasm(include_str!(
            "../examples/openzeppelin/claim_topics_and_issuers.soro"
        ))
        .as_slice(),
        (&admin, &manager),
    );
    let verifier = e.register(
        wasm(include_str!(
            "../examples/openzeppelin/identity_verifier.soro"
        ))
        .as_slice(),
        (&admin, &manager, &registry, &topics),
    );
    let identity = e.register(
        wasm(include_str!("../examples/openzeppelin/identity.soro")).as_slice(),
        (&wallet,),
    );
    let issuer = e.register(
        wasm(include_str!("../examples/openzeppelin/claim_issuer.soro")).as_slice(),
        (&admin,),
    );
    let invoke = |id, name, args| e.invoke_contract::<()>(id, &Symbol::new(&e, name), args);
    let country = Country {
        country: Relation::Individual(Individual::Residence(124)),
        metadata: Some(soroban_sdk::map![
            &e,
            (Symbol::new(&e, "region"), String::from_str(&e, "ON"))
        ]),
    };
    let profile: Val = country.into_val(&e);
    invoke(
        &registry,
        "batch_add_identity",
        (
            vec![&e, wallet.clone()],
            vec![&e, identity.clone()],
            vec![&e, vec![&e, profile]],
            &manager,
        )
            .into_val(&e),
    );
    let topic = 7u32;
    invoke(&topics, "add_claim_topic", (topic, &manager).into_val(&e));
    invoke(
        &topics,
        "add_trusted_issuer",
        (&issuer, vec![&e, topic], &manager).into_val(&e),
    );
    let key = SigningKey::from_bytes(&[42; 32]);
    let public = Bytes::from_slice(&e, &key.verifying_key().to_bytes());
    invoke(&issuer, "allow_key", (&public, &topics, topic).into_val(&e));

    // Build the signed bytes independently from the contract implementation.
    let mut data = 0u64.to_be_bytes().to_vec();
    data.extend_from_slice(&u64::MAX.to_be_bytes());
    data.extend_from_slice(b"verified");
    let mut message = std::vec![1u8];
    message.extend_from_slice(&e.ledger().network_id().to_array());
    message.extend(issuer.clone().to_xdr(&e).iter());
    message.extend(identity.clone().to_xdr(&e).iter());
    message.extend_from_slice(&topic.to_be_bytes());
    message.extend_from_slice(&0u32.to_be_bytes());
    message.extend_from_slice(&data);
    let mut signature = public.clone();
    signature.extend_from_array(&key.sign(&message).to_bytes());
    e.invoke_contract::<BytesN<32>>(
        &identity,
        &Symbol::new(&e, "add_claim"),
        (
            topic,
            101u32,
            &issuer,
            signature,
            Bytes::from_slice(&e, &data),
            String::from_str(&e, ""),
        )
            .into_val(&e),
    );
    invoke(&verifier, "verify_identity", (&wallet,).into_val(&e));
    invoke(
        &registry,
        "recover_identity",
        (&wallet, &recovered, &manager).into_val(&e),
    );
    invoke(&verifier, "verify_identity", (&recovered,).into_val(&e));
    invoke(
        &issuer,
        "remove_key",
        (&public, &topics, topic).into_val(&e),
    );
    assert_eq!(
        e.try_invoke_contract::<(), Error>(
            &verifier,
            &Symbol::new(&e, "verify_identity"),
            (&recovered,).into_val(&e)
        ),
        Err(Ok(Error::from_contract_error(304)))
    );
}
