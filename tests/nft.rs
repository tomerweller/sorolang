//! Exercise ownership boundaries not crossed by the upstream example tests.
use soroban_sdk::{Address, Env, Error, String, contractclient, testutils::Address as _};

#[contractclient(name = "Nft")]
pub trait Collection {
    fn mint_range(e: Env, to: Address, amount: u32) -> u32;
    fn owner_of(e: Env, token_id: u32) -> Address;
    fn token_uri(e: Env, token_id: u32) -> String;
    fn approve(e: Env, owner: Address, spender: Address, token_id: u32, expiry: u32);
    fn get_approved(e: Env, token_id: u32) -> Option<Address>;
    fn transfer_from(e: Env, spender: Address, from: Address, to: Address, token_id: u32);
    fn burn(e: Env, from: Address, token_id: u32);
}

#[test]
fn consecutive_ranges_split_across_words_and_buckets() {
    let e = Env::default();
    e.mock_all_auths();
    let owner = Address::generate(&e);
    let other = Address::generate(&e);
    let wasm = soro::compile(include_str!(
        "../examples/openzeppelin/nft_consecutive/nft_consecutive.soro"
    ))
    .unwrap();
    let s = |v| String::from_str(&e, v);
    let id = e.register(
        wasm.as_slice(),
        (s("ipfs://"), s("Collection"), s("NFT"), &owner),
    );
    let nft = Nft::new(&e, &id);
    assert_eq!(nft.mint_range(&owner, &32000), 31999);
    assert_eq!(nft.token_uri(&0), s("ipfs://0"));
    assert_eq!(nft.token_uri(&31999), s("ipfs://31999"));
    for token in [32, 3200, 31998] {
        assert_eq!(nft.owner_of(&token), owner);
        nft.approve(&owner, &other, &token, &1000);
        assert_eq!(nft.get_approved(&token), Some(other.clone()));
        nft.transfer_from(&other, &owner, &other, &token);
        assert_eq!(nft.get_approved(&token), None);
        assert_eq!(nft.owner_of(&token), other);
        nft.burn(&other, &token);
        assert_eq!(
            nft.try_owner_of(&token),
            Err(Ok(Error::from_contract_error(200)))
        );
        assert_eq!(nft.owner_of(&(token - 1)), owner);
        assert_eq!(nft.owner_of(&(token + 1)), owner);
    }
}
