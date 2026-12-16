//! Test-only ABI for the private package tests adapted by replay.py.
//! All operations delegate to the pinned governance package.
#![no_std]
use soroban_sdk::{contract, contractimpl, Address, Env};
use stellar_governance::votes::{self, Checkpoint, CheckpointType};

#[contract]
pub struct Votes;

#[contractimpl]
impl Votes {
    pub fn get_checkpoint(e: Env, account: Option<Address>, index: u32) -> Checkpoint {
        let key = account.map_or(CheckpointType::TotalSupply, CheckpointType::Account);
        votes::get_checkpoint(&e, &key, index)
    }
    pub fn get_votes(e: Env, account: Address) -> u128 {
        votes::get_votes(&e, &account)
    }
    pub fn get_votes_at_checkpoint(e: Env, account: Address, ledger: u32) -> u128 {
        votes::get_votes_at_checkpoint(&e, &account, ledger)
    }
    pub fn get_total_supply(e: Env) -> u128 {
        votes::get_total_supply(&e)
    }
    pub fn get_total_supply_at_checkpoint(e: Env, ledger: u32) -> u128 {
        votes::get_total_supply_at_checkpoint(&e, ledger)
    }
    pub fn get_delegate(e: Env, account: Address) -> Option<Address> {
        votes::get_delegate(&e, &account)
    }
    pub fn num_checkpoints(e: Env, account: Address) -> u32 {
        votes::num_checkpoints(&e, &account)
    }
    pub fn get_voting_units(e: Env, account: Address) -> u128 {
        votes::get_voting_units(&e, &account)
    }
    pub fn delegate(e: Env, account: Address, delegatee: Address) {
        votes::delegate(&e, &account, &delegatee)
    }
    pub fn transfer_voting_units(e: Env, from: Option<Address>, to: Option<Address>, amount: u128) {
        votes::transfer_voting_units(&e, from.as_ref(), to.as_ref(), amount)
    }
}
