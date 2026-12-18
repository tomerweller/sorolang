# Soro puts Stellar contracts in plain sight

**Soro should be a small, statically typed language for Stellar contracts, with ledger state and authorization built into its vocabulary.** Start with a counter: anyone can increment it, a missing value means zero, and the contract renews its lifetime on a stated schedule. Rust makes the author spell out how to reach the ledger several times to express those three decisions. Soro declares the ledger location once and leaves each consequential operation in the function. The same rule scales to swaps and tokens: show exactly what each party authorizes and which operations a pause blocks. The syntax and libraries below are proposals, not existing Stellar features.

```soro
contract Counter {
    instance count: u32 key 'COUNTER'

    pub fn increment() -> u32 {
        let old = read count ?? 0
        log("count: {}", old)
        let next = old + 1
        write count = next
        extend instance to 100 threshold 50
        return next
    }
}
```

Here is the Rust counterpart, with comments and the test module omitted. Both versions log the **old** value, store and return the **new** one, and request the same renewal. The Rust example enables overflow checks in its release profile; Soro makes checked arithmetic a language rule ([Stellar increment](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/src/lib.rs), [release profile](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/Cargo.toml)).

```rust
#![no_std]
use soroban_sdk::{contract, contractimpl, log, symbol_short, Env, Symbol};

const COUNTER: Symbol = symbol_short!("COUNTER");

#[contract]
pub struct IncrementContract;

#[contractimpl]
impl IncrementContract {
    pub fn increment(env: Env) -> u32 {
        let mut count: u32 = env.storage().instance().get(&COUNTER).unwrap_or(0);
        log!(&env, "count: {}", count);
        count += 1;
        env.storage().instance().set(&COUNTER, &count);
        env.storage().instance().extend_ttl(50, 100);
        count
    }
}
```

## Declare the ledger layout once, keep the writes visible

The interesting difference is where `u32` lives. In Rust, the read site tells the SDK how to interpret the value behind a symbol. In Soro, **the declaration ties together the key, storage class and value type**. Change `count` to `visits` and the ledger key remains the symbol `COUNTER`. Try to write a string there and the declaration rules it out. This is a stronger reason to introduce a language than saving a handful of lines.

Rust already does considerable work for contract authors. SDK macros expose public functions, describe types, and provide clients from traits or imported contracts. Rust also earns its keep in sophisticated algorithms and reusable generic libraries. The recurring cost in ordinary contracts is translating between two vocabularies: the contract deals in balances, deadlines and permissions, while the source also deals in environment handles, references, clones and conversions. Soro chooses value semantics, immutable `let` bindings, implicit access to the current environment, and no user-visible lifetimes. It gives up Rust’s general-purpose control over data representation and borrowing. Shorter source makes no promise of cheaper ledger access ([SDK overview](https://docs.rs/soroban-sdk/30.0.0/soroban_sdk/), [contract types](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/lib.rs#L647-L665)).

Consider Stellar’s per-user counter. Here the owner of the address must approve the increment, and each user has an independent ledger entry ([authorization example](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/auth/src/lib.rs), [authorization assertions](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/auth/src/test.rs)).

```soro
contract Tallies {
    persistent totals[user: Address]: u32 key ['Counter', user]

    pub view fn total(user: Address) -> u32 {
        return read totals[user] ?? 0
    }

    pub fn increment(user: Address, value: u32) -> u32 {
        auth user
        let next = total(user) + value
        write totals[user] = next
        return next
    }
}
```

`totals[user]` denotes one entry keyed by the ordered vector `['Counter', user]`, **not a single stored map of all users**. Reads yield `T?`. The `??` operator evaluates its fallback only for absence. `read totals[user] else Missing` unwraps or fails with a named error; `delete totals[user]` removes the entry. A value of the wrong type fails decoding, never silently resets the counter. An archived record is not a missing one. These distinctions follow the SDK’s treatment of optional reads and Stellar’s separate storage lifetimes ([SDK read path](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/storage.rs#L173-L191), [Stellar storage guide](https://developers.stellar.org/docs/build/guides/storage/choosing-the-right-storage)).

`instance` suits small configuration loaded together. `persistent` entries can be restored after archival; expired `temporary` entries are gone. `extend totals[user] to 100 threshold 50` targets just that entry. At or below 50 remaining ledgers, renewal targets 100 remaining, **not 100 more**. The counter’s `extend instance` checks the instance and contract code separately. There is no implicit renewal on assignment. Anyone can extend a lifetime, so a business deadline must consult the ledger clock ([SDK renewal](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/storage.rs#L618-L632), [Stellar TTL example](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/ttl/src/lib.rs)).

Stellar’s timelock shows why deletion deserves its own verb. A successful claim pays one eligible claimant the entire balance and deletes the balance **but leaves the initialization marker**. Deleting both would reopen deposits. Its time predicates are inclusive: `Before(t)` accepts `ledger.timestamp <= t`, and `After(t)` accepts `ledger.timestamp >= t`. Soro provides tagged unions and exhaustive `match` for choices like these, with distinct types for timestamps, ledger heights and ledger durations. The contract author still chooses what happens at equality ([timelock source](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/timelock/src/lib.rs)).

## Let two traders sign different parts of one swap

**There is no implicit sender.** `pub fn` exposes an entry point; it grants no special authority to the transaction submitter. `auth user` requires authorization for the current contract, entry point and all its arguments in order. In `Tallies`, that means `(user, value)`. A private helper does not create a fresh invocation. The host handles authentication and replay protection. Soro’s more conspicuous `auth … for (…)` replaces the argument list, preserving the contract and function identity. The scope must be a deterministic expression of inputs and constants, independent of ledger state ([Stellar authorization](https://developers.stellar.org/docs/build/guides/auth/contract-authorization), [SDK Address](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/address.rs#L225-L264)).

Stellar’s atomic swap needs this narrower form. Alice wants to offer token A for token B before she knows Bob. Bob wants the reverse. Each agrees to a ceiling on spending and a floor on receipts. Either can occupy either side of the call. Here is the entire settlement rule, using a proposed standard token interface and numbered errors in place of the example’s panic strings ([atomic swap](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/atomic_swap/src/lib.rs)).

```soro
use stellar.Token

contract Swap {
    errors { TooLittleB = 1, TooLittleA = 2 }

    pub fn swap(a: Address, b: Address, token_a: Address, token_b: Address,
                amount_a: i128, min_b_for_a: i128,
                amount_b: i128, min_a_for_b: i128) {
        check amount_b >= min_b_for_a else TooLittleB
        check amount_a >= min_a_for_b else TooLittleA

        auth a for (token_a, token_b, amount_a, min_b_for_a)
        auth b for (token_b, token_a, amount_b, min_a_for_b)

        settle(token_a, a, b, amount_a, min_a_for_b)
        settle(token_b, b, a, amount_b, min_b_for_a)
    }

    fn settle(asset: Address, seller: Address, buyer: Address,
              offered: i128, due: i128) {
        call Token(asset).transfer(seller, self, offered)
        call Token(asset).transfer(self, buyer, due)
        call Token(asset).transfer(self, seller, offered - due)
    }
}
```

`self` is the current contract address. `Token(asset)` selects a typed interface at a runtime address; it does not certify the token’s behavior. The proposed interface accepts plain addresses as transfer destinations, widening them losslessly where a multiplexed destination is expected. The two price checks run before either authorization. As in the source, they check compatibility, not positivity. Amounts are signed 128-bit integers; a policy forbidding zero or negative quotes would need explicit checks.

For Alice offering 1,000 A for at least 4,500 B and Bob offering 5,000 B for at least 950 A, the authorization trees have these roots and children. The child is the transfer that requires the seller’s authority, not a list of all transfers executed ([Stellar swap test](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/atomic_swap/src/test.rs)).

| Principal | Authorized root at `Swap` | Authorized child |
|---|---|---|
| Alice | `swap(A, B, 1000, 4500)` | `A.transfer(Alice, Swap, 1000)` |
| Bob | `swap(B, A, 5000, 950)` | `B.transfer(Bob, Swap, 5000)` |

The contract takes 1,000 A, pays Bob 950 A and refunds Alice 50 A. Then it takes 5,000 B, pays Alice 4,500 B and refunds Bob 500 B. A refund of zero still produces a call. **Replacing six transfers with two direct payments would change what the traders sign.** A direct payment names the counterparty; the deposit names only the swap contract. Custody costs more calls but buys the ability to match independently authorized offers.

The contract supplies its own authority for direct outgoing transfers. That authority does not automatically follow a chain of intermediaries. Soro would require an explicit authorization subtree attached to the next external call for deeper delegation, repeated for each such call. Two arguments holding the same address do not collapse two `auth` operations into one ([SDK invoker authorization](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/env.rs#L515-L535), [multiswap authorization tests](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/atomic_multiswap/src/test.rs)).

## Make a failed call different from an unreadable receipt

Ordinary `call` propagates failure. If the second leg fails, `swap` fails and its earlier transfers roll back with the failed invocation. `check condition else Error` likewise fails the current invocation with a stable `u32` contract error code. A local `Result` can be inspected as data; an exported contract failure is not a successful return carrying an error value ([SDK errors](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/lib.rs#L253-L300), [host frame rollback](https://github.com/stellar/rs-soroban-env/blob/main/soroban-env-host/src/host/frame.rs#L256-L277)).

Now put the swap inside a matching engine. Stellar’s multiswap scans offers in order, removes a matched offer only after success, and can continue after a failed attempt. Each swap remains a separate authorization root. Soro’s `try call` makes the engine account for a subtle fourth outcome hidden in the Rust client’s nested results ([multiswap source](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/atomic_multiswap/src/lib.rs), [SDK invocation results](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/env.rs#L456-L514)).

```soro
// Inside the inner loop, after checking price compatibility.
match try call Swap(exchange).swap(a, b, token_a, token_b,
                                    amount_a, min_b_for_a, amount_b, min_a_for_b) {
    Ok(())           => { offers_b.remove(j); break }
    ContractError(_) => continue
    InvokeError(_)   => continue
    DecodeError(_)   => fail BadSwapReceipt
}
```

`ContractError` identifies a declared rejection. `InvokeError` covers other recoverable invocation failures. `DecodeError` means **the callee succeeded but its return value did not fit the interface**. Continuing could fill an already settled order twice. This example deliberately aborts the enclosing batch on that branch, sacrificing earlier matches to avoid ambiguity. Nonrecoverable host failures still abort; `try` is not a blanket exception handler ([host try-call behavior](https://github.com/stellar/rs-soroban-env/blob/main/soroban-env-host/src/host.rs#L2556-L2585)).

Soro should be equally strict about what leaves a successful invocation. Only `pub fn`, `pub view fn` and explicitly exported interface members form the callable surface; `init` is a separate, one-time constructor. A `view` may read state and invoke other checked read-only helpers, but cannot write, renew, authorize, emit or call an arbitrary external address. This conservative rule excludes convenient cross-contract queries from `view`: an interface at an untrusted address cannot prove purity. Public names must be unique across all composed modules. Argument order, integer widths, record field names, variant tags and numbered errors are part of the public schema, distinct from the storage layout ([SDK exports](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/lib.rs#L469-L488), [Stellar contract specifications](https://developers.stellar.org/docs/build/guides/dapps/working-with-contract-specs)).

Events deserve the same precision. To publish Stellar’s counter event, insert `emit(topics: ['COUNTER', 'increment'], data: next)` after the write. The data is a bare `u32`. A record `{count: next}` is a different payload. Soro keeps diagnostic `log` separate from `emit` and lets libraries name reusable event schemas without obscuring topic order or payload shape ([counter event](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/events/src/lib.rs), [SDK event defaults](https://github.com/stellar/rs-soroban-sdk/blob/v30.0.0/soroban-sdk/src/lib.rs#L805-L844)).

## Make a token’s pause policy readable in one place

OpenZeppelin’s pausable token poses a better language test than a shorter `transfer` function. Its owner can mint, pause and unpause. **Pausing blocks minting, both transfers and both burns. It leaves approval live.** In Rust, a reviewer learns this by comparing attributes across several implementations and noticing the missing attribute on `approve` ([OpenZeppelin pausable token](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/examples/fungible-pausable/src/contract.rs)).

Soro should support private modules, explicit forwarding through `export`, and exhaustive policies over a module’s declared operations. **Tokens, supply accounting, ownership and emergency stops belong in libraries.** The following proposed library uses those general features. `with` selects behavior; `export` names the public interface; `policy` partitions every mutation of the selected token module. `always` exempts an operation only from the pause check.

```soro
use stellar.{SEP41, Fungible, Burnable, TotalSupply, Pause}

contract Harbor {
    instance owner: Address key 'OWNER'
    errors { Unauthorized = 1, MissingOwner = 2 }

    module stop = Pause()
    module coin = Fungible() with Burnable, TotalSupply

    policy coin {
        when !stop.paused(): mint, transfer, transfer_from, burn, burn_from
        always: approve
    }

    init(name: String, symbol: String, admin: Address, initial_supply: i128) {
        write owner = admin
        stop.init(paused: false)
        coin.init(name: name, symbol: symbol, decimals: 18)
        coin.mint(admin, initial_supply)
    }

    export SEP41 from coin
    export total_supply from coin
    export paused from stop

    pub fn mint(to: Address, amount: i128) {
        let admin = read owner else MissingOwner
        auth admin
        coin.mint(to, amount)
    }

    fn check_owner(caller: Address) {
        auth caller
        let admin = read owner else MissingOwner
        check caller == admin else Unauthorized
    }

    pub fn pause(caller: Address) {
        check_owner(caller)
        stop.pause()
    }

    pub fn unpause(caller: Address) {
        check_owner(caller)
        stop.unpause()
    }
}
```

`export SEP41 from coin` exposes precisely the standard methods, including both burns. It does not export `coin.mint`, module initialization or raw balance writes. `coin.init` sets metadata once and is available only in `init`; the initial issuance uses the same guarded, supply-tracked mint path as later issuance. The constructor takes the supplied administrator as a deployment decision. It does not pretend the administrator signed a mint request. The private `check_owner` authenticates the actual entry arguments, then compares the authenticated address with stored authority. Knowing the owner’s address alone proves nothing.

| Operation | Required authority in the proposed library | While paused |
|---|---|---|
| `mint` after deployment | Stored owner | Blocked |
| `transfer`, `burn` | `from` | Blocked |
| `transfer_from`, `burn_from` | `spender` and sufficient live allowance | Blocked before allowance is spent |
| `approve` | Allowance owner | Allowed, including increases and revocations |
| `pause`, `unpause` | Authenticated `caller` equal to stored owner | Pause controls remain reachable; state transition must be valid |
| Balance, allowance, metadata, supply and pause queries | None | Readable |

Guards run on entry to the **module operation**, before it consumes an allowance, changes a balance, adjusts supply or emits an event. This also covers calls from private helpers. For `mint`, the wrapper authenticates the owner before entering the guarded operation; OpenZeppelin’s function attribute checks the pause first. That difference changes the first failure a caller sees. For forwarded operations the guard precedes the module’s own authorization checks. An unclassified new mutator, overlapping classifications or an attempt to export a private write primitive is invalid. A project that wants a total freeze must explicitly move `approve` into the guarded group. A project that wants revocations only needs a predicate on the requested allowance.

Composition must also protect accounting. OpenZeppelin warns that calling `Base::mint` directly can bypass supply, cap or voting updates. Its `Capped` extension requires `TotalSupply`; its `FungibleVotes` excludes both. Supply tracking adds a shared persistent write on mint and burn. These are choices of that library, not limits of Stellar. Soro should let a library declare dependencies, conflicts and the order of checks and updates, while keeping the underlying state private. A single public operation must not have a second, unguarded route to the same balances ([OpenZeppelin fungible composition](https://docs.openzeppelin.com/stellar-contracts/tokens/fungible/fungible)).

The same boundary matters in governance. OpenZeppelin leaves execution and cancellation policy to each governor. Its timelock example checks both the expected executor’s identity and its authorization. A generic `export` should reject an unresolved privileged operation rather than silently supply a public default. A proposed roles library should likewise distinguish a membership query from an operation that authenticates a role holder ([Governor](https://docs.openzeppelin.com/stellar-contracts/governance/governor), [timelock wiring](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/examples/fungible-governor-timelock/governor/src/governor.rs#L46-L149), [role macro semantics](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/packages/macros/src/lib.rs#L48-L99)).

## Conclusion

Judge Soro by what a reviewer can predict before running a contract. Can Alice’s offer settle against a stranger? Can a spender use an allowance created during a pause once trading resumes? Can a matching engine safely retry after receiving an unreadable receipt? These questions expose more about a language than a line-count comparison. In the designs above the answers are **yes, yes if the allowance is still live, and no**.

The best reason to choose Soro over a thinner Rust library is the ability to make omissions meaningful. An absent authorization leaves an entry open. An absent storage value needs an explicit interpretation. An absent pause decision makes a composition invalid. Each default follows the risk at that boundary, and each is visible where a reviewer needs it.
