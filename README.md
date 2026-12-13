# Soro

A small, statically typed language for writing Stellar smart contracts. Soro targets Soroban WebAssembly directly. Rust is the compiler implementation language, not an intermediate output.

```soro
contract Tallies {
    persistent totals[Address]: u32 key 'Counter'

    pub fn increment(user: Address, value: u32) -> u32 {
        auth user
        let next = (totals[user] ?? 0) + value
        totals[user] = next
        return next
    }
}
```

This is proposed syntax. The goal is to remove environment plumbing while keeping authorization, ledger lifetime, writes and external calls visible.

- [Language proposal and source comparisons](reports/Designing%20Soro%20for%20Stellar.md)
- [Compiler plan and acceptance criteria](PLAN.md)

Experimental. No production release yet.
