---
title: The Soro Reference
sidebar:
  label: Overview
description: Write statically typed Stellar smart contracts that compile directly to Soroban WebAssembly.
---

Soro is a small, statically typed language for Stellar smart contracts. The compiler emits Soroban WebAssembly directly.

<mark>Experimental</mark> &nbsp; M8 prototype · Protocol 30 by default · Not audited for production

## A counter per account

```soro example=tallies.soro
```

`total` reads a balance without changing it. `increment` requires the user's authorization, adds the requested value and saves the result. Each address has its own entry.

**[Build your first contract →](/start/)**

## Find a feature

| I want to… | Read |
| --- | --- |
| Understand a declaration | [Syntax](/language/syntax/), [types](/language/types/), [functions](/language/functions/) |
| Compute a value | [Expressions](/language/expressions/), [pattern matching](/language/data/), [collections](/language/collections/) |
| Change ledger state | [Storage and TTL](/language/storage/), [authorization](/language/auth/), [events and errors](/language/events/) |
| Reuse a contract | [Cross-contract calls](/language/calls/), [modules](/language/modules/) |
| Look up a signature | [Built-ins](/library/builtins/), [collection APIs](/library/collections/), [cryptography](/library/crypto/) |
| Add a token or administrator | [Tokens](/library/tokens/), [access control](/library/access/), [accounts and compliance](/library/accounts/) |

This edition describes the compiler in this checkout. The design proposal also discusses future syntax.
