---
title: Migrating Soro syntax
description: Update existing contracts, source packages and companion tests to use explicit ledger writes, named fields and namespaced helpers.
---

Update imported source packages and their callers together. Start with `soro check main.soro`, then run `soro test main.soro` to include `main.test.soro`. The formatter checks compiled output, so run `soro fmt main.soro` **after** the source compiles.

## Make storage effects explicit

Replace `balances[user] ?? 0` with `read_or(balances[user], 0)`. Replace a bare storage assignment with `write balances[user] = value`. Keep `let` for immutable locals.

Check the grouping of every old fallback. In `balance ?? 0 + amount`, the addition ran only when `balance` was missing. To credit **every** deposit, put the addition outside `read_or`. To preserve a computed fallback, put the calculation inside its second argument.

```soro
contract Credits {
    persistent balances[Address]: i128 key 'Balance'
    error InvalidAmount = 1

    pub fn deposit(user: Address, amount: i128) -> i128 {
        auth user
        check amount > 0i128 else InvalidAmount
        let next = read_or(balances[user], 0i128) + amount
        write balances[user] = next
        return next
    }
}
test "credits an existing balance" {
    let user = env::address(1)
    env::mock_auth()
    assert deposit(user, 5i128) == 5i128
    assert deposit(user, 3i128) == 8i128
    assert env::fails(deposit(user, 0i128)) == env::error(InvalidAmount)
}
```

`read_or` takes a [storage location](/language/storage/), not an `Option<T>`. Use `match` for options. Parenthesize a required read before projecting a field: `(require config else Missing).limit`.

For an upgrade, preserve storage classes, key encodings and index order. Renaming a slot with an implicit key changes its ledger key. Use an explicit `key` to retain the old encoding. `extend instance(...)` targets the instance and contract code, so `instance` cannot name a slot.

## Update records and control flow

Name record fields in declaration order. To replace just a few fields, finish the argument list with `..base`, where `base` is a local or parameter of that record type. Function arguments and tuple structs remain positional.

```soro
contract Orders {
    const LIMIT = 1_000i128
    error Missing = 1
    error TooLarge = 2
    enum Status { Open, Closed }
    struct Order { id: u32, amount: i128, status: Status }

    pub view fn close(order: Order, amount: Option<i128>) -> Order {
        if order.status == Status.Closed { return order }
        let n = match amount { Some(value) => value, None => fail Missing }
        check n <= LIMIT else TooLarge
        return Order(amount: n, status: Status.Closed, ..order)
    }
}
test "closes once" {
    let open = Order(id: 7, amount: 3i128, status: Status.Open)
    let closed = Order(id: 7, amount: 4i128, status: Status.Closed)
    assert close(open, 4i128) == closed
    assert close(closed, unit) == closed
    assert env::fails(close(open, unit)) == env::error(Missing)
}
```

In tests, `unit` encodes an absent option. In contract code, construct it with `none::<i128>()`, or `none()` when a declared parameter or return type supplies the type.

- Separate statements with a newline or `;`. Keep the opening `(` on the call line. Parameter and argument lists accept trailing commas.
- Use `else if` and early returns for conditional exits. Every path in a value-returning function must return a value. Use `fail ErrorName` or `fail trap` in a value branch instead of a helper that returns a dummy value.
- Write a void call as a statement. Use `_ = expression` when intentionally discarding a result. `Unit` is a value; a void result cannot be bound with `let`.
- Match numeric enums and options exhaustively. Change `Tagged => ...` to `Tagged(..) => ...` when ignoring a payload, or bind every field. See [records and matching](/language/data/).
- Replace private `<T: Ordered>` helpers with functions using concrete types. Built-ins still accept type arguments, such as `empty_vec::<Address>()`.

## Check literals and arithmetic

Unsuffixed integers are `u32`, including hexadecimal literals. Add a suffix for other widths, such as `0xffu128`. Use a signed suffix for negative literals. Negating a signed minimum traps, as does division by zero. `%` returns a remainder with the sign of the dividend. See [operator precedence](/language/expressions/#precedence).

Strings now interpret escapes. Write `\\` for a literal backslash, `\"` for a quote and `\n` for a line break.

```soro
contract Batches {
    pub view fn remainder(n: i32) -> i32 { return n % 0x10i32 }
    pub view fn label() -> String { return "batch \"A\"\n" }
}
test "signed remainder and escapes" {
    assert remainder(-17i32) == -1i32
    assert label() == "batch \"A\"\n"
}
```

## Check names and module boundaries

Use `host::upgrade(hash)` and `host::deploy(hash, salt, args)` for host operations. A public method may still be named `upgrade` or `deploy`. Keep `call Interface(target).method(...)` for [external calls](/language/calls/). Check for local names that conflict with statements, host values or built-ins.

Declare a module's dependencies inside that module. A `use` file still shares its caller's scope. The signers module now imports the account types itself; remove a redundant sibling import when using it.

`SEP41` is an ordinary export group declared by the fungible packages. Custom packages that export it must declare it too. A policy may classify a group such as `RoleOperations` if every member is a public non-view operation. Remove any duplicate individual rules. [Policy coverage](/language/modules/#classify-operations) still includes unexported public mutations.

## Move test helpers into `env::`

Prefix host helpers and test constructors: `mock_auth()` becomes `env::mock_auth()`, `vec(...)` becomes `env::vec(...)`, and `fails(call)` becomes `env::fails(call)`. Leave calls to contract entry points unqualified. For example, `deploy(...)` calls your contract and `env::deploy(...)` installs another contract for a test.

Replace the first-step `profile("internal")` with `test "name" with internal { ... }`. Fixtures may precede or follow tests in the companion file. Put `protocol 28` or `protocol 30` before the first test or fixture if selecting a target explicitly. See [testing contracts](/testing/#test-only-fixtures) for a complete example.
