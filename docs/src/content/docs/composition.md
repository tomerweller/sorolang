---
title: Contract composition
description: Choose between modules, shared source and cross-contract calls. Control which methods callers can reach and where authorization and policy checks run.
---

Start with the operations callers need. For each one, decide who owns the state it changes, who can authorize it, and which checks must run every time. Those decisions tell you what belongs in a reusable component and what belongs in the contract that assembles it.

## Choose how to reuse code

| When you need… | Use | What callers can reach |
| --- | --- | --- |
| A component with its own state and helpers | `module control = "soro/pause"()` | Only the methods you export or call through your own public functions |
| Declarations that share the surrounding contract's names | `use "./helpers"` | Every `pub` function in the imported source becomes an entry point in that scope |
| A service deployed at another address | An `interface` and `call` | The other contract keeps its own public API and storage |

`module` and `use` compile into the same WASM contract. A module file contains a `contract` declaration; a `use` file contains members without the wrapper. You can write either in a neighboring `.soro` file and import it with a relative path. Use a [cross-contract call](/language/calls/) when the state should live at a separate address. Declaring an interface checks your call against the declared signature; it does not verify the deployed implementation.

## Give each component a job

Consider an event registration contract. The organizer can close and reopen registration. Attendees can register themselves and must still be able to cancel when registration is closed.

The [pause module](https://github.com/tomerweller/sorolang/blob/main/packages/soro/pause.soro) already stores an administrator and a switch, and requires the administrator's authorization to change it. Let that module handle the switch. The registration contract owns the attendee list and decides which operations the switch affects.

Copy `packages/soro/pause.soro` into the same path in your project. Save this contract and its test as `main.soro` and run `soro test`.

```soro
contract Registration {
    errors { Closed = 1 }
    persistent attendees[Address]: Unit
    module control = "soro/pause"()
    policy control { always: pause, unpause }
    export pause, unpause from control

    init(organizer: Address) { control.init(organizer) }

    pub fn register(attendee: Address) {
        check !control.paused() else Closed
        auth attendee
        write attendees[attendee] = unit
    }
    pub fn cancel(attendee: Address) {
        auth attendee
        delete attendees[attendee]
    }
    pub view fn registered(attendee: Address) -> bool {
        return present(attendees[attendee])
    }
}

test "closing registration still permits cancellations" {
    let attendee = env::address(2)
    env::init(env::address(1))
    env::mock_auth()
    assert register(attendee) == unit
    assert pause() == unit
    assert env::fails(register(env::address(3))) == env::error(1)
    assert registered(env::address(3)) == false
    assert cancel(attendee) == unit
    assert registered(attendee) == false
}
```

The organizer calls `pause` and `unpause` directly because the parent exports them. The parent calls `control.paused()` in an expression without publishing a `paused` entry point. To let clients query the switch too, add `paused` to the export list.

## Put checks where they apply

**Use a policy for a rule shared by module operations.** Classify every public non-view method except the constructor, including methods you keep internal. `always` adds no parent guard. The module's own authorization still runs. A `when` rule checks a zero-argument view predicate before the method runs, whether called locally or through an export.

**Use an ordinary function for checks that depend on arguments or execution order.** In `Registration`, `register` and `cancel` belong to the parent. A policy on `control` cannot guard either function. The explicit check in `register` makes it clear why closing registration still permits cancellation.

**Choose between forwarding and wrapping.** Export a method when callers should get the module's behavior directly. When the parent must do more, write a public function that calls the module and leave the underlying method unexported. Otherwise callers might have a second route that skips the parent's checks.

For initialization, storage keys, method groups and policy syntax, see [Modules and policies](/language/modules/).

## Worked example: OpenZeppelin voting token

Suppose a transfer must check both accounts, respect a pause switch and move voting power with the tokens. OpenZeppelin's allowlist and voting extensions both define `transfer`. Importing both with `use` would give the contract two functions with the same name.

Give the allowlist the public entry point. Put the voting implementation behind a module alias so it can keep balances and voting units in sync. Apply the pause rule to the module's movement methods.

```soro example=composition/governance.soro
```

`use "openzeppelin/fungible_allowlist"` brings the [allowlist implementation](https://github.com/tomerweller/sorolang/blob/main/packages/openzeppelin/fungible_allowlist.soro) into the contract. It expects a module named `token` and a function named `authorize`. The parent supplies both. The constructor adds the owner to the list and starts with zero supply. The owner can then mint to listed accounts.

Follow a call to `transfer`:

1. The allowlist checks the sender and the underlying address of the muxed recipient. It calls `token.transfer` with the original recipient, preserving the muxed ID.
2. The `policy token` guard checks `!paused()` before entering the module. If the recipient is unlisted and the contract is paused, the membership check fails first.
3. The [voting module](https://github.com/tomerweller/sorolang/blob/main/packages/openzeppelin/voting_fungible.soro) calls the ledger, which requires the sender's authorization and moves the balance. It then moves voting units and updates checkpoints for the affected delegates. A failure rolls back the invocation.

The inner fungible ledger declares the `SEP41` group. The voting module exposes individual methods, so the parent names the queries and voting operations it wants to forward. The allowlist supplies `approve`, transfers and burns. Exporting those methods from `token` too would create duplicate entry points. The parent uses `token.get_owner()` to check who may manage membership. The separate `auth operator` requires that account to authorize the change.

## Test the assembled contract

The compiler checks that every module operation requiring a policy has one. It cannot decide whether the rules express your intent. Test through the public API:

- Exercise both an operation that should fail and one that should still succeed under the same restriction.
- Check which account was asked to authorize each operation. A role or membership lookup alone does not establish authorization.
- Check all related state after a successful change and after a failure. For example, a rejected delegated burn must leave both the balance and the allowance intact.

Run `soro test examples/composition/governance.soro` from the repository root and read the [companion tests](https://github.com/tomerweller/sorolang/blob/main/examples/composition/governance.test.soro). For a contrasting example that forwards the standard token methods and wraps only issuance, see the [capped token](/library/extensions/#capped-token).
