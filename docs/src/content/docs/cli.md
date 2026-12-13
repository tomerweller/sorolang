---
title: CLI reference
---

`soro new DIR` creates a new directory with a counter and a test. It fails if the directory already exists. Commands that accept a `.soro` file default to `main.soro` in the current directory.

## Build

```sh
soro check examples/counter.soro
soro build examples/counter.soro
soro build examples/counter.soro --protocol 28
```

`check` compiles through WebAssembly emission without writing the module. `build` writes or replaces the sibling `.wasm` file and prints its size. The default target is 30. The only other supported target is 28 for older hosts. Supply the filename before `--protocol`; only `build` accepts the flag. Target selection does not add missing host functions to an older network.

## Develop

| Command | Behavior |
| --- | --- |
| `soro test [FILE]` | Run top-level [tests](/start/#write-a-test) on the embedded host. No blocks is an error. |
| `soro fmt [FILE]` | Reindent in place using four spaces after verifying identical compiled bytes. |
| `soro analyze [FILE]` | Print inferred effects, including effects inherited from helpers. |
| `soro emit-lean [FILE]` | Print a Lean model. Use `soro emit-lean FILE --shared` to import a shared host model. |
| `soro lean-host` | Print the shared Lean host definitions. |
| `soro lean-assumptions [FILE]` | List the model’s assumptions. See `spec/verification.md` for how to check a companion proof. |

## Read an error

`check` and `build` report source diagnostics as `file:line:column: message` and exit unsuccessfully. For example, `missing return` points to a value-returning function whose body ends without a result. Errors in expanded modules can point to the importing declaration.
