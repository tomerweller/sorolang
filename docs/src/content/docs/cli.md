---
title: CLI reference
---

`soro new DIR` creates a new directory with a counter and a test. It fails if the directory already exists. Commands that accept a `.soro` file default to `main.soro` in the current directory.

## Build

```sh
soro check examples/counter.soro
soro build examples/counter.soro
soro build examples/counter.soro --protocol 28
soro build examples/counter.soro --out target/counter.wasm
```

`check` compiles through WebAssembly emission without writing the module. `build` writes or replaces the sibling `.wasm` file and prints its size. Use `--out` to write to a different `.wasm` path in an existing directory. The default target is 30. The only other supported target is 28 for older hosts. Supply the filename before the build flags. Target selection does not add missing host functions to an older network.

## Develop

`soro modules` lists each bundled member's short name, repository-relative source file and qualified import path as tab-separated columns.

| Command | Behavior |
| --- | --- |
| `soro test [FILE]` | Run inline tests and the optional sibling `.test.soro` suite on the embedded host. Pass the contract file. [No test blocks](/testing/#test-discovery) is an error. |
| `soro fmt [FILE]` | Reindent in place using four spaces after verifying identical compiled bytes. |
| `soro analyze [FILE]` | Print inferred effects, including effects inherited from helpers. |

## Formal verification

These commands write to standard output and do not invoke Lean. Use Lean 4.36.0 to [check a proof](/verification/).

| Command | Output |
| --- | --- |
| `soro emit-lean [FILE]` | Standalone model with the host definitions included. |
| `soro lean-host` | Shared module source. Save as `SoroHost.lean` and compile once per compiler revision. |
| `soro emit-lean FILE --shared` | Model importing `SoroHost`. Give the filename before `--shared`. Use this for [linked contracts](/verification/host/#external-contracts). |
| `soro lean-assumptions [FILE]` | Static inventory of assumptions and dependencies across all branches, including external calls and required interpretations. |

## Read an error

`check` and `build` report source diagnostics as `file:line:column: message` and exit unsuccessfully. For example, `missing return` points to a value-returning function whose body ends without a result. Errors in expanded modules can point to the importing declaration.
