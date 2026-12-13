# The Soro Reference

[Read the published reference](https://tomerweller.com/sorolang/) · [Ledger Ink brand guide](BRAND.md)

From the repository root with stable Rust, Node 24 and npm:

```sh
cargo build --locked
cd docs
npm ci
npm run check
npm run build
npm run preview
```

Open `/sorolang/` at the printed preview origin. `npm run dev` starts the
editing server; search uses the production Pagefind index. The build also
checks rendered links, assets, anchors and Soro highlighting. Restart after
changing external `.soro` files or compiler metadata. Set `SORO` to use a
different CLI binary.

## Authoring

Edit Markdown in `src/content/docs/` and register pages in `astro.config.mjs`.
Write site links as `/language/storage/`; the remark plugin adds the project
prefix. The same plugin expands source inclusions before syntax highlighting.

Use these fenced-code info strings:

| Info string | Meaning |
| --- | --- |
| `soro` | Compile a contract, or execute it if it contains top-level tests. |
| `soro example=counter.soro` | Empty fence: include and verify a file relative to `examples/`. |
| `soro compile_fail missing return` | Require compilation to fail with the stated diagnostic. |
| `soro fragment` | Incomplete syntax only. Complete contracts are rejected in fragments. |
| `soro companion` | Save as `main.test.soro` and run alongside the preceding unannotated Soro contract. |
| `soro api=Pause` | Empty fence: list declarations from a bundled module, not a standalone contract. |
| `lean4 example=tallies.spec.lean` | Empty fence: include the companion proof relative to `examples/` verbatim. |

The [formal verification tutorial](src/content/docs/verification/index.md) uses the
same proof as the `proofs` CI job. From the repository root, run
`python3 lean/check.py` with Lean 4.36.0 on `PATH` to check it. `npm run check`
checks Soro examples, not Lean proofs.

`npm run check` also runs the root README's Soro examples.
`scripts/sources.mjs` calls `soro modules` to read the compiler's module
registry. Rebuild the CLI after changing the registry. It scans the `ir`
and `test_runner` Rust modules, including submodules, for built-in names
and test helpers.
Document each test helper in `testing.md` with an inline code signature.
Update the extraction patterns if the compiler formats change.
The API check covers presence, not the semantics of handwritten prose.
`src/soro.tmLanguage.json` supplies the TextMate grammar. The site adds
compiler-derived built-in scopes and Ledger Ink token colors for both themes.

## Updating Soro vs. Rust

Follow the [benchmark instructions](../conformance/README.md) to rebuild
the pinned modules and run `python3 conformance/report.py` from the repository
root. Commit the resulting `conformance/RESULTS.md`, `conformance/benchmarks.json`,
README table and Rust examples license together. CI regenerates and compares
these files. The site builds from this snapshot without fetching upstream code.
The five Rust examples are from Stellar's Apache-2.0-licensed
[soroban-examples](https://github.com/stellar/soroban-examples); the JSON
records the revision, and the site links to the corresponding sources.

## Publishing

The **Soro Reference** workflow compiles the CLI, checks the examples and
builds the static site on pull requests and pushes to `main`. Only the
deployment job has Pages write permissions. GitHub Pages uses GitHub Actions
as its source; the account domain serves this project under `/sorolang/`.
