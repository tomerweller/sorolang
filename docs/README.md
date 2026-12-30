# The Soro Reference

[Read the published reference](https://tomerweller.com/sorolang/) · [Tile Mode brand guide](BRAND.md)

From the repository root with stable Rust, Node 24 and npm:

```sh
cd docs
npm ci
npm run check
npm run build
npm run preview
```

Open `/sorolang/` at the printed preview origin. `npm run dev` starts the
editing server; search uses the production Pagefind index. The build also
checks rendered links, assets, anchors and Soro highlighting. Restart after
changing external `.soro` files or compiler metadata. The scripts build
the CLI with Cargo and use the executable it reports. Set `SORO` to use a
specific binary and skip the build.

`npm run build` also writes `dist/llms.txt` and an `index.md` beside each
rendered article. Use `npm run preview` to inspect `/sorolang/llms.txt`.
The index links to published URLs; local copies have the same paths below
`dist/`. The exporter reads the rendered articles, including generated tables
and source examples. It labels them with the checkout's HEAD revision.
Keep `astro build --force`: Astro's content cache can otherwise reuse stale
inclusions after an external `.soro` file changes.

## Authoring

`npm run check` compares the testing guide's profile and verdict tables
with `soro --help verify`, and the first two columns of the host model table
with `soro --help model`. Keep one row per line in CLI order, without
embedded pipes. Include every `helper:` signature in `test-reference.md`,
even when another guide also uses it.

Write for Soroban developers. Start with the contract or the rule. Name the
actor (compiler, host, caller or prover) and use direct instructions. Skip
platform primers. Put defaults, exceptions and protocol limits together.

For a guide, give the working directory, command, expected result and one
useful failure or change. Reuse a checked contract and its companion test.
For a reference, give the signature, behavior and limits first. Introduce
proofs after host tests. Distinguish recorded requests from credentials,
observed behavior from proofs, and modeled claims from unmodeled ones.

Edit Markdown in `src/content/docs/` and register pages in `astro.config.mjs`.
Write site links as `/language/storage/`; the remark plugin adds the project
prefix. The same plugin expands source inclusions before syntax highlighting.

Use these fenced-code info strings:

| Info string | Meaning |
| --- | --- |
| `soro` | Compile a contract, or execute it if it contains top-level tests. |
| `soro example=soroban-examples/counter/counter.soro` | Empty fence: include and verify a file relative to `examples/`. |
| `soro template` | Empty fence: include and run the scaffold used by `soro new`. |
| `soro example=tallies/tallies.test.soro` | Empty fence: run the included companion with the preceding contract. |
| `soro compile_fail missing return` | Require compilation to fail with the stated diagnostic. |
| `soro companion` | Save as `main.test.soro` and run alongside the preceding unannotated Soro contract. |
| `soro api=soro/pause` | Empty fence: list module declarations and public signatures. For `use` fragments, include local function signatures too. |

The [formal verification tutorial](src/content/docs/verification/index.md) uses the
same checks as the `proofs` CI job (`python3 tests/verify_ci.py` with Certora Prover 8.22.0-soro.4).
`npm run check` checks Soro examples, not Certora proofs.

`npm run check` also runs the Soro examples in the root and conformance READMEs.
Use `soro companion=tallies/tallies.soro` on a test fence to run it against
`examples/tallies/tallies.soro` without duplicating the contract in the guide.
`scripts/sources.mjs` reads APIs from `packages/` and `stdlib/stellar/`.
The CLI table comes from `soro --help`. In Markdown, write inline code
`builtin:sha256` or `helper:ledger` to insert signatures from `soro --help builtins`
or `soro --help testing`. Document generic and overloaded compiler operations
by hand when the CLI lists only a name. In library signature tables, include
the return type on every overload, even when several share a row.
Checks require coverage of the compiler and test runner inventories.
They do not check the meaning of prose.
`src/soro.tmLanguage.json` supplies the TextMate grammar. The site adds
compiler-derived built-in scopes and Tile Mode token colors for both themes.

## Updating Soro vs. Rust

Follow the [full comparison refresh](../conformance/README.md#refresh-the-comparison).
`report.py` updates the Stellar traces. Pass the same `--run` ID to `replay.py`
and `status.py` to update the cross-suite results and root README from both
replay journals. Commit the snapshots together.
The site builds from these files without fetching upstream code.
The [warm rebuild snapshot](../conformance/build_times.json) is measured
[separately](../conformance/README.md#contract-build-times) on an idle workstation.
The five Rust examples are from Stellar's Apache-2.0-licensed
[soroban-examples](https://github.com/stellar/soroban-examples); the JSON
records the revision, and the site links to the corresponding sources.

## Publishing

Pull requests run **Soro Reference** independently for fast feedback.
On `main`, CI calls the same workflow after tests, proofs, differential
checks, benchmarks and protocol replay pass. The [verification page](src/content/docs/verification/status.mdx)
uses results from those jobs and links to their commit and run. Local and PR
previews show no pass claims. To republish, run **CI** on `main`.
Only the deployment job uses Pages write permissions. GitHub Pages serves
this project under `/sorolang/`.
