# Writing contracts

Start with [Tallies](docs/src/content/docs/tallies.md) and its
[source and tests](examples/tallies/). For expanded examples and signatures
use the [Markdown index](https://tomerweller.com/sorolang/llms.txt) or
`docs/dist/llms.txt` after a docs build. Check the revision against your
checkout. The policies below apply to contributions to Soro.

# Compatibility

Soro is experimental. Backward compatibility is not a priority. Prefer a
smaller, clearer design over compatibility aliases or shims. When changing
an API or syntax, update affected libraries, examples, tests and documentation.

Use the [change-specific checks](tests/README.md#choose-local-checks) before
pushing. Put example tests in adjacent `.test.soro` files so CI discovers them.

# Contract ports

Require behavioral parity and no cost regressions against the pinned upstream
contract before merging a port or a change to one. Compare the published ABI
and contract-spec metadata. Run both WASMs with the same host, protocol,
initial state and inputs. Check results, errors, authorization, ordered events,
storage, TTLs and rollback, including failure paths and worst-case workloads.

Keep reproducible differential tests that fail on mismatches or higher costs
for any individual operation. Compare metered CPU, memory, ledger I/O and
applicable fees and rent. Preserve upstream resource limits and cost tests.
Report the reference revision, commands and per-operation results in the PR.

Fix discrepancies in the port, language or compiler. Never hide regressions
with averages, weaker checks, skipped cases or a slower reference build.
Do not silence any parity issue, including a known mismatch, without explicit
user permission for that specific exception. This includes allowlists,
expected deltas, skip filters and weaker gates. Diagnostic snapshots document
differences; they never authorize a passing result.
Follow the [specific decisions and evidence requirements](conformance/PARITY.md).
Report approved outcomes separately from exact matches. A changed pin,
scenario or outcome requires fresh review; missing evidence fails.
If parity cannot be demonstrated, report the blocker and leave the PR open.

# Disk use

Builds and proofs here can use tens of gigabytes. Clean up your own work:

- Put scratch output in one new directory per task and remove it when the task
  ends, including after a failure. Do not reuse `target/` for ad hoc files.
- In scripts, build disposable workspaces with `scratch` and `build_dirs` from
  [conformance/scratch.py](conformance/scratch.py). Setting only
  `CARGO_TARGET_DIR` can leave intermediate files elsewhere.
- Remove a worktree with `git worktree remove` once its branch is merged or
  abandoned. First save uncommitted work and any evidence in ignored files.
- Archive evidence as journals, logs, reports, patches and input hashes. Never
  copy a whole `target/` directory or other compiler output.

Other agents may be using the same checkout. Never delete a directory you did
not create without checking that it is idle and holds no unique work.

# Merging changes

All repository changes must go through a pull request. Work on a branch and
never push directly to `main`, including for documentation-only changes.

Automatically merge your PR once all applicable GitHub Actions checks pass
for its latest commit. No separate operator approval is needed. If a check
fails, fix it on the PR branch and wait for the new commit's checks. Never
bypass required reviews or branch protections.

# Writing for readers

Write documentation, READMEs, release notes, and other written materials for
readers who haven't seen the project plan. Describe the feature, its status,
or its limitations directly. Avoid internal milestone names, phase numbers,
and tracking labels unless they matter to the reader. If they do, explain
what they mean on first use.

For example, write “Soro is experimental and targets Soroban protocol 30
only” rather than referring to the “M8 prototype.”
