# Correctness gates C1–C10

Freeze feature development while testing the compiler. Compare explicitly paired programs on the same pinned Soroban host, initial ledger, invocation and authorization context, with sufficient resources. Cost is a separate dimension. Agreement on a finite corpus is not universal equivalence. A mathematical proof applies only to its stated semantics, inputs and trusted assumptions.

| Gate | Acceptance criterion |
|---|---|
| C1 | Compare canonical outcomes, storage changes, lifetimes, authorization trees, events and invocation traces after every invocation. Include failures and rollback; distinguish contract rejection from host errors. |
| C2 | Run at least 1,000,000 generated arithmetic and ABI cases. Include signed and unsigned boundaries, small/object transitions, overflow and invalid division. |
| C3 | Run at least 100,000 generated stateful operation sequences against a mathematical model and both WASM implementations. Compare after every operation, including rejected transitions. |
| C4 | Exercise positive and negative authorization, principal and argument binding, scoped and nested authorization, expiry and replay. Include enforced credentials, not just recording mode. |
| C5 | Generate at least 10,000 paired programs independently of compiler IR; compile both sides and compare executions. Preserve seeds and failing programs. |
| C6 | Detect 100% of curated critical semantic mutations. Require a passing baseline, a compiling mutant and a failing behavioral assertion; build errors do not count. |
| C7 | Target differential conformance for every supported protocol in CI. Pin SDK, host, reference sources, toolchain and protocol. [Current coverage](README.md) is protocol 30; protocol 28 remains a gap. |
| C8 | Check machine proofs for integer representation and checked arithmetic. Report rule scope, assumptions and unproved primitives. |
| C9 | Independently validate actual emitted instructions against specified source semantics for a defined subset. Reject unsupported instructions and altered artifacts. |
| C10 | Independent review of a frozen commit with findings, remediation, retest and no unresolved critical correctness defects. Compiler authors cannot self-approve. |

## Reporting policy

Record exact commands, seeds, counts, versions, coverage limits, and intentional differences. Reproduce failures using a case ID, minimize where practical and add fixed regression cases. Do not suppress differences in observable behavior, silently skip unavailable fixtures or count repeated invocations as distinct generated programs. Separate the pinned Rust examples from language semantics; where they intentionally differ, test both expectations. A green run is evidence for the cases executed, not proof for other contracts or protocol versions.
