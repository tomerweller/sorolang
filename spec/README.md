# Soro semantics and verification

Use the [language reference](https://tomerweller.com/sorolang/language/syntax/) to look up
syntax and the [verification guide](verification.md) to understand how Soro extracts
guarantees and verifies compiled Soroban WebAssembly directly with Certora Prover 8.22.0-soro.1.

| Question | Start here |
| --- | --- |
| Which public arguments can enter a contract? | [Public argument validation](arguments.md) |
| Which requirements run on WASM and in Certora? | [Guarantees and Certora verification](verification.md) · [Tests and generated transactions](https://tomerweller.com/sorolang/testing/) |
| What does Certora 8.22.0 model vs. leave host-checked? | [Host assumptions](https://tomerweller.com/sorolang/verification/host/) |
| How do I run the verification suite? | [Test suites](../tests/README.md#choose-local-checks) · [Correctness checks](../correctness/README.md) |
