# Soro semantics and verification

Use the [language reference](https://tomerweller.com/sorolang/language/syntax/) to look up
syntax and the [verification guide](verification.md) to reason about a
contract in Lean. The model starts from the compiler’s checked representation.
It is not a specification of the emitted WASM instruction stream.

| Question | Start here |
| --- | --- |
| In what order do expressions run? | [Execution and rollback](verification.md#execution) |
| What does the compiler track? | [Types and effects](verification.md#ir-and-effects) |
| Which requirements run on WASM? | [Native specifications](verification.md#native-specifications) · [Tests and generated transactions](https://tomerweller.com/sorolang/testing/) |
| What does a host operation mean in a proof? | [Interpreting Soroban](verification.md#interpreting-soroban) |
| How do I adapt the first proof? | [Companion modules](verification.md#adapt-the-example) |
| What can we prove about a token? | [Pausable token specification](verification.md#openzeppelin-fungible-token) |
| What has actually been checked? | [Evidence and scope](lean-manifest.md#evidence) · [Host comparisons](../correctness/README.md) |

To regenerate all models and check the companion files, follow the
[Lean runtime guide](../lean/README.md#run-the-checks).
