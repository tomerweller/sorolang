# Groth16 verifier examples

Choose the verifier matching the curve used to produce the proof. Both expose
`verify_proof(verification_key, proof, public_inputs) -> bool`.

| Curve | G1 / G2 sizes | Contract and test vectors |
| --- | --- | --- |
| BLS12-381 | 96 / 192 bytes | [Contract](bls12_381.soro) · [Tests](bls12_381.test.soro) |
| BN254 | 64 / 128 bytes | [Contract](bn254.soro) · [Tests](bn254.test.soro) |

From the repository root:

```sh
soro test examples/soroban-examples/groth16/bls12_381.soro
soro test examples/soroban-examples/groth16/bn254.soro
```

The `ic` vector needs one more point than the number of public inputs. A
length mismatch raises `MalformedVerifyingKey`. The verifier accumulates the
public inputs against those points and returns the pairing check. Invalid
point encodings can fail at the host boundary. The caller selects the key:
the verification result is relative to that key, not an assertion that the
key belongs to an intended circuit. See the [Privacy Pools caller](../privacy_pools/privacy_pools.soro).
