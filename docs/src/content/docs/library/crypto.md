---
title: Cryptography
---

```soro
contract Digest {
    pub view fn hash(text: String) -> Bytes32 {
        return sha256(bytes(text))
    }
}
```

`bytes(text)` converts the text to bytes for `sha256` to hash. `interop::to_xdr(text)` would include the encoded host value instead. Agree on the exact representation with the other party.

## Hashes and signatures

| Signature | Behavior |
| --- | --- |
| `builtin:sha256` | SHA-256 digest |
| `builtin:keccak256` | Keccak-256 digest |
| `verify_ed25519(Bytes32, Bytes, Bytes64) → void` | Public key, message, signature. Also accepts a `Bytes32` message. |
| `builtin:verify_secp256r1` | Uncompressed P-256 public key, message digest, signature |
| `builtin:verify_ml_dsa_65` | Public key, payload, signature, context |

The verification calls return void on success and trap on invalid signatures. They do not return a Boolean.

Signature verification and pairing operations are checked on the local Soroban host; see [verification scope](/verification/host/#domain-bounds-and-unmodeled-host-functions).

```soro example=soroban-examples/ml_dsa_account/ml_dsa_account.soro
```

## Curve operations

`P` denotes `Bytes64` for BN254 or `Bytes96` for BLS12-381. Do not mix point types in one addition. The host can reject invalid encodings even when lengths are correct.

| Signature | Behavior |
| --- | --- |
| `g1_add(P, P) → P` | Add G1 points |
| `g1_mul(P, u256) → P` | Multiply by a scalar |
| `g1_neg(P) → P` | Negate the affine Y coordinate of an uncompressed G1 encoding. Pairing checks curve and subgroup membership. |
| `builtin:bls_hash_g2` | Hash message with domain separation tag |
| `builtin:bls_pairing` | BLS12-381 multi-pairing check |
| `builtin:bn_g1_is_on_curve` | Check a BN254 G1 point (infinity is on the curve) |
| `builtin:bn_g1_msm` | Sum BN254 G1 points multiplied by the corresponding scalars. Both vectors must be nonempty and the same length. |
| `builtin:bn_pairing` | BN254 multi-pairing check |
| `builtin:bn_fr_mul` | BN254 scalar field multiplication |
| `builtin:bn_fr_add` | BN254 scalar field addition |
| `builtin:bn_fr_sub` | BN254 scalar field subtraction |
| `builtin:bn_fr_inv` | Multiplicative inverse in the BN254 scalar field |

## UltraKeccak verification

`examples/ultrahonk/ultrahonk.soro` implements the non-ZK, non-recursive
UltraKeccak verifier from Nethermind 0.1.1. It accepts a packed verification
key at deployment and verifies proofs against that immutable key. Check
`vk_bytes()` against the expected circuit before trusting an instance.
The port is experimental: at maximum depth, the reference can exhaust the
host budget where Soro returns a contract error.

The entry module checks encodings, derives transcript challenges and runs
sumcheck. It imports the relation polynomials, opening checks and constants.

```soro api=ultrahonk/verifier
```

```soro api=ultrahonk/relations
```

```soro api=ultrahonk/opening
```

```soro api=ultrahonk/constants
```

## Poseidon

`builtin:poseidon` applies the host permutation. Pass the state, field, width, exponent, full rounds, partial rounds, MDS matrix and round constants in that order.

`builtin:bls_mds3` and `builtin:bls_rounds3` load the bundled width-three BLS parameters. For a worked use, see `examples/soroban-examples/privacy_pools/privacy_pools.soro`.

`builtin:poseidon2` takes the internal matrix diagonal instead of the MDS matrix. For the width-four BN254 example in `examples/openzeppelin/confidential/compliant_token.soro`, `builtin:bn_diag4` supplies the diagonal and `builtin:bn_rounds4` supplies the round constants.

```soro
contract Permutation {
    pub fn run(state: [u256]) -> [u256] {
        return poseidon(state, 'BLS12_381', 3, 5, 8, 56, bls_mds3(), bls_rounds3())
    }
}
```
