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

`bytes(text)` hashes the text bytes in this example. `to_xdr(text)` would include the encoded host value instead. Agree on the exact representation with the other party.

## Hashes and signatures

| Signature | Behavior |
| --- | --- |
| `sha256(Bytes) → Bytes32` | SHA-256 digest |
| `keccak256(Bytes) → Bytes32` | Keccak-256 digest |
| `verify_ed25519(Bytes32, Bytes, Bytes64)` | Public key, message, signature. Also accepts a `Bytes32` message. |
| `verify_secp256r1(Bytes65, Bytes32, Bytes64)` | Uncompressed P-256 public key, message digest, signature |
| `verify_ml_dsa_65(Bytes1952, Bytes32, Bytes3309, Bytes)` | Public key, payload, signature, context |

The verification calls return void on success and trap on invalid signatures. They do not return a Boolean.

In a Lean proof, [state which signature results you assume](/verification/host/#cryptography-and-wire-values). Missing facts and invalid signatures have different outcomes.

```soro example=ml_dsa_account.soro
```

## Curve operations

`P` denotes `Bytes64` for BN254 or `Bytes96` for BLS12-381. Do not mix point types in one addition. The host can reject invalid encodings even when lengths are correct.

| Signature | Behavior |
| --- | --- |
| `g1_add(P, P) → P` | Add G1 points |
| `g1_mul(P, u256) → P` | Multiply by a scalar |
| `g1_neg(P) → P` | Negate the affine Y coordinate of an uncompressed G1 encoding. Pairing checks curve and subgroup membership. |
| `bls_hash_g2(Bytes, Bytes) → Bytes192` | Hash message with domain separation tag |
| `bls_pairing(Vec<Bytes96>, Vec<Bytes192>) → bool` | BLS12-381 multi-pairing check |
| `bn_pairing(Vec<Bytes64>, Vec<Bytes128>) → bool` | BN254 multi-pairing check |
| `bn_fr_mul(u256, u256) → u256` | BN254 scalar field multiplication |
| `bn_fr_add(u256, u256) → u256` | BN254 scalar field addition |
| `bn_fr_sub(u256, u256) → u256` | BN254 scalar field subtraction |
| `bn_fr_inv(u256) → u256` | Multiplicative inverse in the BN254 scalar field |

## Poseidon

`poseidon(Vec<u256>, Symbol, u32, u32, u32, u32, Vec<Val>, Vec<Val>) → Vec<u256>` applies the host permutation. Pass the state, field, width, exponent, full rounds, partial rounds, MDS matrix and round constants in that order.

`bls_mds3() → Vec<Val>` and `bls_rounds3() → Vec<Val>` load the bundled width-three BLS parameters. For a worked use, see `examples/privacy_pools.soro`.

`poseidon2(Vec<u256>, Symbol, u32, u32, u32, u32, Vec<Val>, Vec<Val>) → Vec<u256>` takes the internal matrix diagonal instead of the MDS matrix. For the width-four BN254 example in `examples/openzeppelin/compliant_token.soro`, `bn_diag4() → Vec<Val>` supplies the diagonal and `bn_rounds4() → Vec<Val>` supplies the round constants.

```soro
contract Permutation {
    pub fn run(state: Vec<u256>) -> Vec<u256> {
        return poseidon(state, 'BLS12_381', 3, 5, 8, 56, bls_mds3(), bls_rounds3())
    }
}
```
