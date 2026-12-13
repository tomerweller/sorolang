
mod adapter {
    use soroban_sdk::{Bytes, BytesN, Env, Vec};
    mod verifier {
        soroban_sdk::contractimport!(file = "soro_ed25519.wasm");
    }
    fn client(e: &Env) -> verifier::Client<'_> {
        verifier::Client::new(e, &e.register(verifier::WASM, ()))
    }
    pub fn verify(e: &Env, message: &Bytes, key: &BytesN<32>, sig: &BytesN<64>) -> bool {
        client(e).verify(message, key, sig)
    }
    pub fn canonicalize_key(e: &Env, key: &BytesN<32>) -> Bytes {
        client(e).canonicalize_key(key)
    }
    pub fn batch_canonicalize_key(e: &Env, keys: &Vec<BytesN<32>>) -> Vec<Bytes> {
        client(e).batch_canonicalize_key(keys)
    }
}
