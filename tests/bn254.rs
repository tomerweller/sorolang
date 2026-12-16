use soroban_sdk::{
    BytesN, Env, Error, IntoVal, Symbol, U256, Val, Vec,
    crypto::bn254::{Bn254Fr, Bn254G1Affine},
    vec,
};

#[test]
fn g1_host_operations_match_sdk() {
    let src = r#"contract Curve {
        pub view fn curve(p: Bytes64) -> bool { return bn_g1_is_on_curve(p) }
        pub view fn msm(p: Vec<Bytes64>, s: Vec<u256>) -> Bytes64 { return bn_g1_msm(p, s) }
    }"#;
    for protocol in [28, 30] {
        let e = Env::default();
        let wasm = soro::compile_for_protocol(src, protocol).unwrap();
        let id = e.register(wasm.as_slice(), ());
        let curve = Symbol::new(&e, "curve");
        let msm = Symbol::new(&e, "msm");
        let point = |y| {
            let mut b = [0; 64];
            b[31] = 1;
            b[63] = y;
            BytesN::from_array(&e, &b)
        };
        let g = point(2);
        let sdk = e.crypto().bn254();
        for p in [g.clone(), point(3), BytesN::from_array(&e, &[0; 64])] {
            assert_eq!(
                e.invoke_contract::<bool>(&id, &curve, (&p,).into_val(&e)),
                sdk.g1_is_on_curve(&Bn254G1Affine::from_bytes(p))
            );
        }
        let a = U256::from_u32(&e, 2);
        let b = U256::from_u32(&e, 3);
        let pg = Bn254G1Affine::from_bytes(g.clone());
        let expected = sdk.g1_msm(
            vec![&e, pg.clone(), pg],
            vec![&e, Bn254Fr::from(a.clone()), Bn254Fr::from(b.clone())],
        );
        let points = vec![&e, g.clone(), g.clone()];
        let scalars = vec![&e, a.clone(), b];
        assert_eq!(
            e.invoke_contract::<BytesN<64>>(&id, &msm, (&points, scalars).into_val(&e)),
            expected.to_bytes()
        );
        let fails = |name: &Symbol, args: Vec<Val>| {
            assert!(
                e.try_invoke_contract::<Val, Error>(&id, name, args)
                    .is_err()
            );
        };
        fails(&curve, (BytesN::from_array(&e, &[255; 64]),).into_val(&e));
        fails(&curve, (BytesN::from_array(&e, &[0; 63]),).into_val(&e));
        fails(
            &msm,
            (Vec::<BytesN<64>>::new(&e), Vec::<U256>::new(&e)).into_val(&e),
        );
        fails(&msm, (points, vec![&e, a.clone()]).into_val(&e));
        fails(&msm, (vec![&e, point(3)], vec![&e, a]).into_val(&e));
    }
}
