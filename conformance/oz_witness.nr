// Test-only derivation in a disposable copy of OZ's lib. Array order follows
// each unmodified main.nr, including the private witness prefix.
#[test]
fn token_witnesses() {
    let addr = 0x1997b0390a25f684e91575771f4c3ca72ac8f20f45a462838ea918bbe8c4e19c;
    let acct = 0x1d3b0901201ea22ad61ed4600b49dee57bb73369bf07bdeab17cbf0e54debd4f;
    // Ed25519 [1;32] strkey split into little-endian 28-byte limbs.
    let op = poseidon_with_domain(domain::ADDRESS, [
        0x51414541424941435141454142494143514145414249414351414147,
        0x48375a44514145414249414351414541424941435141454142494143,
    ]);
    let sk = 0xdead;
    let sk_op = 0xbabe;
    let y = scalar_mul(sk, H);
    let yo = scalar_mul(sk_op, H);
    let vk = vk_from_sk(sk, addr);
    let p = pvk_from_vk(vk);
    let po = pvk_from_vk(vk_from_sk(sk_op, addr));
    println("register_token");
    println([sk, y.x, y.y, p.x, p.y, addr, acct]);
    println("register_operator");
    println([sk_op, yo.x, yo.y, po.x, po.y, addr, op]);

    let aud = scalar_mul(0xc0ffee, H);
    let deposit = commit(1000, 0);
    let w = derive_spend_r(vk, 1);
    let after_w = commit(700, w);
    let ew = scalar_mul(0xfeedface, H);
    let mw = sponge_squeeze_3(domain::AUDITOR_SENDER, ecdh(0xfeedface, aud), 1);
    println("withdraw_token");
    println([sk, 1000, 0, 0xfeedface, deposit.x, deposit.y, y.x, y.y, addr, aud.x, aud.y,
        300, after_w.x, after_w.y, 1, encrypt_balance(700, vk, 1), ew.x, ew.y,
        700 + mw[1], w + mw[2]]);

    let t = derive_spend_r(vk, 2);
    let after_t = commit(600, t);
    let et = scalar_mul(42, H);
    let st = ecdh(42, po);
    let rt = derive_transfer_blind(st, 2);
    let ct = commit(100, rt);
    let tr = sponge_squeeze_2(domain::AUDITOR_RECIPIENT, ecdh(42, aud), 2);
    let ts = sponge_squeeze_3(domain::AUDITOR_SENDER, ecdh(42, aud), 2);
    println("transfer_token");
    println([sk, 700, w, 100, 42, after_w.x, after_w.y, y.x, y.y, po.x, po.y, addr,
        aud.x, aud.y, aud.x, aud.y, after_t.x, after_t.y, ct.x, ct.y, et.x, et.y,
        encrypt_amount(100, st, 2), encrypt_balance(600, vk, 2), 2,
        100 + tr[0], rt + tr[1], 100 + ts[0], 600 + ts[1], t + ts[2]]);

    let d = dvk_from_vk_op(vk, op);
    let ra = derive_allow_r(d, 4);
    let ca = commit(300, ra);
    let owner_r = derive_spend_r(vk, 3);
    let owner = commit(300, owner_r);
    let ea = scalar_mul(43, H);
    let sa = ecdh(43, aud);
    let ma = sponge_squeeze_3(domain::AUDITOR_SENDER, sa, 3);
    println("set_spender_token");
    println([sk, 600, t, 300, 43, after_t.x, after_t.y, y.x, y.y, yo.x, yo.y, op, addr,
        aud.x, aud.y, owner.x, owner.y, ca.x, ca.y, ea.x, encrypt_esc_dvk(d, ecdh(43, yo), op),
        encrypt_balance(300, vk, 3), encrypt_allowance(300, d, 4), 3, 4, ea.x, ea.y,
        300 + ma[0], 300 + ma[1], owner_r + ma[2], encrypt_esc_allow_r_auditor(ra, sa, op)]);

    let rb = derive_allow_r(d, 5);
    let cb = commit(200, rb);
    let eb = scalar_mul(44, H);
    let sb = ecdh(44, p);
    let rr = derive_transfer_blind(sb, 5);
    let cr = commit(100, rr);
    let br = sponge_squeeze_2(domain::AUDITOR_RECIPIENT, ecdh(44, aud), 5);
    let bs = sponge_squeeze_3(domain::AUDITOR_SENDER, ecdh(44, aud), 5);
    println("spender_transfer_token");
    println([sk_op, d, 300, ra, 100, 44, ca.x, ca.y, 4, yo.x, yo.y, p.x, p.y,
        aud.x, aud.y, aud.x, aud.y, cb.x, cb.y, cr.x, cr.y, eb.x, eb.y,
        encrypt_amount(100, sb, 5), encrypt_allowance(200, d, 5), 5,
        100 + br[0], rr + br[1], 100 + bs[0], 200 + bs[1], rb + bs[2]]);
    println("clawback_token");
    println([0xc0ffee, 300, owner_r, 100, rr, owner.x, owner.y, cr.x, cr.y,
        aud.x, aud.y, 200, addr, acct, acct, 0]);
    let final_point = commit(100, owner_r) + cr;
    println("final_point");
    println([final_point.x, final_point.y]);
}
