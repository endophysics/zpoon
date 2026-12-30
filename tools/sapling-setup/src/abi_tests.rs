use bls12_381::{pairing, G1Affine, G1Projective, G2Affine, G2Projective, Scalar};
use blst::{blst_bendian_from_fp, blst_fp_mul, blst_fp2_mul};

use super::*;

fn small(n: u8) -> blst_fp {
    let mut raw = [0; 48];
    raw[47] = n;
    fp(&raw).unwrap()
}

fn fq(x: &blst_fp) -> [u8; 48] {
    let mut bytes = [0; 48];
    unsafe { blst_bendian_from_fp(bytes.as_mut_ptr(), x); }
    bytes
}

fn fp_scale(x: &blst_fp, z: &blst_fp) -> blst_fp {
    let mut result = blst_fp::default();
    unsafe { blst_fp_mul(&mut result, x, z); }
    result
}

fn fp2_scale(x: &blst_fp2, z: &blst_fp2) -> blst_fp2 {
    let mut result = blst_fp2::default();
    unsafe { blst_fp2_mul(&mut result, x, z); }
    result
}

fn push_fp2(out: &mut Vec<u8>, x: &blst_fp2) {
    out.extend(fq(&x.fp[1]));
    out.extend(fq(&x.fp[0]));
}

fn pack(out: &mut Vec<u8>, p: G1Affine, q: G2Affine) {
    let p = p.to_uncompressed();
    let z = small(33);
    let z2 = fp_scale(&z, &z);
    let z3 = fp_scale(&z2, &z);
    out.extend(fq(&fp_scale(&fp(&p[..48]).unwrap(), &z2)));
    out.extend(fq(&fp_scale(&fp(&p[48..]).unwrap(), &z3)));
    out.extend(fq(&z));
    let q = q.to_uncompressed();
    let z = blst_fp2 { fp: [small(61), small(27)] };
    let z2 = fp2_scale(&z, &z);
    let z3 = fp2_scale(&z2, &z);
    push_fp2(out, &fp2_scale(&fp2(&q[..96]).unwrap(), &z2));
    push_fp2(out, &fp2_scale(&fp2(&q[96..]).unwrap(), &z3));
    push_fp2(out, &z);
}

fn native(bytes: &[u8]) -> bool {
    let result = unsafe { zpoon_setup_pair_eq_bytes(bytes.as_ptr(), bytes.len()) };
    result != 0
}

#[test]
fn exact_ffi_handles_both_jacobian_groups_and_equation_mismatches() {
    let a = G1Affine::from(G1Projective::generator() * Scalar::from(19));
    let b = G2Affine::from(G2Projective::generator() * Scalar::from(23));
    let c = G1Affine::from(G1Projective::generator() * Scalar::from(23));
    let d = G2Affine::from(G2Projective::generator() * Scalar::from(19));
    let mut packed = Vec::new();
    for (c, expected) in [(c, true), (-c, false)] {
        packed.clear();
        pack(&mut packed, a, b);
        pack(&mut packed, c, d);
        assert_eq!(pairing(&a, &b) == pairing(&c, &d), expected);
        assert_eq!(native(&packed), expected);
    }
    // Distinct positions contain identities: the left G2 and right G1.
    packed[G1_LEN + 192..PAIR_LEN].fill(0);
    assert!(!native(&packed));
    packed[PAIR_LEN + 96..PAIR_LEN + G1_LEN].fill(0);
    assert!(native(&packed));
    packed[..48].copy_from_slice(&FQ);
    assert!(!native(&packed));
    assert!(!native(&packed[1..]));
}
