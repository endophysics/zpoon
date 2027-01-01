//! Optional acceleration boundary for the offline Lean setup executable.
//! No transaction/runtime or kernel proof depends on this object.

use blst::{
    blst_fp, blst_fp12, blst_fp2, blst_fp_from_bendian,
    blst_p1, blst_p1_affine, blst_p1_is_inf, blst_p1_on_curve, blst_p1_to_affine,
    blst_p2, blst_p2_affine, blst_p2_is_inf, blst_p2_on_curve, blst_p2_to_affine,
};

const FQ: [u8; 48] = [
    0x1a, 0x01, 0x11, 0xea, 0x39, 0x7f, 0xe6, 0x9a, 0x4b, 0x1b, 0xa7, 0xb6,
    0x43, 0x4b, 0xac, 0xd7, 0x64, 0x77, 0x4b, 0x84, 0xf3, 0x85, 0x12, 0xbf,
    0x67, 0x30, 0xd2, 0xa0, 0xf6, 0xb0, 0xf6, 0x24, 0x1e, 0xab, 0xff, 0xfe,
    0xb1, 0x53, 0xff, 0xff, 0xb9, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xaa, 0xab,
];
const G1_LEN: usize = 3 * FQ.len();
const G2_LEN: usize = 6 * FQ.len();
const PAIR_LEN: usize = G1_LEN + G2_LEN;
const PACKED_LEN: usize = 2 * PAIR_LEN;

/// One exact pairing equality, on two nonzero pairs of admitted affine points.
fn exact_pair_eq(
    a: &blst_p1_affine, b: &blst_p2_affine, c: &blst_p1_affine, d: &blst_p2_affine,
) -> bool {
    let x = blst_fp12::miller_loop(b, a);
    let y = blst_fp12::miller_loop(d, c);
    blst_fp12::finalverify(&x, &y)
}

fn fp(bytes: &[u8]) -> Option<blst_fp> {
    if bytes >= FQ.as_slice() { return None; }
    let mut result = blst_fp::default();
    // All callers pass one fixed-width 48-byte field limb.
    unsafe { blst_fp_from_bendian(&mut result, bytes.as_ptr()); }
    Some(result)
}

fn fp2(bytes: &[u8]) -> Option<blst_fp2> {
    let (c1, c0) = bytes.split_at(FQ.len());
    Some(blst_fp2 { fp: [fp(c0)?, fp(c1)?] })
}

// None is malformed; Some(None) is the identity by z = 0. The Lean
// caller has already checked subgroup membership or constructed the input
// from subgroup points. This accelerator is not a wire admission interface.
fn g1(bytes: &[u8]) -> Option<Option<blst_p1_affine>> {
    let p = blst_p1 {
        x: fp(&bytes[..48])?, y: fp(&bytes[48..96])?, z: fp(&bytes[96..])?,
    };
    // Projective coordinates use affine x/z² and y/z³ in both implementations.
    unsafe {
        if blst_p1_is_inf(&p) { return Some(None); }
        if !blst_p1_on_curve(&p) { return None; }
        let mut a = blst_p1_affine::default();
        blst_p1_to_affine(&mut a, &p);
        Some(Some(a))
    }
}

fn g2(bytes: &[u8]) -> Option<Option<blst_p2_affine>> {
    let p = blst_p2 {
        x: fp2(&bytes[..96])?, y: fp2(&bytes[96..192])?, z: fp2(&bytes[192..])?,
    };
    unsafe {
        if blst_p2_is_inf(&p) { return Some(None); }
        if !blst_p2_on_curve(&p) { return None; }
        let mut a = blst_p2_affine::default();
        blst_p2_to_affine(&mut a, &p);
        Some(Some(a))
    }
}

fn checked_eq(bytes: &[u8]) -> Option<bool> {
    let (left, right) = bytes.split_at(PAIR_LEN);
    let (a, b) = left.split_at(G1_LEN);
    let (c, d) = right.split_at(G1_LEN);
    Some(match (g1(a)?.zip(g2(b)?), g1(c)?.zip(g2(d)?)) {
        (None, None) => true,
        (Some((a, b)), Some((c, d))) => exact_pair_eq(&a, &b, &c, &d),
        _ => false,
    })
}

/// Compare pairings of `(G1, G2, G1, G2)` in 864 canonical coordinate bytes.
/// Each coordinate is big-endian XYZ; an Fp2 coordinate is c1 then c0.
/// Packed inputs are on-curve subgroup points supplied by the offline checker.
///
/// # Safety
/// When `length == 864` and `packed` is non-null, it must point to an
/// initialized immutable array of that many bytes for the duration of this call.
#[no_mangle]
pub unsafe extern "C" fn zpoon_setup_pair_eq_bytes(packed: *const u8, length: usize) -> u8 {
    if length != PACKED_LEN || packed.is_null() { return 0; }
    let bytes = unsafe { std::slice::from_raw_parts(packed, PACKED_LEN) };
    u8::from(checked_eq(bytes) == Some(true))
}

/// Full SHA-256 or unpersonalized BLAKE2b-512 of one immutable Lean byte array.
/// `out` has room for 32 or 64 bytes respectively; input and output do not alias.
#[no_mangle]
pub unsafe extern "C" fn zpoon_setup_sha256(input: *const u8, len: usize, out: *mut u8) {
    use sha2::{Digest, Sha256};
    let bytes = unsafe { std::slice::from_raw_parts(input, len) };
    let digest = Sha256::digest(bytes);
    unsafe { std::ptr::copy_nonoverlapping(digest.as_ptr(), out, 32) };
}

#[no_mangle]
pub unsafe extern "C" fn zpoon_setup_blake2b512(input: *const u8, len: usize, out: *mut u8) {
    let bytes = unsafe { std::slice::from_raw_parts(input, len) };
    let digest = blake2b_simd::blake2b(bytes);
    unsafe { std::ptr::copy_nonoverlapping(digest.as_bytes().as_ptr(), out, 64) };
}

#[cfg(test)]
mod abi_tests;
