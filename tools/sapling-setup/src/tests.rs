use blake2b_simd::{blake2b, State};
use bls12_381::{pairing, G1Affine, G1Projective, G2Affine, G2Projective, Scalar};

use crate::{check::{self, PairG2}, wire::{self, Shape, Transcript, G1, G2, RECORD}};

const S: Shape = Shape { tag: 1, primary: 2, aux: 2, rows: 4, a: 4, b: 3, contributions: 2 };
const TAU: u64 = 5;
const ALPHA: u64 = 7;
const BETA: u64 = 11;
const DELTA: u64 = 13 * 17;

fn scalar(n: u64) -> Scalar { Scalar::from(n) }
fn p(x: Scalar) -> G1Affine { (G1Projective::generator() * x).into() }
fn q(x: Scalar) -> G2Affine { (G2Projective::generator() * x).into() }

fn evals() -> [Scalar; 4] {
    // Independent four-element interpolation using the product of linear
    // factors and a concrete exponent (r-1)/4 for primitive generator 7.
    let omega = scalar(7).pow_vartime(&[0xbfffffffc0000000, 0x54ef6900bfff96ff, 0x0cce760202687601, 0x1cfb69d4ca675f52]);
    let xs = [Scalar::one(), omega, -Scalar::one(), -omega];
    std::array::from_fn(|i| (0..4).filter(|&j| j != i).fold(Scalar::one(), |acc, j| {
        acc * (scalar(TAU) - xs[j]) * (xs[i] - xs[j]).invert().unwrap()
    }))
}

fn basis() -> Vec<u8> {
    let l = evals();
    let mut out = Vec::new();
    out.extend(p(scalar(ALPHA)).to_uncompressed());
    out.extend(p(scalar(BETA)).to_uncompressed());
    out.extend(q(scalar(BETA)).to_uncompressed());
    for x in l { out.extend(p(x).to_uncompressed()); }
    for x in l { out.extend(q(x).to_uncompressed()); }
    for x in l { out.extend(p(scalar(ALPHA) * x).to_uncompressed()); }
    for x in l { out.extend(p(scalar(BETA) * x).to_uncompressed()); }
    for i in 0..3 { out.extend(p(scalar(TAU.pow(i) * (TAU.pow(4) - 1))).to_uncompressed()); }
    out
}

fn matrix(tag: u8, constant_coeff: u64) -> Vec<u8> {
    let mut out = b"ZPR1CS01".to_vec();
    out.push(tag);
    for x in [2u32, 2, 4] { out.extend(x.to_le_bytes()); }
    let cells: [&[(u8, u32, u64)]; 12] = [
        &[(0, 0, constant_coeff), (1, 1, 2)], &[(1, 0, 1)], &[(1, 1, 1)],
        &[(1, 0, 1)], &[(0, 1, 1), (1, 1, 3)], &[(1, 0, 2)],
        &[(0, 0, 1)], &[], &[],
        &[(0, 1, 1)], &[], &[],
    ];
    for cell in cells {
        out.extend((cell.len() as u32).to_le_bytes());
        for &(tag, i, c) in cell {
            out.push(tag);
            out.extend(i.to_le_bytes());
            out.extend(scalar(c).to_bytes());
        }
    }
    out
}

fn core(delta: u64) -> (Vec<u8>, usize) {
    let [x, y, z, w] = evals();
    let alpha = scalar(ALPHA);
    let beta = scalar(BETA);
    let inv = scalar(delta).invert().unwrap();
    let a = [x + z, w, y, scalar(2) * x];
    let b = [y, x, scalar(3) * y]; // no B component on primary #0
    let ic = [beta * (x + z), beta * w + alpha * y];
    let l = [(beta * y + alpha * x + scalar(2) * y) * inv,
             (beta * scalar(2) * x + alpha * scalar(3) * y + x) * inv];
    let h = [0, 1, 2].map(|i| scalar(TAU.pow(i) * (TAU.pow(4) - 1)) * inv);
    let mut out = Vec::new();
    out.extend(p(alpha).to_uncompressed());
    out.extend(p(beta).to_uncompressed());
    out.extend(q(beta).to_uncompressed());
    out.extend(q(Scalar::one()).to_uncompressed());
    out.extend(p(scalar(delta)).to_uncompressed());
    out.extend(q(scalar(delta)).to_uncompressed());
    let vk_bytes = out.len() + 4 + 2 * G1;
    for points in [&ic[..], &h, &l, &a, &b] {
        out.extend((points.len() as u32).to_be_bytes());
        for &x in points { out.extend(p(x).to_uncompressed()); }
    }
    out.extend((b.len() as u32).to_be_bytes());
    for x in b { out.extend(q(x).to_uncompressed()); }
    (out, vk_bytes)
}

fn parameters() -> (Vec<u8>, usize) {
    let (mut out, vk) = core(DELTA);
    let first = *blake2b(&core(1).0).as_array();
    out.extend(first);
    out.extend(2u32.to_be_bytes());
    let mut chain = State::new();
    chain.update(&first);
    let mut cumulative = 1;
    for (delta, s) in [(13, 19), (17, 23)] {
        cumulative *= delta;
        let mut record = Vec::new();
        record.extend(p(scalar(cumulative)).to_uncompressed());
        record.extend(p(scalar(s)).to_uncompressed());
        record.extend(p(scalar(delta * s)).to_uncompressed());
        let digest = *chain.clone().update(&record[G1..]).finalize().as_array();
        let r = wire::g2(&check::challenge(&digest)).unwrap();
        let r_delta = G2Affine::from(r * scalar(delta));
        record.extend(r_delta.to_uncompressed());
        record.extend(digest);
        chain.update(&record);
        out.extend(record);
    }
    (out, vk)
}

fn bad<T>(result: anyhow::Result<T>, stage: &str) {
    let err = result.err().expect("negative control was accepted");
    assert!(format!("{err:#}").contains(stage), "{err:#}");
}

#[test]
fn known_scalar_full_association_and_ordered_query_negatives() {
    let b = wire::basis(&basis(), 4).unwrap();
    check::check_basis(&b, 4, q(scalar(TAU))).unwrap();
    let terms = wire::matrix(&matrix(S.tag, 1), S).unwrap();
    let columns = check::columns(&terms, &b, S.primary + S.aux);
    let (raw, vk) = parameters();
    let mut parsed = wire::parameters(&raw, &raw[..vk], S).unwrap();
    check::check_queries(&b, &parsed, &columns, S).unwrap();
    check::transcript(&parsed.transcript, parsed.key.delta1, parsed.key.delta2).unwrap();
    assert_eq!(check::initial_root(&b, &parsed, &columns, S), *parsed.transcript.root);

    parsed.key.ic.swap(0, 1);
    bad(check::check_queries(&b, &parsed, &columns, S), "IC[0]");
    parsed.key.ic.swap(0, 1);
    parsed.a.swap(0, 1);
    bad(check::check_queries(&b, &parsed, &columns, S), "A[0]");
    parsed.a.swap(0, 1);
    parsed.b2.swap(0, 1);
    bad(check::check_queries(&b, &parsed, &columns, S), "B_G2[0] at wire 1");
    parsed.b2.swap(0, 1);
    let h0 = parsed.h[0];
    parsed.h[0] = p(scalar(42));
    bad(check::check_queries(&b, &parsed, &columns, S), "H[0] inverse delta scaling");
    parsed.h[0] = h0;
    parsed.l[1] = p(scalar(42));
    bad(check::check_queries(&b, &parsed, &columns, S), "L[1] inverse delta scaling");
}

#[test]
fn sprout_matrix_wrong_coordinate_reaches_ordered_ic() {
    let s = Shape { tag: 2, ..S };
    let b = wire::basis(&basis(), s.domain()).unwrap();
    let (raw, vk) = parameters();
    let p = wire::parameters(&raw, &raw[..vk], s).unwrap();
    let columns = |coefficient| {
        let terms = wire::matrix(&matrix(s.tag, coefficient), s).unwrap();
        check::columns(&terms, &b, s.primary + s.aux)
    };
    check::check_queries(&b, &p, &columns(1), s).unwrap();
    bad(check::check_queries(&b, &p, &columns(2), s), "IC[0]");
}

#[test]
fn basis_population_subgroup_and_exact_phase2_negatives() {
    let basis = basis();
    bad(wire::basis(&basis[..basis.len() - G1], 4), "truncated field");
    // (x,y) = (0,2) is on y² = x³ + 4, but is a nonidentity point of order 3.
    let mut torsion = [0; G1];
    torsion[G1 - 1] = 2;
    bad(wire::g1(&torsion), "outside subgroup");
    let mut b = wire::basis(&basis, 4).unwrap();
    b.alpha_u.swap(0, 1);
    bad(check::check_basis(&b, 4, q(scalar(TAU))), "Lagrange alpha shift equation");
    b.alpha_u.swap(0, 1);
    b.u.pop();
    bad(check::check_basis(&b, 4, q(scalar(TAU))), "incomplete phase-one basis");

    let (raw, vk) = parameters();
    let parsed = wire::parameters(&raw, &raw[..vk], S).unwrap();
    let root = parsed.transcript.root;
    let mut records = parsed.transcript.records.to_vec();
    records[3 * G1 + G2] ^= 1;
    let d1 = parsed.key.delta1;
    let d2 = parsed.key.delta2;
    bad(check::transcript(&Transcript { root, records: &records }, d1, d2), "challenge digest mismatch");
    records[3 * G1 + G2] ^= 1;
    records[RECORD..RECORD + G1].copy_from_slice(&p(scalar(42)).to_uncompressed());
    bad(check::transcript(&Transcript { root, records: &records }, d1, d2), "contribution[1]: delta transition ratio mismatch");
}

#[test]
fn blst_and_sdk_make_the_same_pairing_distinctions() {
    let a = p(scalar(17));
    let b = q(scalar(19));
    let c = p(scalar(19));
    let d = q(scalar(17));
    for (a, b, c, d, expected) in [(a, b, c, d, true), (a, b, -c, d, false),
        (G1Affine::identity(), b, G1Affine::identity(), d, true), (a, b, G1Affine::identity(), d, false)] {
        assert_eq!(pairing(&a, &b) == pairing(&c, &d), expected);
        assert_eq!(check::same(a, &PairG2::from(b), c, &PairG2::from(d)), expected);
    }
}
