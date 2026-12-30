use anyhow::{ensure, Context, Result};
use blake2b_simd::State;
use bls12_381::{G1Affine, G1Projective, G2Affine, G2Projective, Scalar};
use blst::{blst_fp12, blst_p2_affine, min_pk};
use ff::PrimeField;
use legacy_pairing::{bls12_381::G2 as OldG2, CurveAffine, CurveProjective};
use legacy_rand::{ChaChaRng, Rng, SeedableRng};
use rayon::prelude::*;
use serde_json::{json, Value};

use crate::wire::{g1, g2, Basis, Params, Shape, Term, Transcript, G1, G2, RECORD};

pub(crate) struct PairG2(blst_p2_affine);

impl From<G2Affine> for PairG2 {
    fn from(p: G2Affine) -> Self {
        Self(min_pk::Signature::deserialize(&p.to_uncompressed())
            .expect("canonical BLS12-381 G2 encoding transfers to blst").into())
    }
}

pub(crate) fn same(a: G1Affine, b: &PairG2, c: G1Affine, d: &PairG2) -> bool {
    // G2 inputs are finite; G1 queries derived from the matrix can be zero.
    let a_zero = bool::from(a.is_identity());
    let c_zero = bool::from(c.is_identity());
    if a_zero || c_zero { return a_zero == c_zero; }

    let convert = |p: G1Affine| {
        min_pk::PublicKey::deserialize(&p.to_uncompressed())
            .expect("canonical BLS12-381 G1 encoding transfers to blst").into()
    };
    // Two Miller loops with a single final verification, per occurrence;
    // no merging or randomized combined checks.
    let x = blst_fp12::miller_loop(&b.0, &convert(a));
    let y = blst_fp12::miller_loop(&d.0, &convert(c));
    blst_fp12::finalverify(&x, &y)
}

pub(crate) fn challenge(digest: &[u8; 64]) -> [u8; G2] {
    // phase2 0.2.2 hash_to_g2, including BE u32 words and the legacy
    // ChaChaRng / pairing::G2::rand map (not modern hash-to-curve).
    let seed: [u32; 8] = std::array::from_fn(|i| {
        u32::from_be_bytes(digest[4 * i..4 * i + 4].try_into().unwrap())
    });
    let point: OldG2 = ChaChaRng::from_seed(&seed[..]).gen();
    point.into_affine().into_uncompressed().as_ref().try_into().unwrap()
}

pub(crate) fn transcript(t: &Transcript<'_>, delta1: G1Affine, delta2: G2Affine) -> Result<Value> {
    let generator1 = G1Affine::generator();
    let generator2 = PairG2::from(G2Affine::generator());
    let mut previous = generator1;
    let mut chain = State::new();
    chain.update(t.root);
    let mut observations = Vec::new();
    for (i, record) in t.records.chunks_exact(RECORD).enumerate() {
        let check_record = || -> Result<_> {
            let after = g1(record[..G1].try_into().unwrap())?;
            let s = g1(record[G1..2 * G1].try_into().unwrap())?;
            let s_delta = g1(record[2 * G1..3 * G1].try_into().unwrap())?;
            let r_delta = g2(record[3 * G1..3 * G1 + G2].try_into().unwrap())?;
            let digest: [u8; 64] = *chain.clone().update(&record[G1..3 * G1]).finalize().as_array();
            ensure!(digest == record[3 * G1 + G2..], "challenge digest mismatch");
            let r_bytes = challenge(&digest);
            let r = PairG2::from(g2(&r_bytes).context("legacy challenge encoding")?);
            let r_delta = PairG2::from(r_delta);
            ensure!(same(s, &r_delta, s_delta, &r), "challenge response ratio mismatch");
            ensure!(same(previous, &r_delta, after, &r), "delta transition ratio mismatch");
            Ok((after, json!({
                "index": i, "digest": hex::encode(digest), "challengeG2": hex::encode(r_bytes),
                "recordBlake2b512": hex::encode(blake2b_simd::blake2b(record).as_bytes())
            })))
        };
        let (after, observation) = check_record().with_context(|| format!("contribution[{i}]"))?;
        chain.update(record);
        previous = after;
        observations.push(observation);
    }
    ensure!(previous == delta1, "last contribution does not reach deltaG1");
    ensure!(same(delta1, &generator2, generator1, &PairG2::from(delta2)), "delta cross-group mismatch");
    Ok(json!({"initialCoreBlake2b512": hex::encode(t.root), "records": observations}))
}

pub(crate) fn root(n: usize) -> Scalar {
    let mut omega = Scalar::ROOT_OF_UNITY;
    for _ in n.trailing_zeros()..Scalar::S {
        omega = omega.square();
    }
    omega
}

pub(crate) fn check_basis(b: &Basis, n: usize, tau: G2Affine) -> Result<()> {
    // These dimensions were enforced while parsing, but check them here as well:
    // any internal producer (including a fixture) uses the same algebraic domain.
    ensure!(b.u.len() == n && b.v.len() == n && b.alpha_u.len() == n && b.beta_u.len() == n
        && b.h.len() == n - 1, "incomplete phase-one basis");
    ensure!(!bool::from(tau.is_identity()), "tau is zero");
    let g1 = G1Affine::generator();
    let g2 = PairG2::from(G2Affine::generator());
    let beta2 = PairG2::from(b.beta2);
    let tau = PairG2::from(tau);
    let omega = root(n);
    let h0_over_n = b.h[0] * Scalar::from(n as u64).invert().unwrap();
    ensure!(same(b.beta1, &g2, g1, &beta2), "basis beta cross-group mismatch");
    ensure!(b.u.iter().map(G1Projective::from).sum::<G1Projective>() == G1Projective::generator(),
        "Lagrange G1 normalization mismatch");

    const CHUNK: usize = 256;
    (0..n.div_ceil(CHUNK)).into_par_iter().try_for_each(|chunk| {
        let start = chunk * CHUNK;
        let end = n.min(start + CHUNK);
        let mut power = omega.pow_vartime(&[start as u64, 0, 0, 0]);
        let mut rhs = [G1Projective::identity(); CHUNK];
        let mut rhs_affine = [G1Affine::identity(); CHUNK];
        for (i, slot) in (start..end).zip(&mut rhs) {
            *slot = (h0_over_n + b.u[i]) * power;
            power *= omega;
        }
        G1Projective::batch_normalize(&rhs[..end - start], &mut rhs_affine[..end - start]);
        for (i, rhs) in (start..end).zip(rhs_affine) {
            let vi = PairG2::from(b.v[i]);
            ensure!(same(b.u[i], &tau, rhs, &g2), "Lagrange evaluation equation[{i}]");
            ensure!(same(b.u[i], &g2, g1, &vi), "Lagrange cross-group equation[{i}]");
            ensure!(same(b.alpha_u[i], &g2, b.alpha, &vi), "Lagrange alpha shift equation[{i}]");
            ensure!(same(b.beta_u[i], &g2, b.beta1, &vi), "Lagrange beta shift equation[{i}]");
        }
        Ok::<(), anyhow::Error>(())
    })?;
    b.h.par_windows(2).enumerate().try_for_each(|(i, h)| {
        ensure!(same(h[0], &tau, h[1], &g2), "phase-one H power step[{i}]");
        Ok::<(), anyhow::Error>(())
    })
}

// Most terms are ±1 and many of the remaining terms are small integers.
// Don't run a full scalar multiplication for those frequent values.
fn small(c: Scalar) -> Option<i16> {
    let bytes = c.to_bytes();
    if bytes[1..].iter().all(|&b| b == 0) {
        return Some(bytes[0] as i16);
    }
    if bytes[31] == 0x73 {
        let neg = (-c).to_bytes();
        if neg[1..].iter().all(|&b| b == 0) {
            return Some(-(neg[0] as i16));
        }
    }
    None
}

macro_rules! evaluate_term {
    ($f:ident, $affine:ty, $group:ty) => {
        fn $f(mut base: $affine, c: Scalar, small: Option<i16>) -> $group {
            let Some(k) = small else { return base * c; };
            if k < 0 { base = -base; }
            let k = k.unsigned_abs();
            let mut out = <$group>::from(base);
            for i in (0..k.ilog2()).rev() {
                out = out.double();
                if (k >> i) & 1 == 1 { out += base; }
            }
            out
        }
    };
}
evaluate_term!(scale_g1, G1Affine, G1Projective);
evaluate_term!(scale_g2, G2Affine, G2Projective);

#[derive(Clone, Copy)]
pub(crate) struct Wire {
    pub(crate) a: G1Affine,
    pub(crate) b1: G1Affine,
    pub(crate) b2: G2Affine,
    pub(crate) ext: G1Affine,
}

pub(crate) fn columns(terms: &[Term], basis: &Basis, wire_count: usize) -> Vec<Wire> {
    let mut index = 0;
    let mut offsets = Vec::with_capacity(wire_count + 1);
    for wire in 0..wire_count {
        offsets.push(index);
        while index < terms.len() && terms[index].wire == wire {
            index += 1;
        }
    }
    offsets.push(index);
    const CHUNK: usize = 128;
    let empty = Wire { a: G1Affine::identity(), b1: G1Affine::identity(), b2: G2Affine::identity(), ext: G1Affine::identity() };
    let mut columns = vec![empty; wire_count];
    columns.par_chunks_mut(CHUNK).enumerate().for_each(|(chunk, out)| {
        let mut a = [G1Projective::identity(); CHUNK];
        let mut b1 = [G1Projective::identity(); CHUNK];
        let mut b2 = [G2Projective::identity(); CHUNK];
        let mut ext = [G1Projective::identity(); CHUNK];
        for i in 0..out.len() {
            let wire = chunk * CHUNK + i;
            for t in &terms[offsets[wire]..offsets[wire + 1]] {
                let c = small(t.coeff);
                match t.slot {
                    0 => {
                        a[i] += scale_g1(basis.u[t.row], t.coeff, c);
                        ext[i] += scale_g1(basis.beta_u[t.row], t.coeff, c);
                    }
                    1 => {
                        b1[i] += scale_g1(basis.u[t.row], t.coeff, c);
                        b2[i] += scale_g2(basis.v[t.row], t.coeff, c);
                        ext[i] += scale_g1(basis.alpha_u[t.row], t.coeff, c);
                    }
                    _ => ext[i] += scale_g1(basis.u[t.row], t.coeff, c),
                }
            }
        }
        let mut affine1 = [G1Affine::identity(); CHUNK];
        let mut affine2 = [G2Affine::identity(); CHUNK];
        G1Projective::batch_normalize(&a[..out.len()], &mut affine1[..out.len()]);
        for (wire, point) in out.iter_mut().zip(affine1) { wire.a = point; }
        G1Projective::batch_normalize(&b1[..out.len()], &mut affine1[..out.len()]);
        for (wire, point) in out.iter_mut().zip(affine1) { wire.b1 = point; }
        G1Projective::batch_normalize(&ext[..out.len()], &mut affine1[..out.len()]);
        for (wire, point) in out.iter_mut().zip(affine1) { wire.ext = point; }
        G2Projective::batch_normalize(&b2[..out.len()], &mut affine2[..out.len()]);
        for (wire, point) in out.iter_mut().zip(affine2) { wire.b2 = point; }
    });
    columns
}

fn check_sparse<T: Copy + PartialEq>(name: &str, final_query: &[T], columns: &[Wire],
                                       take: fn(&Wire) -> T, identity: T) -> Result<()> {
    let mut index = 0;
    for (wire, column) in columns.iter().enumerate() {
        let expected = take(column);
        if expected != identity {
            ensure!(final_query.get(index) == Some(&expected), "{name}[{index}] at wire {wire}");
            index += 1;
        }
    }
    ensure!(index == final_query.len(), "extra {name} query slots");
    Ok(())
}

pub(crate) fn check_queries(b: &Basis, p: &Params<'_>, ws: &[Wire], s: Shape) -> Result<()> {
    ensure!(p.key.alpha == b.alpha && p.key.beta1 == b.beta1 && p.key.beta2 == b.beta2
        && p.key.gamma == G2Affine::generator(), "fixed alpha/beta/gamma key mismatch");
    for (i, w) in ws[..s.primary].iter().enumerate() {
        ensure!(p.key.ic[i] == w.ext, "IC[{i}] does not match its ordered primary wire");
    }
    check_sparse("A", &p.a, ws, |w| w.a, G1Affine::identity())?;
    check_sparse("B_G1", &p.b1, ws, |w| w.b1, G1Affine::identity())?;
    check_sparse("B_G2", &p.b2, ws, |w| w.b2, G2Affine::identity())?;

    let generator2 = PairG2::from(G2Affine::generator());
    let delta2 = PairG2::from(p.key.delta2);
    let (h, l) = rayon::join(
        || p.h.par_iter().zip(&b.h).enumerate().try_for_each(|(i, (&final_h, &initial_h))| {
            ensure!(same(final_h, &delta2, initial_h, &generator2), "H[{i}] inverse delta scaling");
            Ok::<(), anyhow::Error>(())
        }),
        || p.l.par_iter().zip(&ws[s.primary..]).enumerate().try_for_each(|(i, (&final_l, w))| {
            ensure!(same(final_l, &delta2, w.ext, &generator2), "L[{i}] inverse delta scaling");
            Ok::<(), anyhow::Error>(())
        }),
    );
    h?;
    l
}

pub(crate) fn initial_root(b: &Basis, p: &Params<'_>, ws: &[Wire], s: Shape) -> [u8; 64] {
    // Bellman 0.1.0 VerifyingKey::write and Parameters::write. The other
    // fixed/ordered fields equal the final ones by check_queries. Delta starts at 1.
    let mut h = State::new();
    h.update(&b.alpha.to_uncompressed());
    h.update(&b.beta1.to_uncompressed());
    h.update(&b.beta2.to_uncompressed());
    h.update(&G2Affine::generator().to_uncompressed());
    h.update(&G1Affine::generator().to_uncompressed());
    h.update(&G2Affine::generator().to_uncompressed());
    let write_g1 = |h: &mut State, points: &[G1Affine]| {
        h.update(&(points.len() as u32).to_be_bytes());
        for point in points { h.update(&point.to_uncompressed()); }
    };
    write_g1(&mut h, &p.key.ic);
    write_g1(&mut h, &b.h);
    h.update(&(s.aux as u32).to_be_bytes());
    for w in &ws[s.primary..] { h.update(&w.ext.to_uncompressed()); }
    write_g1(&mut h, &p.a);
    write_g1(&mut h, &p.b1);
    h.update(&(p.b2.len() as u32).to_be_bytes());
    for point in &p.b2 { h.update(&point.to_uncompressed()); }
    *h.finalize().as_array()
}
