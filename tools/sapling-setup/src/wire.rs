use anyhow::{bail, ensure, Context, Result};
use bls12_381::{G1Affine, G2Affine, Scalar};
use rayon::prelude::*;

pub(crate) const G1: usize = 96;
pub(crate) const G2: usize = 192;
pub(crate) const RECORD: usize = 3 * G1 + G2 + 64;

pub(crate) struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    pub(crate) fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        ensure!(n <= self.0.len(), "truncated field (need {n}, have {})", self.0.len());
        let (prefix, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(prefix)
    }

    pub(crate) fn array<const N: usize>(&mut self) -> Result<&'a [u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }

    pub(crate) fn be(&mut self) -> Result<usize> {
        Ok(u32::from_be_bytes(*self.array()?) as usize)
    }

    pub(crate) fn le(&mut self) -> Result<usize> {
        Ok(u32::from_le_bytes(*self.array()?) as usize)
    }

    pub(crate) fn end(self) -> Result<()> {
        ensure!(self.0.is_empty(), "{} unexpected trailing bytes", self.0.len());
        Ok(())
    }
}

pub(crate) fn g1(bytes: &[u8; G1]) -> Result<G1Affine> {
    ensure!(bytes[0] & 0xe0 == 0, "G1 must have finite uncompressed flags");
    Option::from(G1Affine::from_uncompressed(bytes))
        .context("G1 noncanonical, off curve, or outside subgroup")
}

pub(crate) fn g2(bytes: &[u8; G2]) -> Result<G2Affine> {
    ensure!(bytes[0] & 0xe0 == 0, "G2 must have finite uncompressed flags");
    Option::from(G2Affine::from_uncompressed(bytes))
        .context("G2 noncanonical, off curve, or outside subgroup")
}

fn points<P: Send, const N: usize>(r: &mut Cursor<'_>, count: usize, label: &str,
                                      decode: fn(&[u8; N]) -> Result<P>) -> Result<Vec<P>> {
    r.take(count * N)?.par_chunks_exact(N).enumerate()
        .map(|(i, b)| decode(b.try_into().unwrap()).with_context(|| format!("{label}[{i}]")))
        .collect()
}

fn counted<P: Send, const N: usize>(r: &mut Cursor<'_>, count: usize, label: &str,
                                       decode: fn(&[u8; N]) -> Result<P>) -> Result<Vec<P>> {
    ensure!(r.be()? == count, "{label} vector count is not {count}");
    points(r, count, label, decode)
}

#[derive(Clone, Copy)]
pub(crate) struct Shape {
    pub(crate) tag: u8,
    pub(crate) primary: usize,
    pub(crate) aux: usize,
    pub(crate) rows: usize,
    pub(crate) a: usize,
    pub(crate) b: usize,
    pub(crate) contributions: usize,
}

impl Shape {
    pub(crate) fn domain(self) -> usize {
        self.rows.next_power_of_two()
    }

    fn vk_bytes(self) -> usize {
        3 * (G1 + G2) + 4 + self.primary * G1
    }
}

pub(crate) struct Basis {
    pub(crate) alpha: G1Affine,
    pub(crate) beta1: G1Affine,
    pub(crate) beta2: G2Affine,
    pub(crate) u: Vec<G1Affine>,
    pub(crate) v: Vec<G2Affine>,
    pub(crate) alpha_u: Vec<G1Affine>,
    pub(crate) beta_u: Vec<G1Affine>,
    pub(crate) h: Vec<G1Affine>,
}

pub(crate) fn basis(bytes: &[u8], n: usize) -> Result<Basis> {
    let mut r = Cursor::new(bytes);
    let result = Basis {
        alpha: g1(r.array()?).context("basis alphaG1")?,
        beta1: g1(r.array()?).context("basis betaG1")?,
        beta2: g2(r.array()?).context("basis betaG2")?,
        u: points(&mut r, n, "basis G1", g1)?,
        v: points(&mut r, n, "basis G2", g2)?,
        alpha_u: points(&mut r, n, "alpha basis G1", g1)?,
        beta_u: points(&mut r, n, "beta basis G1", g1)?,
        h: points(&mut r, n - 1, "basis H", g1)?,
    };
    r.end()?;
    Ok(result)
}

pub(crate) struct Key {
    pub(crate) alpha: G1Affine,
    pub(crate) beta1: G1Affine,
    pub(crate) beta2: G2Affine,
    pub(crate) gamma: G2Affine,
    pub(crate) delta1: G1Affine,
    pub(crate) delta2: G2Affine,
    pub(crate) ic: Vec<G1Affine>,
}

pub(crate) struct Params<'a> {
    pub(crate) key: Key,
    pub(crate) h: Vec<G1Affine>,
    pub(crate) l: Vec<G1Affine>,
    pub(crate) a: Vec<G1Affine>,
    pub(crate) b1: Vec<G1Affine>,
    pub(crate) b2: Vec<G2Affine>,
    pub(crate) transcript: Transcript<'a>,
}

pub(crate) struct Transcript<'a> {
    pub(crate) root: &'a [u8; 64],
    pub(crate) records: &'a [u8],
}

fn tail<'a>(r: &mut Cursor<'a>, shape: Shape) -> Result<Transcript<'a>> {
    let root = r.array()?;
    ensure!(r.be()? == shape.contributions, "wrong contribution count");
    Ok(Transcript { root, records: r.take(shape.contributions * RECORD)? })
}

// The standalone transcript check deliberately makes no claim about the skipped queries.
pub(crate) fn transcript_only<'a>(bytes: &'a [u8], vk: &[u8], s: Shape) -> Result<(G1Affine, G2Affine, Transcript<'a>)> {
    let mut r = Cursor::new(bytes);
    ensure!(r.take(s.vk_bytes())? == vk, "selected VK is not the exact parameter prefix");
    let mut k = Cursor::new(vk);
    k.take(2 * G1 + 2 * G2)?;
    let d1 = g1(k.array()?).context("deltaG1")?;
    let d2 = g2(k.array()?).context("deltaG2")?;
    for (count, width) in [(s.domain() - 1, G1), (s.aux, G1), (s.a, G1), (s.b, G1), (s.b, G2)] {
        ensure!(r.be()? == count, "wrong query count in transcript framing");
        r.take(count * width)?;
    }
    let t = tail(&mut r, s)?;
    r.end()?;
    Ok((d1, d2, t))
}

pub(crate) fn parameters<'a>(bytes: &'a [u8], vk: &[u8], s: Shape) -> Result<Params<'a>> {
    ensure!(bytes.get(..s.vk_bytes()) == Some(vk), "selected VK is not the exact parameter prefix");
    let mut r = Cursor::new(bytes);
    let key = Key {
        alpha: g1(r.array()?).context("alphaG1")?,
        beta1: g1(r.array()?).context("betaG1")?,
        beta2: g2(r.array()?).context("betaG2")?,
        gamma: g2(r.array()?).context("gammaG2")?,
        delta1: g1(r.array()?).context("deltaG1")?,
        delta2: g2(r.array()?).context("deltaG2")?,
        ic: counted(&mut r, s.primary, "IC", g1)?,
    };
    let result = Params {
        key,
        h: counted(&mut r, s.domain() - 1, "H", g1)?,
        l: counted(&mut r, s.aux, "L", g1)?,
        a: counted(&mut r, s.a, "A", g1)?,
        b1: counted(&mut r, s.b, "B_G1", g1)?,
        b2: counted(&mut r, s.b, "B_G2", g2)?,
        transcript: tail(&mut r, s)?,
    };
    r.end()?;
    Ok(result)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Term {
    pub(crate) wire: usize,
    pub(crate) row: usize,
    pub(crate) slot: usize,
    pub(crate) coeff: Scalar,
}

// Normalize only the coefficient multiset *within* each indexed (row, slot, wire).
// Never reorder/merge rows, rename wires, alter namespace bounds or move density rows.
pub(crate) fn matrix(bytes: &[u8], s: Shape) -> Result<Vec<Term>> {
    let mut r = Cursor::new(bytes);
    ensure!(r.take(8)? == b"ZPR1CS01" && r.take(1)? == [s.tag], "matrix magic/role");
    ensure!((r.le()?, r.le()?, r.le()?) == (s.primary, s.aux, s.rows), "matrix shape");
    let mut terms = Vec::new();
    for row in 0..s.rows {
        for slot in 0..3 {
            let count = r.le()?;
            let density = row >= s.rows - s.primary;
            if density {
                ensure!(count == usize::from(slot == 0), "density row {row} has wrong term count");
            }
            for _ in 0..count {
                let tag = r.take(1)?[0];
                let index = r.le()?;
                let coeff = Option::from(Scalar::from_bytes(r.array()?))
                    .with_context(|| format!("noncanonical scalar at row {row} slot {slot}"))?;
                let wire = match tag {
                    0 if index < s.primary => index,
                    1 if index < s.aux => s.primary + index,
                    _ => bail!("out of bounds wire at row {row} slot {slot}"),
                };
                if density {
                    ensure!(tag == 0 && index == row - (s.rows - s.primary) && coeff == Scalar::one(),
                            "density row {row} is not its ordered primary wire");
                }
                terms.push(Term { wire, row, slot, coeff });
            }
        }
    }
    r.end()?;
    terms.sort_unstable_by_key(|t| (t.wire, t.row, t.slot));
    terms.dedup_by(|a, b| {
        if (a.wire, a.row, a.slot) == (b.wire, b.row, b.slot) {
            b.coeff += a.coeff;
            true
        } else {
            false
        }
    });
    terms.retain(|t| t.coeff != Scalar::zero());
    Ok(terms)
}
