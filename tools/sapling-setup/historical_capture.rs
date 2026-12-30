//! Compiled in the pinned 2018 sapling-mpc workspace, not against the modern SDK.
extern crate bellman;
extern crate pairing;
extern crate sapling_crypto;

use bellman::{Circuit, ConstraintSystem, Index, LinearCombination, SynthesisError, Variable};
use pairing::{Field, PrimeField, bls12_381::{Bls12, Fr}};
use sapling_crypto::{circuit::sapling::{Output, Spend}, jubjub::JubjubBls12};
use std::{env, fs::File, io::{self, BufWriter, Write}, path::Path};

#[derive(Default)]
struct Recorder {
    primary: usize,
    aux: usize,
    rows: Vec<[LinearCombination<Bls12>; 3]>,
}

impl ConstraintSystem<Bls12> for Recorder {
    type Root = Self;

    fn alloc<F, A, AR>(&mut self, _: A, _: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Fr, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        let i = self.aux;
        self.aux += 1;
        Ok(Variable::new_unchecked(Index::Aux(i)))
    }

    fn alloc_input<F, A, AR>(&mut self, _: A, _: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Fr, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        let i = self.primary;
        self.primary += 1;
        Ok(Variable::new_unchecked(Index::Input(i)))
    }

    fn enforce<A, AR, LA, LB, LC>(&mut self, _: A, a: LA, b: LB, c: LC)
    where A: FnOnce() -> AR, AR: Into<String>,
          LA: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12>,
          LB: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12>,
          LC: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12> {
        self.rows.push([a(LinearCombination::zero()), b(LinearCombination::zero()), c(LinearCombination::zero())]);
    }

    fn push_namespace<NR, N>(&mut self, _: N) where NR: Into<String>, N: FnOnce() -> NR {}
    fn pop_namespace(&mut self) {}
    fn get_root(&mut self) -> &mut Self::Root { self }
}

fn u32_le(w: &mut impl Write, n: usize) -> io::Result<()> {
    assert!(n <= u32::MAX as usize);
    w.write_all(&(n as u32).to_le_bytes())
}

fn capture(directory: &Path, role: &str, tag: u8, circuit: impl Circuit<Bls12>) -> io::Result<()> {
    // These are the same occurrence-producing steps as KeypairAssembly in
    // phase2 0.2.2, including one and the post-synthesis density rows.
    let mut cs = Recorder::default();
    cs.alloc_input(|| "one", || Ok(Fr::one())).unwrap();
    circuit.synthesize(&mut cs).expect("archived circuit synthesis");
    for i in 0..cs.primary {
        cs.enforce(|| "density", |lc| lc + Variable::new_unchecked(Index::Input(i)), |lc| lc, |lc| lc);
    }

    let mut out = BufWriter::new(File::create(directory.join(format!("{}.r1cs", role)))?);
    out.write_all(b"ZPR1CS01")?;
    out.write_all(&[tag])?;
    u32_le(&mut out, cs.primary)?;
    u32_le(&mut out, cs.aux)?;
    u32_le(&mut out, cs.rows.len())?;
    for row in cs.rows {
        for lc in &row {
            u32_le(&mut out, lc.as_ref().len())?;
            for &(v, coefficient) in lc.as_ref() {
                let (tag, index) = match v.get_unchecked() {
                    Index::Input(i) => (0, i),
                    Index::Aux(i) => (1, i),
                };
                out.write_all(&[tag])?;
                u32_le(&mut out, index)?;
                for limb in coefficient.into_repr().as_ref() {
                    out.write_all(&limb.to_le_bytes())?;
                }
            }
        }
    }
    out.flush()
}

fn main() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let directory = args.next().expect("usage: historical_capture CAPTURE_DIR");
    assert!(args.next().is_none(), "usage: historical_capture CAPTURE_DIR");
    let directory = Path::new(&directory);
    let jubjub = JubjubBls12::new();
    capture(directory, "spend", 0, Spend {
        params: &jubjub, value_commitment: None, proof_generation_key: None,
        payment_address: None, commitment_randomness: None, ar: None,
        auth_path: vec![None; 32], anchor: None,
    })?;
    capture(directory, "output", 1, Output {
        params: &jubjub, value_commitment: None, payment_address: None,
        commitment_randomness: None, esk: None,
    })
}
