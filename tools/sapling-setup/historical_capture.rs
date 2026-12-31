//! Compiled in the pinned 2018 sapling-mpc workspace, not against the modern SDK.
extern crate bellman;
extern crate pairing;
extern crate sapling_crypto;

use bellman::{Circuit, ConstraintSystem, Index, LinearCombination, SynthesisError, Variable};
use pairing::{Field, PrimeField, bls12_381::{Bls12, Fr}};
use sapling_crypto::{
    circuit::{
        sapling::{Output, Spend},
        sprout::{CommitmentRandomness, JSInput, JSOutput, JoinSplit, PayingKey, SpendingKey,
                 TREE_DEPTH, UniqueRandomness},
    },
    jubjub::JubjubBls12,
};
use std::{env, fs::File, io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write}, path::Path};

const SPROUT_TAG: u8 = 2;
const SPROUT_CASES: [&str; 2] = ["sprout-nonzero", "sprout-zero-waiver"];

#[derive(Default)]
struct Recorder {
    primary: usize,
    aux: usize,
    rows: usize,
    matrix: Option<BufWriter<File>>,
    assignment: Option<(Vec<Fr>, Vec<Fr>)>,
    write_error: Option<io::Error>,
}

impl ConstraintSystem<Bls12> for Recorder {
    type Root = Self;

    fn alloc<F, A, AR>(&mut self, _: A, f: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Fr, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        if let Some((_, aux)) = &mut self.assignment {
            aux.push(f()?);
        }
        let i = self.aux;
        self.aux += 1;
        Ok(Variable::new_unchecked(Index::Aux(i)))
    }

    fn alloc_input<F, A, AR>(&mut self, _: A, f: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Fr, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        if let Some((primary, _)) = &mut self.assignment {
            primary.push(f()?);
        }
        let i = self.primary;
        self.primary += 1;
        Ok(Variable::new_unchecked(Index::Input(i)))
    }

    fn enforce<A, AR, LA, LB, LC>(&mut self, _: A, a: LA, b: LB, c: LC)
    where A: FnOnce() -> AR, AR: Into<String>,
          LA: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12>,
          LB: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12>,
          LC: FnOnce(LinearCombination<Bls12>) -> LinearCombination<Bls12> {
        self.rows += 1;
        if self.write_error.is_none() {
            if let Some(out) = &mut self.matrix {
                self.write_error = (|| {
                    write_lc(out, a(LinearCombination::zero()))?;
                    write_lc(out, b(LinearCombination::zero()))?;
                    write_lc(out, c(LinearCombination::zero()))
                })().err();
            }
        }
    }

    fn push_namespace<NR, N>(&mut self, _: N) where NR: Into<String>, N: FnOnce() -> NR {}
    fn pop_namespace(&mut self) {}
    fn get_root(&mut self) -> &mut Self::Root { self }
}

fn u32_le(w: &mut impl Write, n: usize) -> io::Result<()> {
    assert!(n <= u32::MAX as usize);
    w.write_all(&(n as u32).to_le_bytes())
}

fn write_field(w: &mut impl Write, f: Fr) -> io::Result<()> {
    for limb in f.into_repr().as_ref() {
        w.write_all(&limb.to_le_bytes())?;
    }
    Ok(())
}

fn write_lc(out: &mut impl Write, lc: LinearCombination<Bls12>) -> io::Result<()> {
    u32_le(out, lc.as_ref().len())?;
    for &(v, coefficient) in lc.as_ref() {
        let (tag, index) = match v.get_unchecked() {
            Index::Input(i) => (0, i),
            Index::Aux(i) => (1, i),
        };
        out.write_all(&[tag])?;
        u32_le(out, index)?;
        write_field(out, coefficient)?;
    }
    Ok(())
}

fn synthesize(cs: &mut Recorder, circuit: impl Circuit<Bls12>) -> io::Result<()> {
    // Phase2 0.2.2 KeypairAssembly: constant one before synthesis, one
    // (input * 0 = 0) density row per primary after it. Domain padding belongs
    // to evaluation, not this stream of ordered constraint occurrences.
    let run = || {
        cs.alloc_input(|| "one", || Ok(Fr::one()))?;
        circuit.synthesize(cs)
    };
    run().map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    for i in 0..cs.primary {
        cs.enforce(|| "density", |lc| lc + Variable::new_unchecked(Index::Input(i)), |lc| lc, |lc| lc);
    }
    match cs.write_error.take() {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Shape(usize, usize, usize);

impl Recorder {
    fn shape(&self) -> Shape {
        Shape(self.primary, self.aux, self.rows)
    }
}

fn capture(directory: &Path, role: &str, tag: u8, circuit: impl Circuit<Bls12>) -> io::Result<Shape> {
    let mut out = BufWriter::with_capacity(1 << 20, File::create(directory.join(format!("{}.r1cs", role)))?);
    out.write_all(b"ZPR1CS01")?;
    out.write_all(&[tag])?;
    out.write_all(&[0; 12])?; // Backpatch the actual streamed dimensions.
    let mut cs = Recorder { matrix: Some(out), ..Recorder::default() };
    synthesize(&mut cs, circuit)?;
    let shape = cs.shape();
    let mut out = cs.matrix.unwrap();
    out.seek(SeekFrom::Start(9))?;
    u32_le(&mut out, shape.0)?;
    u32_le(&mut out, shape.1)?;
    u32_le(&mut out, shape.2)?;
    out.flush()?;
    Ok(shape)
}

fn read<const N: usize>(source: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    source.read_exact(&mut bytes)?;
    Ok(bytes)
}

// Private format of the deterministic offline example generator; this is not
// an interface for wallet witnesses or data obtained from accepted transactions.
fn read_sprout_example(source: &mut impl Read) -> io::Result<JoinSplit> {
    let vpub_old = Some(u64::from_le_bytes(read(source)?));
    let vpub_new = Some(u64::from_le_bytes(read(source)?));
    let rt = Some(read(source)?);
    let h_sig = Some(read(source)?);
    let phi = Some(read(source)?);
    let mut inputs = Vec::with_capacity(2);
    let mut outputs = Vec::with_capacity(2);
    for _ in 0..2 {
        let value = Some(u64::from_le_bytes(read(source)?));
        let a_sk = Some(SpendingKey(read(source)?));
        let rho = Some(UniqueRandomness(read(source)?));
        let r = Some(CommitmentRandomness(read(source)?));
        let mut auth_path = [None; TREE_DEPTH];
        for step in &mut auth_path {
            let sibling = read(source)?;
            let side = match read(source)? {
                [0] => false,
                [1] => true,
                _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "Sprout fixture position bit")),
            };
            *step = Some((sibling, side));
        }
        inputs.push(JSInput { value, a_sk, rho, r, auth_path });
    }
    for _ in 0..2 {
        let value = Some(u64::from_le_bytes(read(source)?));
        let a_pk = Some(PayingKey(read(source)?));
        let r = Some(CommitmentRandomness(read(source)?));
        outputs.push(JSOutput { value, a_pk, r });
    }
    if source.read(&mut [0])? != 0 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "trailing Sprout fixture data"));
    }
    Ok(JoinSplit { vpub_old, vpub_new, h_sig, phi, inputs, outputs, rt })
}

fn capture_sprout(directory: &Path, fixtures: &Path) -> io::Result<()> {
    let shape = capture(directory, "sprout", SPROUT_TAG, JoinSplit {
        vpub_old: None, vpub_new: None, h_sig: None, phi: None, rt: None,
        inputs: (0..2).map(|_| JSInput {
            value: None, a_sk: None, rho: None, r: None, auth_path: [None; TREE_DEPTH],
        }).collect(),
        outputs: (0..2).map(|_| JSOutput { value: None, a_pk: None, r: None }).collect(),
    })?;
    assert_eq!(shape.0, 10);
    assert_eq!(shape.2, 1_989_085 + shape.0);
    println!("sprout: primary={} aux={} rows={}", shape.0, shape.1, shape.2);
    for role in &SPROUT_CASES {
        let example = read_sprout_example(&mut BufReader::new(File::open(fixtures.join(format!("{}.witness", role)))?))?;
        let mut cs = Recorder { assignment: Some((Vec::with_capacity(shape.0), Vec::with_capacity(shape.1))),
                                ..Recorder::default() };
        synthesize(&mut cs, example)?;
        assert_eq!(cs.shape(), shape);
        let (primary, aux) = cs.assignment.unwrap();
        let mut out = BufWriter::with_capacity(1 << 20, File::create(directory.join(format!("{}.assignment", role)))?);
        out.write_all(b"ZPRASN01")?;
        out.write_all(&[SPROUT_TAG])?;
        u32_le(&mut out, primary.len())?;
        u32_le(&mut out, aux.len())?;
        for value in primary.into_iter().chain(aux) {
            write_field(&mut out, value)?;
        }
        out.flush()?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    const USAGE: &str = "usage: historical_capture CAPTURE_DIR | --sprout CAPTURE_DIR FIXTURE_DIR";
    let mut args = env::args_os().skip(1);
    let first = args.next().expect(USAGE);
    if first == "--sprout" {
        let directory = args.next().expect(USAGE);
        let fixtures = args.next().expect(USAGE);
        assert!(args.next().is_none(), "{}", USAGE);
        return capture_sprout(Path::new(&directory), Path::new(&fixtures));
    }
    assert!(args.next().is_none(), "{}", USAGE);
    let directory = Path::new(&first);
    let jubjub = JubjubBls12::new();
    capture(directory, "spend", 0, Spend {
        params: &jubjub, value_commitment: None, proof_generation_key: None,
        payment_address: None, commitment_randomness: None, ar: None,
        auth_path: vec![None; 32], anchor: None,
    })?;
    capture(directory, "output", 1, Output {
        params: &jubjub, value_commitment: None, payment_address: None,
        commitment_randomness: None, esk: None,
    })?;
    Ok(())
}
