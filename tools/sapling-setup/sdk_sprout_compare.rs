//! Compare the pinned current SDK synthesis directly to the archived matrix.
//! Staged beside the unmodified zcash_proofs Sprout module by capture_sprout.py.
use bellman::{Circuit, ConstraintSystem, Index, LinearCombination, SynthesisError, Variable};
use bls12_381::Scalar;
use group::ff::Field;
use std::{env, fs::File, io::{self, BufReader, Read}};

mod sprout;
use sprout::{JoinSplit, JsInput, JsOutput, TREE_DEPTH};

struct Compare {
    reader: BufReader<File>,
    primary: usize,
    auxiliary: usize,
    rows: usize,
}

fn read<const N: usize>(source: &mut impl Read) -> io::Result<[u8; N]> {
    let mut bytes = [0; N];
    source.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn count(source: &mut impl Read) -> io::Result<usize> {
    Ok(u32::from_le_bytes(read(source)?) as usize)
}

impl ConstraintSystem<Scalar> for Compare {
    type Root = Self;

    fn alloc<F, A, AR>(&mut self, _: A, _: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Scalar, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        let i = self.auxiliary;
        self.auxiliary += 1;
        Ok(Variable::new_unchecked(Index::Aux(i)))
    }

    fn alloc_input<F, A, AR>(&mut self, _: A, _: F) -> Result<Variable, SynthesisError>
    where F: FnOnce() -> Result<Scalar, SynthesisError>, A: FnOnce() -> AR, AR: Into<String> {
        let i = self.primary;
        self.primary += 1;
        Ok(Variable::new_unchecked(Index::Input(i)))
    }

    fn enforce<A, AR, LA, LB, LC>(&mut self, _: A, a: LA, b: LB, c: LC)
    where A: FnOnce() -> AR, AR: Into<String>,
          LA: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar>,
          LB: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar>,
          LC: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar> {
        let row = [a(LinearCombination::zero()), b(LinearCombination::zero()), c(LinearCombination::zero())];
        for (column, lc) in row.iter().enumerate() {
            let archived = count(&mut self.reader).expect("archived term count");
            assert_eq!(lc.as_ref().len(), archived, "term count at row {}, form {}", self.rows, column);
            for (term, &(var, coeff)) in lc.as_ref().iter().enumerate() {
                let mut expected = [0; 37];
                let (tag, index) = match var.get_unchecked() {
                    Index::Input(i) => (0, i),
                    Index::Aux(i) => (1, i),
                };
                expected[0] = tag;
                expected[1..5].copy_from_slice(&u32::try_from(index).expect("wire index").to_le_bytes());
                expected[5..].copy_from_slice(&coeff.to_bytes());
                assert_eq!(expected, read(&mut self.reader).expect("archived term"),
                           "ordered term {} at row {}, form {}", term, self.rows, column);
            }
        }
        self.rows += 1;
    }

    fn push_namespace<NR, N>(&mut self, _: N) where NR: Into<String>, N: FnOnce() -> NR {}
    fn pop_namespace(&mut self) {}
    fn get_root(&mut self) -> &mut Self::Root { self }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let path = args.next().expect("usage: sdk_sprout_compare ARCHIVED_R1CS");
    assert!(args.next().is_none(), "usage: sdk_sprout_compare ARCHIVED_R1CS");
    let mut reader = BufReader::with_capacity(1 << 20, File::open(path)?);
    assert_eq!(&read::<9>(&mut reader)?, b"ZPR1CS01\x02");
    let primary = count(&mut reader)?;
    let auxiliary = count(&mut reader)?;
    let rows = count(&mut reader)?;
    let mut cs = Compare { reader, primary: 0, auxiliary: 0, rows: 0 };
    cs.alloc_input(|| "one", || Ok(Scalar::ONE))?;
    JoinSplit {
        vpub_old: None, vpub_new: None, h_sig: None, phi: None, rt: None,
        inputs: (0..2).map(|_| JsInput {
            value: None, a_sk: None, rho: None, r: None, auth_path: [None; TREE_DEPTH],
        }).collect(),
        outputs: (0..2).map(|_| JsOutput { value: None, a_pk: None, r: None }).collect(),
    }.synthesize(&mut cs)?;
    for i in 0..cs.primary {
        cs.enforce(|| "density", |lc| lc + Variable::new_unchecked(Index::Input(i)), |lc| lc, |lc| lc);
    }
    assert_eq!((cs.primary, cs.auxiliary, cs.rows), (primary, auxiliary, rows));
    assert_eq!(0, cs.reader.read(&mut [0])?, "trailing archive data");
    println!("SDK Sprout and archived Sprout have identical ordered terms: primary={primary} aux={auxiliary} rows={rows}");
    Ok(())
}
