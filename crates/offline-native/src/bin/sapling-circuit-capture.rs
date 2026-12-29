//! Offline capture of the locked Sapling Circuit/ConstraintSystem boundary.
//! No parameters, prover, wallet, network, or production verifier is invoked.

use bellman::{Circuit, ConstraintSystem, Index, LinearCombination, SynthesisError, Variable};
use bls12_381::Scalar;
use sapling_crypto::{
    circuit::{Output, Spend, ValueCommitmentOpening},
    keys::ExpandedSpendingKey,
    merkle_hash,
    value::{NoteValue, ValueCommitTrapdoor, ValueCommitment},
    Diversifier, Note, PaymentAddress, ProofGenerationKey, Rseed, NOTE_COMMITMENT_TREE_DEPTH,
};
use serde_json::{json, Value};
use std::{
    env, fs,
    io::{self, BufWriter, Write},
    path::Path,
};

type Row = [LinearCombination<Scalar>; 3];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Spend = 0,
    Output = 1,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Self::Spend => "spend",
            Self::Output => "output",
        }
    }

    fn explicit_names(self) -> &'static [&'static str] {
        match self {
            Self::Spend => &["rk.u", "rk.v", "cv.u", "cv.v", "anchor", "nf.lo254", "nf.hi2"],
            Self::Output => &["cv.u", "cv.v", "epk.u", "epk.v", "cmu"],
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Input,
    Aux,
    Row,
}

impl Slot {
    fn name(self) -> &'static str {
        match self {
            Self::Input => "input",
            Self::Aux => "aux",
            Self::Row => "row",
        }
    }
}

struct Event {
    slot: Slot,
    index: usize,
    name: String,
}

#[derive(Default)]
struct Assignment {
    input: Vec<Scalar>,
    aux: Vec<Scalar>,
}

impl Assignment {
    fn eval(&self, lc: &LinearCombination<Scalar>) -> Scalar {
        lc.as_ref().iter().fold(Scalar::zero(), |sum, (v, coeff)| {
            let x = match v.get_unchecked() {
                Index::Input(i) => self.input[i],
                Index::Aux(i) => self.aux[i],
            };
            sum + x * coeff
        })
    }
}

#[derive(Default)]
struct Recorder {
    n_input: usize,
    n_aux: usize,
    rows: Vec<Row>,
    scopes: Vec<String>,
    events: Vec<Event>,
    // None mirrors Groth16 KeypairAssembly: allocation closures are not called.
    assignment: Option<Assignment>,
}

impl Recorder {
    fn event(&mut self, slot: Slot, index: usize, annotation: String) {
        let mut name = String::new();
        for scope in &self.scopes {
            name.push_str(scope);
            name.push('/');
        }
        name.push_str(&annotation);
        assert!(!name.contains(['\n', '\r', '\t']));
        self.events.push(Event { slot, index, name });
    }

    fn capture(circuit: impl Circuit<Scalar>, witness: bool) -> Self {
        let mut cs = Self {
            assignment: witness.then(Assignment::default),
            ..Self::default()
        };
        cs.alloc_input(|| "groth16 one", || Ok(Scalar::one()))
            .expect("allocate constant one");
        circuit.synthesize(&mut cs).expect("SDK synthesis");
        assert!(cs.scopes.is_empty());
        // Both Groth16 0.2.2 generator.rs and prover.rs append these after
        // Circuit::synthesize, including the row for Input(0).
        for i in 0..cs.n_input {
            cs.enforce(
                || format!("groth16 input density/{i}"),
                |lc| lc + Variable::new_unchecked(Index::Input(i)),
                |lc| lc,
                |lc| lc,
            );
        }
        cs
    }
}

impl ConstraintSystem<Scalar> for Recorder {
    type Root = Self;

    fn alloc<F, A, AR>(&mut self, annotation: A, f: F) -> Result<Variable, SynthesisError>
    where
        F: FnOnce() -> Result<Scalar, SynthesisError>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        if let Some(w) = &mut self.assignment {
            w.aux.push(f()?);
        }
        let i = self.n_aux;
        self.n_aux += 1;
        self.event(Slot::Aux, i, annotation().into());
        Ok(Variable::new_unchecked(Index::Aux(i)))
    }

    fn alloc_input<F, A, AR>(&mut self, annotation: A, f: F) -> Result<Variable, SynthesisError>
    where
        F: FnOnce() -> Result<Scalar, SynthesisError>,
        A: FnOnce() -> AR,
        AR: Into<String>,
    {
        if let Some(w) = &mut self.assignment {
            w.input.push(f()?);
        }
        let i = self.n_input;
        self.n_input += 1;
        self.event(Slot::Input, i, annotation().into());
        Ok(Variable::new_unchecked(Index::Input(i)))
    }

    fn enforce<A, AR, LA, LB, LC>(&mut self, annotation: A, a: LA, b: LB, c: LC)
    where
        A: FnOnce() -> AR,
        AR: Into<String>,
        LA: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar>,
        LB: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar>,
        LC: FnOnce(LinearCombination<Scalar>) -> LinearCombination<Scalar>,
    {
        self.event(Slot::Row, self.rows.len(), annotation().into());
        self.rows.push([
            a(LinearCombination::zero()),
            b(LinearCombination::zero()),
            c(LinearCombination::zero()),
        ]);
    }

    fn push_namespace<NR, N>(&mut self, name: N)
    where
        NR: Into<String>,
        N: FnOnce() -> NR,
    {
        self.scopes.push(name().into());
    }

    fn pop_namespace(&mut self) {
        self.scopes.pop().expect("balanced Bellman namespace");
    }

    fn get_root(&mut self) -> &mut Self::Root {
        self
    }
}

fn u32_le(w: &mut impl Write, n: usize) -> io::Result<()> {
    w.write_all(&u32::try_from(n).expect("capture count fits u32").to_le_bytes())
}

fn open(dir: &Path, name: &str) -> io::Result<BufWriter<fs::File>> {
    fs::File::create(dir.join(name)).map(BufWriter::new)
}

fn header(w: &mut impl Write, magic: &[u8; 8], kind: Kind, cs: &Recorder) -> io::Result<()> {
    w.write_all(magic)?;
    w.write_all(&[kind as u8])?;
    u32_le(w, cs.n_input)?;
    u32_le(w, cs.n_aux)
}

fn save_shape(dir: &Path, kind: Kind, cs: &Recorder) -> io::Result<()> {
    assert_eq!(cs.n_input, kind.explicit_names().len() + 1);
    let mut w = open(dir, &format!("{}.r1cs", kind.name()))?;
    header(&mut w, b"ZPR1CS01", kind, cs)?;
    u32_le(&mut w, cs.rows.len())?;
    for row in &cs.rows {
        for lc in row {
            u32_le(&mut w, lc.as_ref().len())?;
            for (v, coeff) in lc.as_ref() {
                let (tag, index, bound) = match v.get_unchecked() {
                    Index::Input(i) => (0, i, cs.n_input),
                    Index::Aux(i) => (1, i, cs.n_aux),
                };
                assert!(index < bound);
                w.write_all(&[tag])?;
                u32_le(&mut w, index)?;
                w.write_all(&coeff.to_bytes())?;
            }
        }
    }
    w.flush()?;
    let mut names = open(dir, &format!("{}.names.tsv", kind.name()))?;
    for e in &cs.events {
        writeln!(names, "{}\t{}\t{}", e.slot.name(), e.index, e.name)?;
    }
    names.flush()?;
    save_projections(dir, kind, cs)
}

// Wire layout of the locked SDK systems. These projections are hints, not a
// certificate authorizing omission of any constraint. Diagnostic names never
// participate; the reader checks the layout against the selected literal rows.
struct Projections<'a> {
    rows: &'a [Row],
    n_input: usize,
    n_aux: usize,
    writer: BufWriter<fs::File>,
}

impl Projections<'_> {
    fn entries(
        &mut self,
        tag: &str,
        slot: Slot,
        indices: impl IntoIterator<Item = usize>,
    ) -> io::Result<()> {
        for i in indices {
            assert!(match slot {
                Slot::Input => i < self.n_input,
                Slot::Aux => i < self.n_aux,
                Slot::Row => i < self.rows.len(),
            }, "{tag}: projection index {i}");
            writeln!(self.writer, "{tag}\t{}\t{i}", slot.name())?;
        }
        Ok(())
    }

    fn packed(&self, row: usize, coordinate: usize) -> &[(Variable, Scalar)] {
        let [a, b, c] = &self.rows[row];
        let terms = c.as_ref();
        assert!(a.as_ref().is_empty() && b.as_ref().is_empty());
        assert_eq!(terms.len(), 256);
        assert!(terms[255].0.get_unchecked() == Index::Aux(coordinate));
        assert_eq!(terms[255].1, -Scalar::one());
        &terms[..255]
    }

    fn repr(&mut self, tag: &str, u_pack: usize, u: usize) -> io::Result<()> {
        // Strict decomposition intersperses helper bits; take the LE bit
        // indices from the actual packing LC, not from allocation adjacency.
        let mut repr = [0; 256];
        let u_bits = self.packed(u_pack, u);
        let v_bits = self.packed(u_pack + 388, u + 1);
        let mut weight = Scalar::one();
        for (i, (&(u_bit, a), &(v_bit, b))) in u_bits.iter().zip(v_bits).enumerate() {
            assert!(a == weight && b == weight, "{tag}: packing coefficient");
            let (Index::Aux(u_bit), Index::Aux(v_bit)) =
                (u_bit.get_unchecked(), v_bit.get_unchecked())
            else {
                panic!("{tag}: non-auxiliary representation bit");
            };
            repr[i] = v_bit;
            if i == 0 {
                repr[255] = u_bit;
            }
            weight = weight.double();
        }
        self.entries(tag, Slot::Aux, repr)
    }
}

fn save_projections(dir: &Path, kind: Kind, cs: &Recorder) -> io::Result<()> {
    use Slot::{Aux, Input, Row};
    let (shape, value, rcm, gd, gd_pack, cm, note) = match kind {
        Kind::Output => ((6, 7821, 7833), 0, 6813, 1263, 1672, 7819, 5836),
        Kind::Spend => ((8, 98638, 98785), 27812, 31605, 24539, 29514, 32611, 30679),
    };
    assert_eq!((cs.n_input, cs.n_aux, cs.rows.len()), shape);
    let mut p = Projections {
        rows: &cs.rows, n_input: cs.n_input, n_aux: cs.n_aux,
        writer: open(dir, &format!("{}.projection.tsv", kind.name()))?,
    };
    p.entries("primary", Input, 0..cs.n_input)?;
    p.entries("value_bits", Aux, value..value + 64)?;
    p.entries("rcv_bits", Aux, value + 255..value + 507)?;
    p.entries("rcm_bits", Aux, rcm..rcm + 252)?;
    p.entries("gd_uv", Aux, gd..gd + 2)?;
    p.repr("gd_repr_bits", gd_pack, gd)?;
    p.entries("cm_uv", Aux, cm..cm + 2)?;
    p.entries("note_hash_rows", Row, note..note + 982)?;
    p.entries("density_rows", Row, cs.rows.len() - cs.n_input..cs.rows.len())?;
    match kind {
        Kind::Output => {
            p.entries("esk_bits", Aux, 2058..2310)?;
            p.entries("pkd_repr_bits", Aux, 5575..5831)?;
            p.entries("epk_rows", Row, 2313..5578)?;
        }
        Kind::Spend => {
            p.entries("ar_bits", Aux, 21..273)?;
            p.entries("nsk_bits", Aux, 1029..1281)?;
            p.entries("ak_uv", Aux, 0..2)?;
            p.repr("ak_repr_bits", 2419, 0)?;
            p.repr("nk_repr_bits", 3195, 2029)?;
            p.repr("pkd_repr_bits", 30290, 27810)?;
            p.repr("rho_repr_bits", 77380, 76902)?;
            p.entries("blake_ivk_rows", Row, 3584..24590)?;
            p.entries("blake_nf_rows", Row, 77769..98775)?;
            // Raw allocated XOR results, not necessarily the polarity of
            // the returned Bellman Boolean. Order is LE word/bit order.
            p.entries("blake_ivk_raw_bits", Aux, 24283..24539)?;
            p.entries("blake_nf_raw_bits", Aux, 98382..98638)?;
            p.entries("pack_nullifier_rows", Row, 98775..98777)?;
            let conditional_root = 76893;
            let [(root, a), (anchor, b)] = cs.rows[conditional_root][0].as_ref() else {
                panic!("conditional root difference");
            };
            let (Index::Aux(root), Index::Aux(anchor)) = (root.get_unchecked(), anchor.get_unchecked()) else {
                panic!("conditional root wires");
            };
            assert!(*a == Scalar::one() && *b == -Scalar::one());
            p.entries("conditional_root", Row, [conditional_root])?;
            p.entries("anchor_aux", Aux, [anchor])?;
            p.entries("root_aux", Aux, [root])?;
            for i in 0..usize::from(NOTE_COMMITMENT_TREE_DEPTH) {
                let pos = cm + 2 + i * 1381;
                let row = 32669 + i * 1382;
                p.entries("position_bits", Aux, [pos])?;
                p.entries("path_siblings", Aux, [pos + 1])?;
                p.entries(&format!("path_left_bits.{i}"), Aux, pos + 4..pos + 259)?;
                p.entries(&format!("path_right_bits.{i}"), Aux, pos + 259..pos + 514)?;
                p.entries(&format!("path_rows.{i}"), Row, row..row + 1382)?;
            }
        }
    }
    p.writer.flush()
}

fn matches_primary(kind: Kind, expected: &[Scalar], actual: &[Scalar]) -> bool {
    expected.len() == kind.explicit_names().len()
        && actual.split_first().is_some_and(|(one, explicit)| *one == Scalar::one() && explicit == expected)
}

fn save_witness(
    dir: &Path,
    kind: Kind,
    case: &str,
    setup: &Recorder,
    circuit: impl Circuit<Scalar>,
    expected: &[Scalar],
    witness_source: Value,
) -> io::Result<()> {
    let cs = Recorder::capture(circuit, true);
    assert_eq!((setup.n_input, setup.n_aux, setup.rows.len()), (cs.n_input, cs.n_aux, cs.rows.len()));
    assert!(setup.events.iter().map(|e| (e.slot, e.index))
        .eq(cs.events.iter().map(|e| (e.slot, e.index))), "allocation or row order changed");
    for (i, (a, b)) in setup.rows.iter().zip(&cs.rows).enumerate() {
        assert!(
            a.iter().zip(b).all(|(a, b)| a.as_ref().len() == b.as_ref().len()
                && a.as_ref().iter().zip(b.as_ref()).all(|((v, x), (w, y))| {
                    v.get_unchecked() == w.get_unchecked() && x == y
                })),
            "literal LC differs in row {i}",
        );
    }
    let assignment = cs.assignment.as_ref().unwrap();
    assert!(matches_primary(kind, expected, &assignment.input));
    let other = if kind == Kind::Output { Kind::Spend } else { Kind::Output };
    let mut changed = assignment.input.clone();
    changed[0] = Scalar::zero();
    assert!(!matches_primary(kind, expected, &changed));
    assert!(!matches_primary(kind, expected, &assignment.input[1..]));
    assert!(!matches_primary(other, expected, &assignment.input));
    changed.push(Scalar::one());
    assert!(!matches_primary(kind, expected, &changed));
    changed.pop();
    changed.copy_from_slice(&assignment.input);
    let i = if kind == Kind::Spend { 6 } else { 1 };
    changed.swap(i, i + 1);
    assert!(!matches_primary(kind, expected, &changed));

    let prefix = format!("{}-{case}", kind.name());
    let mut w = open(dir, &format!("{prefix}.assignment"))?;
    header(&mut w, b"ZPRASN01", kind, &cs)?;
    for v in assignment.input.iter().chain(&assignment.aux) {
        w.write_all(&v.to_bytes())?;
    }
    w.flush()?;
    let mut w = open(dir, &format!("{prefix}.eval"))?;
    w.write_all(b"ZPREVL01")?;
    w.write_all(&[kind as u8])?;
    u32_le(&mut w, cs.rows.len())?;
    for (i, row) in setup.rows.iter().enumerate() {
        let [a, b, c] = row.each_ref().map(|lc| assignment.eval(lc));
        assert_eq!(a * b, c, "{prefix}: unsatisfied row {i}");
        for v in [a, b, c] {
            w.write_all(&v.to_bytes())?;
        }
    }
    w.flush()?;
    save_json(dir, &format!("{prefix}.json"), &json!({
        "kind": kind.name(), "case": case, "witnessSource": witness_source,
        "explicitNames": kind.explicit_names(),
        "explicitSdkNative": expected.iter().map(|x| hex::encode(x.to_bytes())).collect::<Vec<_>>(),
        "primarySynthesized": assignment.input.iter().map(|x| hex::encode(x.to_bytes())).collect::<Vec<_>>(),
        "auxiliaryCount": cs.n_aux, "rowCount": cs.rows.len(),
        "sdkSynthesisRowCount": cs.rows.len() - cs.n_input,
        "setupAndWitnessIdenticalLiteralShape": true,
        "allRowsSatisfied": true,
        "publicRowChecks": {"wrongOneRejected":true,"missingOneRejected":true,
            "extraOneRejected":true,"otherKindRejected":true,
            "swappedCoordinatesOrNullifierLimbsRejected":true},
    }))?;
    println!("{prefix}: {} primary, {} auxiliary, {} rows evaluated", cs.n_input, cs.n_aux, cs.rows.len());
    Ok(())
}

fn save_json(dir: &Path, name: &str, value: &Value) -> io::Result<()> {
    let mut w = open(dir, name)?;
    serde_json::to_writer_pretty(&mut w, value)?;
    writeln!(w)?;
    w.flush()
}

struct Openings {
    pk: ProofGenerationKey,
    address: PaymentAddress,
    value: NoteValue,
    rcv: jubjub::Scalar,
    rcm: jubjub::Scalar,
    ar: jubjub::Scalar,
    esk: jubjub::Scalar,
}

impl Openings {
    fn new(value: u64, high: bool) -> Self {
        let expsk = ExpandedSpendingKey::from_spending_key(b"zpoon/public-circuit-capture/v1").unwrap();
        let mut pk = expsk.proof_generation_key();
        let [rcv, rcm, ar, esk] = if high {
            let r = -jubjub::Scalar::one();
            assert_ne!(r.to_bytes()[31] & 8, 0, "highest of 252 bits set");
            pk = ProofGenerationKey::from_parts(pk.ak().clone(), r).unwrap();
            [r; 4]
        } else {
            [7, 11, 13, 17].map(jubjub::Scalar::from)
        };
        let vk = pk.to_viewing_key();
        let address = (0..=u8::MAX).find_map(|i| {
            let mut d = [0; 11];
            d[0] = i;
            vk.to_payment_address(Diversifier(d))
        }).unwrap();
        Self { pk, address, value: NoteValue::from_raw(value), rcv, rcm, ar, esk }
    }

    fn cv(&self) -> ValueCommitment {
        let rcv = ValueCommitTrapdoor::from_bytes(self.rcv.to_bytes()).unwrap();
        let cv = ValueCommitment::derive(self.value, rcv);
        assert!(bool::from(ValueCommitment::from_bytes_not_small_order(&cv.to_bytes()).is_some()));
        cv
    }

    fn note(&self) -> Note {
        Note::from_parts(self.address, self.value, Rseed::BeforeZip212(self.rcm))
    }

    fn opening(&self) -> ValueCommitmentOpening {
        ValueCommitmentOpening { value: self.value, randomness: self.rcv }
    }

    fn source(&self, cv: &ValueCommitment) -> Value {
        json!({
            "paymentAddress": hex::encode(self.address.to_bytes()), "value": self.value.inner().to_string(),
            "rcv": hex::encode(self.rcv.to_bytes()), "rcm": hex::encode(self.rcm.to_bytes()),
            "cv": hex::encode(cv.to_bytes()), "cmu": hex::encode(self.note().cmu().to_bytes()),
        })
    }
}

fn output(dir: &Path) -> io::Result<()> {
    let kind = Kind::Output;
    let setup = Recorder::capture(Output {
        value_commitment_opening: None, payment_address: None, commitment_randomness: None, esk: None,
    }, false);
    save_shape(dir, kind, &setup)?;
    for (case, value, high) in [("nominal", 42, false), ("zero", 0, false), ("max-high", u64::MAX, true)] {
        let w = Openings::new(value, high);
        let cv = w.cv();
        let cv_point = jubjub::AffinePoint::from(cv.as_inner());
        let gd = w.address.diversifier().g_d().unwrap();
        let epk = jubjub::AffinePoint::from(jubjub::ExtendedPoint::from(gd * w.esk));
        assert!(!bool::from(epk.is_small_order()));
        let cmu = Scalar::from_bytes(&w.note().cmu().to_bytes()).unwrap();
        let expected = [cv_point.get_u(), cv_point.get_v(), epk.get_u(), epk.get_v(), cmu];
        let mut source = w.source(&cv);
        source["esk"] = json!(hex::encode(w.esk.to_bytes()));
        source["epk"] = json!(hex::encode(epk.to_bytes()));
        let circuit = Output {
            value_commitment_opening: Some(w.opening()), payment_address: Some(w.address),
            commitment_randomness: Some(w.rcm), esk: Some(w.esk),
        };
        save_witness(dir, kind, case, &setup, circuit, &expected, source)?;
    }
    Ok(())
}

fn spend(dir: &Path) -> io::Result<()> {
    let kind = Kind::Spend;
    let setup = Recorder::capture(Spend {
        value_commitment_opening: None, proof_generation_key: None, payment_address: None,
        commitment_randomness: None, ar: None, auth_path: vec![None; NOTE_COMMITMENT_TREE_DEPTH as usize],
        anchor: None,
    }, false);
    save_shape(dir, kind, &setup)?;
    for (case, value, high, position) in [
        ("nominal", 42, false, 0x9248_2153u32),
        ("zero-waiver", 0, false, 0),
        ("max-high", u64::MAX, true, u32::MAX),
    ] {
        let w = Openings::new(value, high);
        let cv = w.cv();
        let cv_point = jubjub::AffinePoint::from(cv.as_inner());
        let note = w.note();
        let vk = w.pk.to_viewing_key();
        let rk_bytes = <[u8; 32]>::from(vk.rk(w.ar));
        let rk = jubjub::AffinePoint::from_bytes(rk_bytes).unwrap();
        assert!(!bool::from(rk.is_small_order()));
        let nullifier = note.nf(vk.nk(), u64::from(position)).0;
        let limbs = bellman::gadgets::multipack::compute_multipacking::<Scalar>(
            &bellman::gadgets::multipack::bytes_to_bits_le(&nullifier),
        );
        let mut low = nullifier;
        low[31] &= 0x3f;
        assert_eq!(limbs, [Scalar::from_bytes(&low).unwrap(), Scalar::from(u64::from(nullifier[31] >> 6))]);
        let mut root = note.cmu().to_bytes();
        let mut path = Vec::new();
        let mut siblings = Vec::new();
        for level in 0..NOTE_COMMITMENT_TREE_DEPTH {
            let sibling = Scalar::from(1000 + u64::from(level));
            let bytes = sibling.to_bytes();
            let right = (position >> level) & 1 == 1;
            let (left, right_node) = if right { (&bytes, &root) } else { (&root, &bytes) };
            root = merkle_hash(level as usize, left, right_node);
            path.push(Some((sibling, right)));
            siblings.push(hex::encode(bytes));
        }
        let computed_root = Scalar::from_bytes(&root).unwrap();
        let anchor = if value == 0 { computed_root + Scalar::one() } else { computed_root };
        let expected = [rk.get_u(), rk.get_v(), cv_point.get_u(), cv_point.get_v(), anchor, limbs[0], limbs[1]];
        let mut source = w.source(&cv);
        source["ar"] = json!(hex::encode(w.ar.to_bytes()));
        source["nsk"] = json!(hex::encode(w.pk.nsk().to_bytes()));
        source["rk"] = json!(hex::encode(rk_bytes));
        source["nullifier"] = json!(hex::encode(nullifier));
        source["computedRoot"] = json!(hex::encode(root));
        source["anchor"] = json!(hex::encode(anchor.to_bytes()));
        source["position"] = json!(position);
        source["siblingsBottomUp"] = json!(siblings);
        let circuit = Spend {
            value_commitment_opening: Some(w.opening()), proof_generation_key: Some(w.pk),
            payment_address: Some(w.address), commitment_randomness: Some(w.rcm), ar: Some(w.ar),
            auth_path: path, anchor: Some(anchor),
        };
        save_witness(dir, kind, case, &setup, circuit, &expected, source)?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let dir = args.next().expect("usage: sapling-circuit-capture OUTPUT_DIRECTORY");
    assert!(args.next().is_none(), "usage: sapling-circuit-capture OUTPUT_DIRECTORY");
    let dir = Path::new(&dir);
    fs::create_dir_all(dir)?;
    output(dir)?;
    spend(dir)
}
