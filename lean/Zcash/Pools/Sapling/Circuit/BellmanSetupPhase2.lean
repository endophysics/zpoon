module

public import Zcash.Pools.Sapling.Circuit.BellmanSetupCore
public import Zcash.Pools.Sapling.Circuit.BellmanSetupTranscript
public import Zcash.Primitives.Groth16.SaplingCeremonyWire
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Subgroup

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2

open Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)
open SaplingCeremonyWire BellmanSetupPairing

/-- The two radix-2 Lagrange slots yield the public point [τ]G₂ by
    subtraction. Coherence with the selected circuit radix is checked against
    each slot of that radix; no scalar is computed. -/
def tauPoint {raw : ByteArray} (small : Phase1 raw 1) : G2 :=
  G1.add (small.l2.get ⟨0, by decide⟩) (G1.neg (small.l2.get ⟨1, by decide⟩))

private theorem tauPoint_admitted {raw : ByteArray} (small : Phase1 raw 1) :
    G2.Valid (tauPoint small) ∧ G2.inSubgroup (tauPoint small) = true := by
  have p := (small.l2.canonical ⟨0, by decide⟩).affine.valid
  have q := (small.l2.canonical ⟨1, by decide⟩).affine.valid
  exact ⟨G2.valid_add p.1 (G2.valid_neg q.1),
    G2.inSubgroup_add p.1 (G2.valid_neg q.1) p.2 (G2.inSubgroup_neg q.1 q.2)⟩

def points {raw small : ByteArray} {exp : Nat} (p : Phase1 raw exp) (m1 : Phase1 small 1) :
    BellmanSetupBasis.Points :=
  ⟨p.alpha.point, p.betaG1.point, p.betaG2.point, tauPoint m1,
    p.l1.values, p.l2.values, p.alpha1.values, p.beta1.values, p.h.values⟩

private theorem table1_admitted {raw : ByteArray} {offset n : Nat} (p : G1Points raw offset n)
    (i : Nat) (hi : i < p.values.size) :
    G1.Valid (BellmanSetupBasis.at1 p.values i) ∧ (BellmanSetupBasis.at1 p.values i).inSubgroup = true := by
  simpa only [BellmanSetupBasis.at1, Array.getElem?_eq_getElem hi, Option.getD_some] using
    (p.bound i hi).affine.valid

private theorem table2_admitted {raw : ByteArray} {offset n : Nat} (p : G2Points raw offset n)
    (i : Nat) (hi : i < p.values.size) :
    G2.Valid (BellmanSetupBasis.at2 p.values i) ∧ G2.inSubgroup (BellmanSetupBasis.at2 p.values i) = true := by
  simpa only [BellmanSetupBasis.at2, Array.getElem?_eq_getElem hi, Option.getD_some] using
    (p.bound i hi).affine.valid

theorem points_admitted {raw small : ByteArray} {exp : Nat} (p : Phase1 raw exp) (m1 : Phase1 small 1) :
    BellmanSetupBasis.Admitted (points p m1) :=
  ⟨p.alpha.canonical.affine.valid, p.betaG1.canonical.affine.valid, p.betaG2.canonical.affine.valid,
    tauPoint_admitted m1, table1_admitted p.l1, table2_admitted p.l2,
    table1_admitted p.alpha1, table1_admitted p.beta1, table1_admitted p.h⟩

def finalPoints {raw : ByteArray} {n : Nat} {cs : ParameterWire.Counts} (p : Phase2 raw n cs) :
    BellmanSetupCore.Final := ⟨p.key, BellmanSetupBasis.at1 p.h.values, BellmanSetupBasis.at1 p.l.values⟩

theorem final_admitted {raw : ByteArray} {n : Nat} {cs : ParameterWire.Counts} (p : Phase2 raw n cs) :
    BellmanSetupCore.Admitted (finalPoints p) raw cs := by
  refine ⟨p.keyValid, ?_, ?_, ?_, ?_⟩
  · simpa only [finalPoints, p.keyCount] using p.keyPrefix.symm
  · simpa only [finalPoints, p.keyCount] using p.headers
  · intro i hi
    have hb : i < p.h.values.size := by rw [p.h.length]; exact hi
    have h := p.h.bound i hb
    simpa only [finalPoints, BellmanSetupBasis.at1, p.keyCount, Array.getElem?_eq_getElem hb,
      Option.getD_some, ParameterWire.Query.pointBytes, show (ParameterWire.layout n cs).h.width = 96 from rfl] using
      And.intro h.affine.valid.1 (And.intro h.affine.valid.2 h.encoded.symm)
  · intro i hi
    have hb : i < p.l.values.size := by rw [p.l.length]; exact hi
    have h := p.l.bound i hb
    simpa only [finalPoints, BellmanSetupBasis.at1, p.keyCount, Array.getElem?_eq_getElem hb,
      Option.getD_some, ParameterWire.Query.pointBytes, show (ParameterWire.layout n cs).l.width = 96 from rfl] using
      And.intro h.affine.valid.1 (And.intro h.affine.valid.2 (And.intro h.finite h.encoded.symm))

def record {raw : ByteArray} {offset : Nat} (c : Contribution raw offset) : BellmanSetupTranscript.Record :=
  ⟨c.deltaAfter.point, c.s.point, c.sDelta.point, c.rDelta.point, c.transcript, c.bytes,
    c.deltaAfter.canonical.affine.valid, c.s.canonical.affine.valid, c.sDelta.canonical.affine.valid,
    c.rDelta.canonical.affine.valid⟩

/-- Replay the original physical suffix slices, not re-encoded records. -/
def records {raw : ByteArray} {n : Nat} {cs : ParameterWire.Counts} (p : Phase2 raw n cs) :
    List BellmanSetupTranscript.Record :=
  List.ofFn fun i : Fin p.contributionCount => record (p.contributions.get i)

/-- Literal pre-contribution Bellman serialization in the upstream circuit
    hash, using the reconstructed circuit queries and unit deltas. -/
def initialCore (alpha betaG1 : G1) (betaG2 : G2) (h : Array G1)
    (q : BellmanSetupQueries.Queries) : ByteArray :=
  let appendPoints {P : Type} (encode : P → ByteArray) (out : ByteArray) (ps : Array P) :=
    ps.foldl (fun out p => out ++ encode p) (out ++ KeyWire.countBytes ps.size)
  let key : VerifyingKey := ⟨alpha, betaG1, betaG2, G2.generator, G1.generator, G2.generator, q.ic.toList⟩
  let out := appendPoints KeyWire.encodeG1 key.encode h
  let out := appendPoints KeyWire.encodeG1 out q.l
  let out := appendPoints KeyWire.encodeG1 out q.a
  let out := appendPoints KeyWire.encodeG1 out q.b1
  appendPoints KeyWire.encodeG2 out q.b2

/-- Reconstructed queries and exact pre-contribution core on an already
    density-stripped source matrix. The compiler padding is part of the QAP. -/
def reconstructedInitialCore {raw : ByteArray} {exp : Nat} (sys : R1CS.System)
    (b : Phase1 raw exp) : ByteArray :=
  initialCore b.alpha.point b.betaG1.point b.betaG2.point b.h.values
    (BellmanSetupQueries.compute sys b.l1.values b.l2.values b.alpha1.values b.beta1.values)

private theorem basis_matches {sys : R1CS.System} {p : BellmanSetupBasis.Points} {tau alpha beta : Fr}
    (h : BellmanSetupBasis.Consistent p sys tau alpha beta) :
    BellmanSetupQueries.BasisMatches sys ⟨tau, alpha, beta, 1, 1⟩ p.l1 p.l2 p.alpha1 p.beta1 := by
  refine ⟨⟨h.covers.l1, ?_⟩, ⟨h.covers.l2, ?_⟩, ⟨h.covers.alpha1, ?_⟩, ⟨h.covers.beta1, ?_⟩⟩
  · intro i hi
    have hp := h.l1 i (h.covers.l1 ▸ hi)
    simpa only [BellmanSetupBasis.at1, Array.getElem?_eq_getElem hi, Option.getD_some] using
      And.intro hp.1 (rep1_point hp)
  · intro i hi
    have hp := h.l2 i (h.covers.l2 ▸ hi)
    simpa only [BellmanSetupBasis.at2, Array.getElem?_eq_getElem hi, Option.getD_some] using
      And.intro hp.1 (rep2_point hp)
  · intro i hi
    have hp := h.alpha1 i (h.covers.alpha1 ▸ hi)
    simpa only [BellmanSetupBasis.at1, Array.getElem?_eq_getElem hi, Option.getD_some] using
      And.intro hp.1 (rep1_point hp)
  · intro i hi
    have hp := h.beta1 i (h.covers.beta1 ▸ hi)
    simpa only [BellmanSetupBasis.at1, Array.getElem?_eq_getElem hi, Option.getD_some] using
      And.intro hp.1 (rep1_point hp)

/-- Independent basis and core checks imply all of the Bellman query
    equations on the same matrix and original file, with unit gamma. -/
theorem core_sound {sys : R1CS.System} {raw radix radixOne : ByteArray}
    {n exp : Nat} {cs : ParameterWire.Counts} {b : Phase1 radix exp} {m1 : Phase1 radixOne 1}
    {f : Phase2 raw n cs} {eval : Evaluator}
    (supported : BellmanQAP.Supported sys)
    (basisOK : BellmanSetupBasis.check (points b m1) sys eval = true)
    (coreOK : BellmanSetupCore.check (points b m1)
      (BellmanSetupQueries.compute sys b.l1.values b.l2.values b.alpha1.values b.beta1.values)
      (finalPoints f) raw cs eval = true) :
    ∃ s : BellmanParameters.Scalars, s.gamma = 1 ∧ BellmanParameters.Matches sys s f.key raw cs := by
  obtain ⟨_, _, _, basis⟩ := BellmanSetupBasis.check_sound supported (points_admitted b m1) basisOK
  exact BellmanSetupCore.check_sound supported basis
    (BellmanSetupQueries.compute_eq_commitments (basis_matches basis) rfl rfl) (final_admitted f) coreOK

end Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2
