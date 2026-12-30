module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertified
public import Zcash.Pools.Sapling.Circuit.BellmanSetupCore
public import Zcash.Pools.Sapling.Circuit.BellmanSetupTranscript
public import Zcash.Primitives.Groth16.SaplingCeremonyWire
public import Zcash.Primitives.Groth16.SaplingCeremonyChallenge
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Subgroup

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16 EthLib.Base
open EthLib.Cryptography.Bls (G1 G2)
open SaplingCeremonyWire BellmanSetupPairing

/-- The coordinator's archived radices for the two selected circuits. -/
def radixExponent : SaplingCircuitKind → Nat
  | .spend => 17
  | .output => 13

def radixDigest : SaplingCircuitKind → ByteArray
  | .spend => bytesOfVector (ByteOrder.toBE 32 0x1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2)
  | .output => bytesOfVector (ByteOrder.toBE 32 0xa20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387)

def radixOneDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0)

inductive Error where
  | key (cause : DecodeError)
  | matrix (cause : Artifact.Error)
  | publicAdmission
  | radixIdentity
  | radixOneIdentity
  | radixWire (cause : SaplingCeremonyWire.Error)
  | radixOneWire (cause : SaplingCeremonyWire.Error)
  | parameterWire (cause : SaplingCeremonyWire.Error)
  | radixCoherence
  | queryAssociation
  | initialCoreHash
  | contributionCount
  | contribution (cause : BellmanSetupTranscript.Error)
  | finalDelta
  deriving Repr

/-- From the two radix-2 Lagrange slots, recover the public point [τ]G₂,
    never τ. Its coherence with the role-specific radix is checked against
    every slot by the radix checker. -/
private def tauPoint {raw : ByteArray} (small : Phase1 raw 1) : G2 :=
  G1.add (small.l2.get ⟨0, by decide⟩) (G1.neg (small.l2.get ⟨1, by decide⟩))

private theorem tauPoint_admitted {raw : ByteArray} (small : Phase1 raw 1) :
    G2.Valid (tauPoint small) ∧ G2.inSubgroup (tauPoint small) = true := by
  have p := (small.l2.canonical ⟨0, by decide⟩).affine.valid
  have q := (small.l2.canonical ⟨1, by decide⟩).affine.valid
  exact ⟨G2.valid_add p.1 (G2.valid_neg q.1),
    G2.inSubgroup_add p.1 (G2.valid_neg q.1) p.2 (G2.inSubgroup_neg q.1 q.2)⟩

private def points {raw small : ByteArray} {exp : Nat} (p : Phase1 raw exp) (m1 : Phase1 small 1) :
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

private theorem points_admitted {raw small : ByteArray} {exp : Nat} (p : Phase1 raw exp) (m1 : Phase1 small 1) :
    BellmanSetupBasis.Admitted (points p m1) :=
  ⟨p.alpha.canonical.affine.valid, p.betaG1.canonical.affine.valid, p.betaG2.canonical.affine.valid,
    tauPoint_admitted m1, table1_admitted p.l1, table2_admitted p.l2,
    table1_admitted p.alpha1, table1_admitted p.beta1, table1_admitted p.h⟩

private def finalPoints {raw : ByteArray} {n : Nat} {cs : ParameterWire.Counts} (p : Phase2 raw n cs) :
    BellmanSetupCore.Final := ⟨p.key, BellmanSetupBasis.at1 p.h.values, BellmanSetupBasis.at1 p.l.values⟩

private theorem final_admitted {raw : ByteArray} {n : Nat} {cs : ParameterWire.Counts} (p : Phase2 raw n cs) :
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

private def record {raw : ByteArray} {offset : Nat} (c : Contribution raw offset) : BellmanSetupTranscript.Record :=
  ⟨c.deltaAfter.point, c.s.point, c.sDelta.point, c.rDelta.point, c.transcript, c.bytes,
    c.deltaAfter.canonical.affine.valid, c.s.canonical.affine.valid, c.sDelta.canonical.affine.valid,
    c.rDelta.canonical.affine.valid⟩

private def appendPoints {P : Type} (encode : P → ByteArray) (out : ByteArray) (ps : Array P) : ByteArray :=
  ps.foldl (fun out p => out ++ encode p) (out ++ KeyWire.countBytes ps.size)

/-- Literal pre-contribution Bellman serialization in the upstream circuit
    hash, using the reconstructed circuit queries and unit deltas. -/
private def initialCore (p : BellmanSetupBasis.Points) (q : BellmanSetupQueries.Queries) : ByteArray :=
  let key : VerifyingKey := ⟨p.alpha, p.betaG1, p.betaG2, G2.generator, G1.generator, G2.generator, q.ic.toList⟩
  let out := appendPoints KeyWire.encodeG1 key.encode p.h
  let out := appendPoints KeyWire.encodeG1 out q.l
  let out := appendPoints KeyWire.encodeG1 out q.a
  let out := appendPoints KeyWire.encodeG1 out q.b1
  appendPoints KeyWire.encodeG2 out q.b2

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

/-- Offline certification over the complete original bytes. No scalar,
    randomized check result, or caller-supplied algebraic premise enters this
    function. An optional exact evaluator uses the same logical equations. -/
@[no_expose] def certify {k : SaplingCircuitKind} (key : SelectedKey k) (artifact : Artifact.Validated k)
    (raw radix radixOne : ByteArray) (eval : Evaluator := .lean) :
    Except Error (PLift (Certified key artifact raw)) := do
  if admitted : HistoricalSetup.check key artifact raw = true then
    let facts := check_iff.mp admitted
    if (Sha256.hash radix).val != radixDigest k then throw .radixIdentity
    if (Sha256.hash radixOne).val != radixOneDigest then throw .radixOneIdentity
    let b ← (readPhase1 (radixExponent k) radix).mapError .radixWire
    let m1 ← (readPhase1 1 radixOne).mapError .radixOneWire
    let final ← (readPhase2 (k.arity + 1) (counts k) raw).mapError .parameterWire
    if final.contributionCount != 97 then throw .contributionCount
    let p := points b m1
    let f := finalPoints final
    let sys := BellmanQAP.stripDensity artifact.system
    if radixOK : BellmanSetupBasis.check p sys eval = true then
      let q := BellmanSetupQueries.compute sys p.l1 p.l2 p.alpha1 p.beta1
      if coreOK : BellmanSetupCore.check p q f raw (counts k) eval = true then
        if final.csHash != BellmanSetupTranscript.digest (initialCore p q) then throw .initialCoreHash
        let rs := List.ofFn fun i : Fin final.contributionCount => record (final.contributions.get i)
        let step ← (BellmanSetupTranscript.fromUnit SaplingCeremonyChallenge.hashToG2
          (fun h => let ok := SaplingCeremonyChallenge.hashToG2_sound h; ⟨ok.1, ok.2.1⟩)
          final.csHash rs eval).mapError .contribution
        if !step.last.projectiveEq final.key.deltaG1 then throw .finalDelta
        have hs : Algebraic key artifact raw := by
          have eq : final.key = key.key := by
            apply Except.ok.inj (α := VerifyingKey)
            exact (KeyWire.read_iff.mpr ⟨final.keyValid, final.keyCount, final.keyPrefix⟩).symm.trans
              (KeyWire.read_iff.mpr ⟨key.valid, key.arity, facts.keyPrefix.symm⟩)
          obtain ⟨tau, alpha, beta, matchBasis⟩ :=
            BellmanSetupBasis.check_sound facts.supported (points_admitted b m1) radixOK
          have matchQueries := BellmanSetupQueries.compute_eq_commitments (basis_matches matchBasis) rfl rfl
          change ∃ s : BellmanParameters.Scalars, s.gamma = 1 ∧
            BellmanParameters.Matches sys s key.key raw (counts k)
          rw [← eq]
          exact BellmanSetupCore.check_sound facts.supported matchBasis matchQueries (final_admitted final) coreOK
        return ⟨⟨facts, hs⟩⟩
      else throw .queryAssociation
    else throw .radixCoherence
  else throw .publicAdmission

/-- The returned result carries both substantive facts on the same bytes;
    it is not a runtime log, Boolean-to-proof axiom or digest-only receipt. -/
theorem certify_sound {k : SaplingCircuitKind} {key : SelectedKey k} {artifact : Artifact.Validated k}
    {raw radix radixOne : ByteArray} {eval : Evaluator} {checked : PLift (Certified key artifact raw)}
    (_ : certify key artifact raw radix radixOne eval = .ok checked) :
    PublicCertificate key artifact raw ∧ Algebraic key artifact raw :=
  ⟨checked.down.publicFacts, checked.down.algebraic⟩

structure FileCertificate (k : SaplingCircuitKind) where
  key : SelectedKey k
  artifact : Artifact.Validated k
  raw : ByteArray
  cert : Certified key artifact raw

theorem FileCertificate.association {k : SaplingCircuitKind} (f : FileCertificate k) :
    Association f.key f.artifact := f.cert.association

/-- IO exceptions, including inaccessible files and resource failure, are not
    invalid-certificate verdicts. The selected key is pinned in the library. -/
@[no_expose] def certifyFiles (k : SaplingCircuitKind) (matrix params radix radixOne : System.FilePath)
    (eval : Evaluator := .lean) : IO (Except Error (FileCertificate k)) := do
  let matrixBytes ← IO.FS.readBinFile matrix
  let raw ← IO.FS.readBinFile params
  let radixBytes ← IO.FS.readBinFile radix
  let radixOneBytes ← IO.FS.readBinFile radixOne
  return do
    let artifact ← (Artifact.validate k matrixBytes).mapError .matrix
    let key ← (selectedKey k).mapError .key
    let checked ← certify key artifact raw radixBytes radixOneBytes eval
    return ⟨key, artifact, raw, checked.down⟩

end Zcash.Pools.Sapling.Circuit.HistoricalSetup
