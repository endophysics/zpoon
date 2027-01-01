module

public import Zcash.Primitives.PHGR.Verifier
public import Zcash.Primitives.PHGR.GroupLaws
public import Zcash.Primitives.PHGR.EncodingLaws
public import Zcash.Primitives.PHGR.PairingSign

/-! Independent historical specification. Neither the parser, the signed
Miller-product programs, nor the executable scalar conversion occurs in it. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

theorem KeyG1At.onCurve {bytes start p} (h : KeyG1At bytes start p) : G1.OnCurve p := by
  obtain ⟨_,_,_,_,_,_,onCurve⟩ := h
  exact onCurve

theorem RawPoint.RepresentsG1.onCurve {raw : RawPoint} {p} (h : raw.RepresentsG1 p) : G1.OnCurve p := by
  obtain ⟨_,_,_,_,_,_,onCurve⟩ := h
  exact onCurve

theorem KeyQueryAt.onCurve {bytes start ps} (h : KeyQueryAt bytes start ps) : ∀ p ∈ ps, G1.OnCurve p := by
  induction h with
  | nil => simp
  | cons head _ ih => exact List.forall_mem_cons.mpr ⟨KeyG1At.onCurve head, ih⟩

namespace Represented

/-- The nonce-free, dense strong-IC query, with its one implicit constant.
`HistoricalVerification` enforces equality of the two vector lengths. -/
noncomputable def query (base : G1.Point) (ps : List G1) (ns : List Nat)
    (points : ∀ p ∈ ps, G1.OnCurve p) : G1.Point :=
  match ps, ns with
  | p :: tail, n :: rest =>
    query (base + n • G1.representedPoint p (points p (by simp))) tail rest
      (fun p h => points p (List.mem_cons_of_mem _ h))
  | _, _ => base

noncomputable def publicInput (key : SelectedKey) (inputs : List Nat) : G1.Point :=
  query (G1.representedPoint key.key.icBase (KeyG1At.onCurve key.coordinates.icBase)) key.key.ic inputs
    (KeyQueryAt.onCurve key.coordinates.ic)

/-- Historical BCTV14 verification as five independent equalities on
represented pairings. In particular the B equation uses the *first-group*
key element; C and H occur separately on the right of divisibility. -/
def historicalEquations (key : SelectedKey) (inputs : List Nat) {raw} (p : AdmittedProof raw) : Prop :=
  let vk := key.key
  let proof := p.point
  let lhs := G1.representedPoint proof.a (RawPoint.RepresentsG1.onCurve p.represents.a) + publicInput key inputs
  let total := lhs + G1.representedPoint proof.c (RawPoint.RepresentsG1.onCurve p.represents.c)
  optimalAte proof.a vk.alphaA = optimalAte proof.aPrime G2.generator ∧
  optimalAte vk.alphaB proof.b = optimalAte proof.bPrime G2.generator ∧
  optimalAte proof.c vk.alphaC = optimalAte proof.cPrime G2.generator ∧
  optimalAte (coordinates lhs) proof.b = optimalAte proof.h vk.rCZ * optimalAte proof.c G2.generator ∧
  optimalAte proof.k vk.gamma = optimalAte (coordinates total) vk.gammaBeta2 * optimalAte vk.gammaBeta1 proof.b

private theorem query_coordinates (base : G1.Point) (ps : List G1) (ns : List Nat)
    (points : ∀ p ∈ ps, G1.OnCurve p) :
    coordinates (query base ps ns points) =
      (ps.zip ns).foldl (fun acc (p, n) => acc.add (G1.mul n p)) (coordinates base) := by
  induction ps generalizing base ns with
  | nil => cases ns <;> rfl
  | cons p tail ih =>
    cases ns with
    | nil => rfl
    | cons n rest =>
      simp only [query, ih, coordinates_add, coordinates_nsmul, G1.representedPoint,
        coordinates_point, List.zip_cons_cons, List.foldl_cons, G1.mul]

theorem publicInput_coordinates (key : SelectedKey) (inputs : List Nat) (canonical : ∀ n ∈ inputs, n < r) :
    coordinates (publicInput key inputs) = inputCommitment key.key inputs := by
  rw [inputCommitment_eq_fold key.key inputs canonical, publicInput, query_coordinates]
  simp only [G1.representedPoint, coordinates_point]

end Represented

/-- An admitted witness is precisely eight points with the original field
representations and an exact byte length. It has no execution field. -/
structure HistoricalVerification (key : SelectedKey) (inputs : List Nat) (raw : ByteArray) : Prop where
  arity : inputs.length = key.key.ic.length
  canonical : ∀ n ∈ inputs, n < r
  equations : ∃ p : AdmittedProof raw, Represented.historicalEquations key inputs p

theorem verifierEquation_iff_historical (key : SelectedKey) {inputs raw} (p : AdmittedProof raw)
    (canonical : ∀ n ∈ inputs, n < r) :
    VerifierEquation key.key inputs p.point ↔ Represented.historicalEquations key inputs p := by
  have total : G1.OnCurve ((p.point.a.add (inputCommitment key.key inputs)).add p.point.c) := by
    have onCurve := Represented.coordinates_onCurve
      ((G1.representedPoint p.point.a (RawPoint.RepresentsG1.onCurve p.represents.a) + Represented.publicInput key inputs) +
        G1.representedPoint p.point.c (RawPoint.RepresentsG1.onCurve p.represents.c))
    simpa only [Represented.coordinates_add, G1.representedPoint, Represented.coordinates_point,
      Represented.publicInput_coordinates key inputs canonical] using onCurve
  unfold VerifierEquation Represented.historicalEquations
  simp only [commitmentAPairs, commitmentBPairs, commitmentCPairs, divisibilityPairs, consistencyPairs,
    pairingProductOne_iff_eq (RawPoint.RepresentsG1.onCurve p.represents.aPrime),
    pairingProductOne_iff_eq (RawPoint.RepresentsG1.onCurve p.represents.bPrime),
    pairingProductOne_iff_eq (RawPoint.RepresentsG1.onCurve p.represents.cPrime),
    pairingProductOne_iff_eq_mul (RawPoint.RepresentsG1.onCurve p.represents.h) (RawPoint.RepresentsG1.onCurve p.represents.c),
    pairingProductOne_iff_eq_mul total (KeyG1At.onCurve key.coordinates.gammaBeta1),
    pairing_eq_optimalAte, Represented.coordinates_add, G1.representedPoint,
    Represented.coordinates_point, Represented.publicInput_coordinates key inputs canonical]

theorem ProofEquation.historical {key inputs raw} (h : ProofEquation key inputs raw) :
    HistoricalVerification key inputs raw := by
  obtain ⟨p,_,equation⟩ := h.equation
  exact ⟨h.arity.trans key.arity.symm,h.canonical,p,(verifierEquation_iff_historical key p h.canonical).mp equation⟩

/-- No premise that decoding, subgroup admission, a Miller loop, or a
verification program succeeded. Completeness includes byte admission. -/
theorem checkProof_iff_historical {key inputs raw} :
    checkProof key inputs raw = .ok () ↔ HistoricalVerification key inputs raw := by
  rw [checkProof_iff]
  refine ⟨ProofEquation.historical, fun h => ?_⟩
  obtain ⟨p,equations⟩ := h.equations
  exact ⟨h.arity.trans key.arity,h.canonical,p,p.decode,
    (verifierEquation_iff_historical key p h.canonical).mpr equations⟩

end Zcash.Primitives.PHGR
