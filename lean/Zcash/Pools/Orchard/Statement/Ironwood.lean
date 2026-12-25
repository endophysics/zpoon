import Ironwood.Circuits.Action.Spec
import Zcash.Pools.Orchard.Statement.Ironwood.Primitives
import Zcash.Primitives.Ironwood.Invocation

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Primitives.Ironwood

open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas
open Zcash.Circuits (Fp Fq)
open Zcash.Circuits.Action (PrivateWitness ActionSpec orchardBases)
open Zcash.Circuits.Specs.Sinsemilla

abbrev Compatible (p : Primitives) : Prop :=
  Agreement p orchardBases.noteQ orchardBases.ivkQ orchardBases.merkleQ
    (fun a b => Zcash.Circuits.Poseidon.Hash.ConstantLength.value #v[a, b])

/-- The extra field exists only in the selected circuit. The domain witness
eliminates `none` instead of supplying a default tenth field. -/
def statement (i : PublicInputs) (d : i.CircuitDomain .postNu63) :
    Zcash.Circuits.Action.PublicInputs Fp :=
  ⟨toField i.anchor, (point i.cv).x, (point i.cv).y, toField i.nullifier,
    (point i.rk).x, (point i.rk).y, toField i.cmx, toField (flagField i.enableSpends),
    toField (flagField i.enableOutputs), toField (flagField (i.disableCrossAddress.get d))⟩

def trail (w : PrivateWitness) : Trail where
  left i := if h : i < 32 then w.leftEncoding ⟨i, h⟩ else 0
  right i := if h : i < 32 then w.rightEncoding ⟨i, h⟩ else 0
  side i := if h : i < 32 then w.merkleSide ⟨i, h⟩ else false

/-- Keep the extracted full-width Fq values and the raw path representatives.
The window vectors are auxiliary constraints, not canonical byte strings. -/
def auxiliary (w : PrivateWitness) (valid : w.cmOld.Valid)
    (go : w.gdOld.OnCurve) (ak : w.akP.OnCurve) (po : w.pkdOld.OnCurve)
    (gn : w.gdNew.OnCurve) (pn : w.pkdNew.OnCurve) : AuxiliaryInputs where
  path := (trail w).path
  oldBase := nonzero w.gdOld go
  oldTransmission := nonzero w.pkdOld po
  oldValue := UInt64.ofNat w.vOld.val
  rhoOld := ofField w.rhoOld
  psiOld := ofField w.psiOld
  rcmOld := bits w.rcmOld.2
  cmOld := back w.cmOld valid
  alpha := bits w.alpha.2
  ak := nonzero w.akP ak
  nk := ofField w.nk
  rivk := bits w.rivk.2
  newBase := nonzero w.gdNew gn
  newTransmission := nonzero w.pkdNew pn
  newValue := UInt64.ofNat w.vNew.val
  psiNew := ofField w.psiNew
  rcmNew := bits w.rcmNew.2
  rcv := bits w.rcv.2

private theorem disabled {b : Bool} {v : Fp} (h : v * (1 - toField (flagField b)) = 0) :
    UInt64.ofNat v.val = 0 ∨ b = true := by
  cases b with
  | true => exact Or.inr rfl
  | false =>
    change v * (1 - 0) = 0 at h
    rw [sub_zero, mul_one] at h
    rw [h]; exact Or.inl rfl

/-- Map a particular satisfying upstream private witness; this does not
assume that every verifier success produces one. -/
theorem action {p : Primitives} (agree : Compatible p) (i : PublicInputs)
    (d : i.CircuitDomain .postNu63) (w : PrivateWitness) (ok : ActionSpec (statement i d) w) :
    ∃ a, ActionRelation group p .postNu63 i a ∧
      ∃ valid go ak po gn pn, a = auxiliary w valid go ak po gn pn := by
  obtain ⟨valid, go, ak, po, gn, pn, ho, hn, ⟨hm, cv⟩, nf, rk, ⟨ivk, hI, hpk⟩,
    oldNote, newNote, ⟨root, ⟨nodes, start, finish, steps⟩, gate⟩, delta, spendFlag,
    outputFlag, restriction⟩ := ok
  let a := auxiliary w valid go ak po gn pn
  have vo : a.oldValue.toNat = w.vOld.val := UInt64.toNat_ofNat_of_lt ho
  have vn : a.newValue.toNat = w.vNew.val := UInt64.toNat_ofNat_of_lt hn
  refine ⟨a, ⟨d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, disabled spendFlag, disabled outputFlag, ?_⟩,
    valid, go, ak, po, gn, pn, rfl⟩
  · have eq := agree.note w.rcmOld.2 a.oldBase.val a.oldTransmission.val a.oldValue a.rhoOld a.psiOld
    rw [vo, show point a.oldBase.val = w.gdOld from point_nonzero _ go,
      show point a.oldTransmission.val = w.pkdOld from point_nonzero _ po] at eq
    rcases commitment_guard eq (P := fun x => w.cmOld = x) oldNote with ⟨x, hx, he⟩ | he
    · left
      have hx' : x = a.cmOld := point_injective (he.symm.trans (point_back _ valid).symm)
      exact hx.trans (congrArg some hx')
    · exact Or.inr he
  · by_cases dummy : w.vOld = 0
    · left; change UInt64.ofNat w.vOld.val = 0; rw [dummy]; rfl
    · right
      have ha := sub_eq_zero.mp ((mul_eq_zero.mp gate).resolve_left dummy)
      have path := trail_valid agree.merkle (trail w) nodes steps
      rw [start, finish, ha] at path
      change (trail w).path.Valid p (back w.cmOld valid).extract i.anchor
      rw [extract_back]
      exact path
  · unfold AuxiliaryInputs.net
    rw [vo, vn]
    exact opening i.cv w.vOld w.vNew w.magnitude w.sign w.rcv.2 ho hn hm delta cv
  · apply Function.LeftInverse.injective (f := toField) (g := ofField) ofField_toField
    rw [agree.nullifier, show point a.cmOld = w.cmOld from point_back _ valid]
    exact nf
  · apply spend i.rk a.ak.val w.alpha.2
    rw [show point a.ak.val = w.akP from point_nonzero _ ak]
    exact rk
  · have hi : a.incomingViewingKey p =
        (hashToPoint orchardGenerators.S orchardBases.ivkQ (commitIvkChunks w.akP.x.val w.nk.val)).map
          (fun b => ofField (b + w.rivk.2 • orchardBases.commitIvkR).x) := by
      unfold AuxiliaryInputs.incomingViewingKey
      have ex : a.ak.val.extract = ofField w.akP.x :=
        extract_back w.akP (show w.akP.Valid from .inl ak)
      rw [ex]
      exact agree.ivk w.rivk.2 (ofField w.akP.x) (ofField w.nk)
    rw [hi]
    cases hh : hashToPoint orchardGenerators.S orchardBases.ivkQ (commitIvkChunks w.akP.x.val w.nk.val) with
    | none => exact Or.inl rfl
    | some b =>
      refine Or.inr ⟨ofField ivk, congrArg (fun x => some (ofField x)) (hI b hh).symm, ?_⟩
      apply point_injective
      rw [point_scale, show point a.oldTransmission.val = w.pkdOld from point_nonzero _ po,
        show point a.oldBase.val = w.gdOld from point_nonzero _ go]
      exact hpk
  · have eq := agree.note w.rcmNew.2 a.newBase.val a.newTransmission.val a.newValue i.nullifier a.psiNew
    rw [vn, show point a.newBase.val = w.gdNew from point_nonzero _ gn,
      show point a.newTransmission.val = w.pkdNew from point_nonzero _ pn] at eq
    unfold AuxiliaryInputs.newCommitment
    rcases commitment_guard eq (P := fun x => toField i.cmx = x.x) newNote with ⟨x, hx, he⟩ | he
    · left; rw [show p.noteCommit a.rcmNew _ _ _ _ _ = some x from hx]
      exact congrArg (fun x => some (ofField x)) he.symm
    · right; rw [show p.noteCommit a.rcmNew _ _ _ _ _ = none from he]; rfl
  · intro _
    by_cases h : i.disableCrossAddress.get d = false
    · exact Or.inl ((Option.some_get d).symm.trans (congrArg some h))
    have hb : i.disableCrossAddress.get d = true := by simpa using h
    have on : (statement i d).disableCrossAddress ≠ 0 := by
      change toField (flagField (i.disableCrossAddress.get d)) ≠ 0
      rw [hb]; exact one_ne_zero
    obtain ⟨g, t⟩ := restriction on
    right
    exact ⟨point_injective ((point_nonzero _ go).trans (g.trans (point_nonzero _ gn).symm)),
      point_injective ((point_nonzero _ po).trans (t.trans (point_nonzero _ pn).symm))⟩

/-- One simultaneous choice indexed by the original list. No deduplication. -/
theorem inventory {p : Primitives} (agree : Compatible p) {xs : List PublicInputs}
    (domain : ∀ i ∈ xs, i.CircuitDomain .postNu63)
    (w : Fin xs.length → PrivateWitness)
    (sat : ∀ j, ActionSpec (statement (xs.get j) (domain _ (List.get_mem xs j))) (w j)) :
    ∃ ws, OrderedActions (ActionRelation group p .postNu63) xs ws ∧
      ∀ j : Fin xs.length, ∃ valid go ak po gn pn,
        ws[j.val]? = some (auxiliary (w j) valid go ak po gn pn) := by
  induction xs with
  | nil => exact ⟨[], .nil, fun j => Fin.elim0 j⟩
  | cons x xs ih =>
    obtain ⟨a, ha, h0⟩ := action agree x (domain x (by simp)) (w 0) (sat 0)
    obtain ⟨ws, hw, hrest⟩ := ih (fun i hi => domain i (List.mem_cons_of_mem _ hi))
      (fun j => w j.succ) (fun j => sat j.succ)
    refine ⟨a :: ws, .cons ha hw, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      obtain ⟨valid, go, ak, po, gn, pn, eq⟩ := h0
      exact ⟨valid, go, ak, po, gn, pn, congrArg some eq⟩
    | succ j => exact hrest j

end Zcash.Pools.Orchard.Statement.Ironwood
