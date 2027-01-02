import Ironwood.Snark.Keygen.CertificateCheck
import Ironwood.Snark.Keygen.CertificateBasisData
import Ironwood.Snark.Fixtures.SingleAction.Honest.Fixture

/-! Read the fixture's sequential monomial basis once. The coordinate witness is
checked in blocks so no window reduces field-valued fixture decoding again. -/

namespace Zcash.Snark.Keygen

open Zcash.Snark.Fixture Zcash.Arithmetic CompElliptic.Curves.Pasta
open Fast.NatKernel Fast.Projective.PVes CertificateMsm

/-- The basis used by the original certificate's monomial committer. -/
def actionMonomialBasis : List P3 :=
  (List.ofFn capturedURS.g).map fun g => ofPVes (ofAffine g)

private def streamedBasis : List P3 :=
  (capturedPointCoordinates.take 2048).map (fun c => ofPVes (ofAffine (mkVestaPoint c)))

set_option maxRecDepth 10000 in
private theorem streamedBasis_eq : streamedBasis = actionMonomialBasis := by
  have href : capturedUrsG = (List.range 2048).map capturedPoint := rfl
  have hlen : 2048 ≤ capturedPointCoordinates.length := by decide +kernel
  have hk : 2 ^ capturedURS.k = 2048 := rfl
  refine List.ext_getElem (by simp only [streamedBasis, actionMonomialBasis,
    List.length_map, List.length_take, List.length_ofFn, Nat.min_eq_left hlen, hk]) fun i _ hi' => ?_
  have hi2048 : i < 2048 := by simpa only [actionMonomialBasis, List.length_map,
    List.length_ofFn, hk] using hi'
  simp only [streamedBasis, actionMonomialBasis, List.getElem_map, List.getElem_take,
    List.getElem_ofFn]
  change _ = ofPVes (ofAffine (capturedUrsG.getD i 0))
  have hcapt : capturedUrsG.getD i 0 = capturedPoint i := by
    rw [href, List.getD_eq_getElem _ _ (by simpa using hi2048),
      List.getElem_map, List.getElem_range]
  rw [hcapt]
  simp only [capturedPoint, capturedPoints]
  rw [List.getD_eq_getElem _ 0 (by simp only [List.length_map]; exact hi2048.trans_le hlen),
    List.getElem_map]

private theorem flatten_blocks {α : Type} (gs : List α) (width count : ℕ) :
    ((List.range count).map (fun i => (gs.drop (i * width)).take width)).flatten =
      gs.take (count * width) := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.succ_mul, List.take_add]
    simp

set_option maxRecDepth 20000 in
private theorem checkedBlock (i : Fin 64) :
    ((streamedBasis.drop (i.val * 32)).take 32).map coords =
      (ActionBasisData.blocks[i.val]!).map coords := by
  fin_cases i <;> decide +kernel

/-- The ordinary coordinate table denotes exactly the captured monomial URS. -/
theorem actionMonomialBasis_eq : actionMonomialBasis = ActionBasisData.basis := by
  rw [← streamedBasis_eq, ActionBasisData.basis]
  have hlen : streamedBasis.length ≤ 64 * 32 := by
    simp [streamedBasis]
  rw [← List.take_of_length_le hlen, ← flatten_blocks streamedBasis 32 64]
  apply congrArg List.flatten
  refine List.ext_getElem (by decide +kernel) fun i hi hj => ?_
  have hi' : i < 64 := by simpa only [List.length_map, List.length_range] using hi
  have hiData : i < ActionBasisData.blocks.size := by simpa only [Array.length_toList] using hj
  have h := checkedBlock ⟨i, hi'⟩
  rw [getElem!_pos ActionBasisData.blocks i hiData] at h
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  exact List.map_injective_iff.mpr coords_injective h

end Zcash.Snark.Keygen
