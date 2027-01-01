module

public import Zcash.Primitives.PHGR.Key
import Zcash.Primitives.EthLib.Base.Proofs.ByteOrder
public import Zcash.Primitives.PHGR.FieldLaws

/-! Small proof adapters for the fixed key. The list view avoids repeatedly
normalizing `ByteArray.copySlice` when checking the original byte offsets. -/

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening.PhgrRepresentation

open EthLib.Base Zcash.Primitives.PHGR

theorem appendBytes (blocks : List ByteArray) (acc : ByteArray) :
    (blocks.foldl ByteArray.fastAppend acc).data.toList =
      acc.data.toList ++ blocks.flatMap (·.data.toList) := by
  induction blocks generalizing acc with
  | nil => simp
  | cons block rest ih =>
    rw [List.foldl_cons, ih, ← ByteArray.append_eq_fastAppend, ByteArray.append_eq,
      ByteArray.toList_data_append, List.flatMap_cons, List.append_assoc]

theorem sizeFromList {bytes : ByteArray} {wire : List UInt8}
    (h : bytes.data.toList = wire) : bytes.size = wire.length := by
  rw [← h, Array.length_toList, ByteArray.size_data]

theorem headerFromList {bytes header : ByteArray} {wire : List UInt8} {start stop : Nat}
    (h : bytes.data.toList = wire) (slice : wire.extract start stop = header.data.toList) :
    bytes.extract start stop = header := by
  cases header
  apply congrArg ByteArray.mk
  change (bytes.extract start stop).data = _
  rw [← Array.toList_inj, ByteArray.data_extract, Array.toList_extract, h]
  exact slice

theorem markerFromList {bytes : ByteArray} {wire : List UInt8} {start : Nat}
    (h : bytes.data.toList = wire) (marker : wire[start]! = 48) : bytes[start]! = 48 := by
  rw [← h] at marker
  by_cases bound : start < bytes.size
  · rw [getElem!_pos bytes start bound, ByteArray.getElem_eq_getElem_data]
    rw [getElem!_pos _ _ (by simpa only [Array.length_toList, ByteArray.size_data] using bound),
      Array.getElem_toList] at marker
    exact marker
  · rw [getElem!_neg bytes start bound]
    rwa [getElem!_neg _ _ (by simpa only [Array.length_toList, ByteArray.size_data] using bound)] at marker

/-- The selected word is checked for both range and the decoded residue under
Montgomery radix `2^256`. `MontgomeryCoordinate.originalWord` then recovers
exactly the original word, rather than only an equivalent residue. -/
theorem coordinateFromList {bytes : ByteArray} {wire : List UInt8} {start n : Nat}
    (h : bytes.data.toList = wire)
    (ok : let word := (wire.extract start (start + 32)).foldr (fun b acc => b.toNat + 256 * acc) 0
      word < q ∧ n % q = word * montgomeryInv % q) :
    MontgomeryCoordinate bytes start (Fq.ofNat n) := by
  have wordEq : montgomeryWord bytes start =
      (wire.extract start (start + 32)).foldr (fun b acc => b.toNat + 256 * acc) 0 := by
    rw [montgomeryWord, ByteOrder.ofLE_eq_foldr]
    change ((bytes.extract start (start + 32)).data.toList.foldr _ 0) = _
    rw [ByteArray.data_extract, Array.toList_extract, h]
  simpa only [MontgomeryCoordinate, wordEq, Fq.toNat_ofNat] using ok

/-- Check the twist equation without evaluating the inverse of `t + 9`. -/
theorem g2OnCurve {x y : Fq2}
    (ok : (y * y - x * x * x) * Fq2.xi = Fq2.ofFq 3) : G2.OnCurve (.point x y) := by
  have xiNe : Fq2.xi ≠ 0 := by
    intro eq
    exact one_ne_zero (show (1 : Fq) = 0 from congrArg Fq2.im eq)
  change y * y = x * x * x + Fq2.ofFq 3 / Fq2.xi
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp ((eq_div_iff xiNe).mpr ok)

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening.PhgrRepresentation
