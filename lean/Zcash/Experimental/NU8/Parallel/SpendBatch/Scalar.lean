module

public import Zcash.Primitives.Pallas.Concrete
import Zcash.Encoding.Fields.Proofs
import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

open Zcash.Encoding.Fields
open Zcash.Pools.Orchard.Statement (Scalar pallasR)
open Zcash.Primitives

/-- The raw draw space, before checking for zero or a repeated draw. -/
abbrev Coefficient := Fin (2 ^ 128)

/-- `reddsa` 0.6.1 `gen_128_bits` reads the low limb first; its other two
limbs are zero. The worker reads each limb with `u64::from_le_bytes`. -/
def coefficientOfWords (lo hi : UInt64) : Coefficient :=
  ⟨lo.toNat + 2 ^ 64 * hi.toNat, by
    have hl : lo.toNat < 2 ^ 64 := UInt64.toNat_lt_size lo
    have hh : hi.toNat < 2 ^ 64 := UInt64.toNat_lt_size hi
    omega⟩

private theorem littleEndian_split (bytes : ByteArray) (offset lo hi : Nat) :
    littleEndianValue bytes offset (lo + hi) =
      littleEndianValue bytes offset lo + 256 ^ lo * littleEndianValue bytes (offset + lo) hi := by
  induction lo generalizing offset with
  | zero => simp
  | succ lo ih =>
    rw [Nat.succ_add, littleEndianValue_succ, ih, littleEndianValue_succ, Nat.pow_succ]
    rw [show offset + 1 + lo = offset + (lo + 1) by omega]
    ring

/-- The two reads agree with interpreting the entire original 16-byte draw
as an unsigned little-endian integer. The caller supplies the byte extent. -/
theorem coefficientOfWords_eq_littleEndian (bytes : ByteArray) (offset : Nat) :
    (coefficientOfWords (littleEndianValue bytes offset 8).toUInt64
      (littleEndianValue bytes (offset + 8) 8).toUInt64).val =
      littleEndianValue bytes offset 16 := by
  have low : littleEndianValue bytes offset 8 < 2 ^ 64 := littleEndianValue_in_range bytes offset 8
  have high : littleEndianValue bytes (offset + 8) 8 < 2 ^ 64 :=
    littleEndianValue_in_range bytes (offset + 8) 8
  change (littleEndianValue bytes offset 8).toUInt64.toNat +
    2 ^ 64 * (littleEndianValue bytes (offset + 8) 8).toUInt64.toNat = _
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' low, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' high]
  exact (littleEndian_split bytes offset 8 8).symm

theorem coefficientOfWords_injective :
    Function.Injective fun words : UInt64 × UInt64 => coefficientOfWords words.1 words.2 := by
  rintro ⟨lo, hi⟩ ⟨lo', hi'⟩ h
  have same := congrArg Fin.val h
  change lo.toNat + 2 ^ 64 * hi.toNat = lo'.toNat + 2 ^ 64 * hi'.toNat at same
  have hl : lo.toNat < 2 ^ 64 := UInt64.toNat_lt_size lo
  have hl' : lo'.toNat < 2 ^ 64 := UInt64.toNat_lt_size lo'
  have low : lo.toNat = lo'.toNat := by omega
  have high : hi.toNat = hi'.toNat := by omega
  exact Prod.ext (UInt64.toNat_inj.mp low) (UInt64.toNat_inj.mp high)

theorem coefficientOfWords_bijective :
    Function.Bijective fun words : UInt64 × UInt64 => coefficientOfWords words.1 words.2 := by
  refine ⟨coefficientOfWords_injective, fun z => ?_⟩
  let lo := z.val % 2 ^ 64
  let hi := z.val / 2 ^ 64
  have hl : lo < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hh : hi < 2 ^ 64 := by
    have hz := z.isLt
    dsimp [hi]
    omega
  refine ⟨(lo.toUInt64, hi.toUInt64), Fin.ext ?_⟩
  change lo.toUInt64.toNat + 2 ^ 64 * hi.toUInt64.toNat = z.val
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hl, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hh]
  exact Nat.mod_add_div z.val (2 ^ 64)

theorem coefficient_space_lt_order : 2 ^ 128 < pallasR := by decide

/-- The native `Scalar::from_raw([lo, hi, 0, 0])` needs no reduction of
this integer: the whole draw space is smaller than the scalar modulus. -/
def coefficientScalar (z : Coefficient) : Scalar :=
  ⟨z.val, z.isLt.trans coefficient_space_lt_order⟩

theorem coefficientScalar_injective : Function.Injective coefficientScalar :=
  fun _ _ h => Fin.ext (congrArg (fun s : Scalar => s.val) h)

private theorem addOrderOf_eq {e : Pallas.SW} (nonzero : e ≠ 0) : addOrderOf e = pallasR := by
  have h := addOrderOf_dvd_natCard e
  rw [Pallas.card_eq, ← Pallas.scalar_modulus] at h
  rcases CompElliptic.Fields.Pasta.PALLAS_SCALAR_is_prime.eq_one_or_self_of_dvd _ h with one | full
  · exact (nonzero (AddMonoid.addOrderOf_eq_one_iff.mp one)).elim
  · exact full

/-- Every nonidentity point of the checked prime-order group distinguishes
all of the possible draws. -/
theorem coefficient_nsmul_injective {e : Pallas.SW} (nonzero : e ≠ 0) :
    Function.Injective fun z : Coefficient => z.val • e := by
  intro a b same
  rw [nsmul_eq_nsmul_iff_modEq, addOrderOf_eq nonzero] at same
  change a.val % pallasR = b.val % pallasR at same
  have ha : a.val < pallasR := (coefficientScalar a).isLt
  have hb : b.val < pallasR := (coefficientScalar b).isLt
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, ← Fin.ext_iff] at same

theorem coefficient_nsmul_ne_zero {e : Pallas.SW} (point : e ≠ 0)
    {z : Coefficient} (coeff : z.val ≠ 0) : z.val • e ≠ 0 := by
  intro h
  have same : z = 0 := coefficient_nsmul_injective point (h.trans (zero_nsmul e).symm)
  exact coeff (congrArg (fun x : Coefficient => x.val) same)

end Zcash.Experimental.NU8.Parallel.SpendBatch
