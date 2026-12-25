module

public import ZpoonPallas.Wire
public import ZpoonPallas.Interface

public section

namespace ZpoonPallas

open Zcash.Types Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization
open CompElliptic.Fields.Pasta CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta.Pallas (curve)

/-- The nonzero restriction is essential: the identity has no second sign. -/
theorem opposite_sign (y : PallasBaseField) (hy : y ≠ 0) :
    (-y).val % 2 = 1 - y.val % 2 := by
  have : NeZero y := ⟨hy⟩
  rw [ZMod.val_neg_of_ne_zero]
  have lt := ZMod.val_lt y
  have odd : PALLAS_BASE_CARD % 2 = 1 := by decide
  omega

private def rhs (x : BaseField) := toField x ^ 3 + (5 : PallasBaseField)

private theorem root_iff (x : BaseField) (y : PallasBaseField) :
    y * y = rhs x ↔ OnCurve curve.A curve.B (toField x, y) := by
  change _ ↔ y ^ 2 = toField x ^ 3 + 0 * toField x + 5
  rw [zero_mul, _root_.add_zero, pow_two]
  rfl

private def signedRoot (y : PallasBaseField) (sign : Nat) :=
  if y.val % 2 = sign then y else -y

private theorem signedRoot_onCurve {x : BaseField} {y : PallasBaseField}
    (ok : pallasBase.sqrt? (rhs x) = some y) (sign : Nat) :
    OnCurve curve.A curve.B (toField x, signedRoot y sign) := by
  apply (root_iff _ _).mp
  have root := pallasBase.sqrt?_mul_self ok
  unfold signedRoot
  split <;> simpa only [neg_mul_neg] using root

private theorem signedRoot_sign {x : BaseField} {y : PallasBaseField}
    (ok : pallasBase.sqrt? (rhs x) = some y) {sign : Nat} (hs : sign < 2) :
    (signedRoot y sign).val % 2 = sign := by
  have ne := (affine_nonzero ((root_iff x y).mp (pallasBase.sqrt?_mul_self ok))).2
  unfold signedRoot
  split
  · assumption
  · rw [opposite_sign y ne]; omega

private def recover (x : BaseField) (sign : Nat) : Option Point :=
  match h : pallasBase.sqrt? (rhs x) with
  | none => none
  | some y =>
    have on := signedRoot_onCurve h sign
    have nz := affine_nonzero on
    some (.affine x (ofField (signedRoot y sign)) ((equation_iff _ _).mpr on)
      (mt (ZMod.val_eq_zero (toField x)).mp nz.1)
      (mt (ZMod.val_eq_zero (signedRoot y sign)).mp nz.2))

private theorem recover_affine (x u v : BaseField) (h nx ny) (sign : Nat) (hs : sign < 2) :
    recover x sign = some (.affine u v h nx ny) ↔ x.val = u.val ∧ sign = v.val % 2 := by
  by_cases eq : x = u
  · subst u
    have on := (equation_iff x v).mp h
    obtain ⟨y, hy⟩ := pallasBase.sqrt?_isSome_of_isSquare (a := rhs x)
      ⟨toField v, ((root_iff _ _).mpr on).symm⟩
    have parity := signedRoot_sign hy hs
    unfold recover
    split
    · rename_i none
      rw [hy] at none
      contradiction
    · rename_i y' hy'
      obtain rfl := Option.some.inj (hy'.symm.trans hy)
      simp only [Option.some.injEq, Point.affine.injEq, true_and]
      constructor
      · intro same
        exact parity.symm.trans (congrArg (fun z : BaseField => z.val % 2) same)
      · intro same
        rcases y_eq_pm_of_onCurve_x_eq (signedRoot_onCurve hy sign) on with he | he
        · exact congrArg ofField he
        · rw [he, opposite_sign _ (affine_nonzero on).2, toField_val] at parity
          omega
  · have ne : x.val ≠ u.val := fun h => eq (Fin.ext h)
    unfold recover
    split <;> simp [eq, ne]

/-- Raw decompression is total. Reject out-of-range x before any field
    conversion. Use-site identity restrictions belong to the Action plan. -/
def decode (word : Hash32) : Option Point :=
  if word = 0 then some .identity
  else if h : word.value % 2^255 < pallasQ then
    recover ⟨_, h⟩ (word.value / 2^255)
  else none

theorem decode_iff (word : Hash32) (p : Point) :
    decode word = some p ↔ Point.Decodes word p := by
  unfold decode
  split
  · subst word
    rw [Point.decodes_zero_iff, Option.some.injEq, eq_comm]
  · rename_i nz
    split
    · cases p with
      | identity =>
        refine iff_of_false ?_ (Ne.symm nz)
        unfold recover
        split <;> simp
      | affine x y h nx ny =>
        have bound : word.value < 2^256 := word.isLt
        rw [recover_affine _ _ _ _ _ _ (word.value / 2^255) (by omega), Point.decodes_affine_iff]
    · rename_i bad
      exact iff_of_false (by simp) (fun d => bad (Point.decodes_x_bound d))

@[simp] theorem decode_representation (p : Point) : decode p.representation = some p :=
  (decode_iff _ _).mpr rfl

theorem representation_injective : Function.Injective Point.representation := by
  intro p q eq
  exact Option.some.inj (by rw [← decode_representation p, eq, decode_representation])

theorem decode_none_iff (word : Hash32) :
    decode word = none ↔ ¬ ∃ p, Point.Decodes word p := by
  simp only [← decode_iff]
  cases decode word <;> simp

theorem decode_sign_only : decode (BitVec.ofNat 256 (2^255)) = none :=
  (decode_none_iff _).mpr fun ⟨p, h⟩ => Point.not_decodes_sign_only p h

@[expose]
def decodeBytes (bytes : ByteArray) : Option Point :=
  (Hash32.ofWireBytes bytes).bind decode

theorem decodeBytes_iff (bytes : ByteArray) (p : Point) :
    decodeBytes bytes = some p ↔ encode p = bytes := by
  constructor
  · intro h
    obtain ⟨word, hw, hp⟩ := Option.bind_eq_some_iff.mp h
    rw [encode, (decode_iff word p).mp hp]
    exact Hash32.toWireBytes_ofWireBytes hw
  · rintro rfl
    simp [decodeBytes, encode]

@[simp] theorem decodeBytes_encode (p : Point) : decodeBytes (encode p) = some p :=
  (decodeBytes_iff _ _).mpr rfl

@[expose]
def decoder : PointDecoder := fun word => .ok (decode word)

theorem faithful : FaithfulPointDecoder decoder := by
  intro word p
  simp only [decoder, Except.ok.injEq, decode_iff]

theorem refused (word : Hash32) :
    decoder word = .ok none ↔ ¬ ∃ p, Point.Decodes word p := by
  simp only [decoder, Except.ok.injEq, decode_none_iff]

end ZpoonPallas
