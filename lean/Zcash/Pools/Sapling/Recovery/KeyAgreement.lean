module

public import Zcash.Pools.Sapling.Recovery.Spec
public import Zcash.Pools.Sapling.Statement.JubjubOrder

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

open Statement Statement.Jubjub Zcash.Encoding.Fields Zcash.Types

/-- The selected recovery rule is stronger than nonsmall-order admission.
    `InSubgroup` uses full-group integer scaling by the prime order. -/
def Recipient (p : Represented) : Prop := group.InSubgroup p.val ∧ p.val ≠ group.identity

/-- Keep the raw decoder's full-group domain independent of the recovery rule. -/
def admit (raw : ByteArray) : Option {p : Represented // Recipient p} := do
  let p ← decode raw
  if h : group.scale (Int.ofNat jubjubR) p.val = group.identity ∧ p.val ≠ group.identity then
    some ⟨p, ⟨p.property, h.1⟩, h.2⟩
  else none

def admitBytes (raw : ByteArray) : Option ByteArray :=
  (admit raw).map (fun p => encode p.val)

theorem admit_iff {raw : ByteArray} {p : {p : Represented // Recipient p}} :
    admit raw = some p ↔ encode p.val = raw := by
  constructor
  · intro h
    unfold admit at h
    cases hd : decode raw with
    | none => simp [hd, bind, Option.bind] at h
    | some q =>
      simp only [hd, bind, Option.bind] at h
      split at h
      · have eq := congrArg Subtype.val (Option.some.inj h)
        exact decode_readback (eq ▸ hd)
      · contradiction
  · intro h
    have ok : group.scale (Int.ofNat jubjubR) p.val.val = group.identity ∧
        p.val.val ≠ group.identity := ⟨p.property.1.2, p.property.2⟩
    simp only [admit, decode_exact.mpr h, bind, Option.bind, dite_eq_left ok]

theorem admitBytes_iff {raw out : ByteArray} : admitBytes raw = some out ↔
    ∃ p : Represented, Recipient p ∧ encode p = raw ∧ out = raw := by
  constructor
  · intro h
    obtain ⟨p, hp, ho⟩ := Option.map_eq_some_iff.mp h
    exact ⟨p.val, p.property, admit_iff.mp hp, ho.symm.trans (admit_iff.mp hp)⟩
  · rintro ⟨p, hp, hb, rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨⟨p, hp⟩, admit_iff.mpr hb, hb⟩

def scaleInteger (n : Int) (p : Represented) : Represented :=
  ⟨group.scale n p.val, laws.scaleClosed n p.val p.property⟩

theorem scaleInteger_spec (n : Int) (p : Represented) :
    toAffine (scaleInteger n p) = n • toAffine p := by
  have h : scaleInteger n p = ofAffine (n • toAffine p) := Subtype.ext (scale_refines n p)
  rw [h, toAffine_ofAffine]

/-- No scalar-field parser or reduction: all 256-bit integers are permitted,
    including in calls with full-group (possibly mixed-order) points. -/
def mulBytes (scalar point : ByteArray) : Option ByteArray :=
  if scalar.size = 32 then (decode point).map (fun p => encode (scaleInteger (Int.ofNat (number scalar)) p))
  else none

theorem mulBytes_iff {scalar point out : ByteArray} : mulBytes scalar point = some out ↔
    scalar.size = 32 ∧ ∃ p : Represented,
      encode p = point ∧ encode (scaleInteger (Int.ofNat (number scalar)) p) = out := by
  by_cases hs : scalar.size = 32
  · simp only [mulBytes, hs, ite_true, Option.map_eq_some_iff, true_and, decode_exact]
  · simp [mulBytes, hs]

abbrev PrivateScalar := Fin jubjubR

def derivePublic (s : PrivateScalar) (base : Represented) : Represented :=
  scaleInteger (Int.ofNat s.val) base

def agree (s : PrivateScalar) (publicKey : Represented) : Represented :=
  scaleInteger (Int.ofNat (8 * s.val)) publicKey

theorem agree_derivePublic (a b : PrivateScalar) (base : Represented) :
    agree a (derivePublic b base) = agree b (derivePublic a base) := by
  apply representation.injective
  change toAffine (scaleInteger _ (scaleInteger _ _)) = toAffine (scaleInteger _ (scaleInteger _ _))
  simp only [scaleInteger_spec, ← mul_zsmul]
  apply congrArg (· • toAffine base)
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat]
  simp only [mul_assoc]
  rw [mul_comm (a.val : Int) (b.val : Int)]

theorem cofactored_fits (s : PrivateScalar) : 8 * s.val < 2^256 :=
  (Nat.mul_lt_mul_of_pos_left s.isLt (by decide)).trans (by decide)

@[simp] theorem le_size (width n : Nat) : (le width n).size = width := by
  simpa [le] using appendLE_size ByteArray.empty width n

theorem number_le (width n : Nat) (fits : n < 256^width) : number (le width n) = n := by
  unfold number le
  rw [show (appendLE ByteArray.empty width n).size = width from le_size width n,
    show (0 : Nat) = ByteArray.empty.size from rfl, appendLE_value, Nat.mod_eq_of_lt fits]

theorem scalar_iff {raw : ByteArray} (width : raw.size = 32) :
    number raw < scalarModulus ↔ ∃ s : PrivateScalar, raw = le 32 s.val := by
  constructor
  · intro h
    refine ⟨⟨number raw, h⟩, ?_⟩
    have read : (Hash32.ofWireBytes32 raw width).toNat = number raw := by
      unfold Hash32.ofWireBytes32 number
      rw [BitVec.toNat_ofNat, width]
      exact Nat.mod_eq_of_lt (littleEndianValue_in_range raw 0 32)
    have original := Hash32.toWireBytes_ofWireBytes32 raw width
    change le 32 (Hash32.ofWireBytes32 raw width).toNat = raw at original
    rw [read] at original
    exact original.symm
  · rintro ⟨s, rfl⟩
    rw [number_le 32 _ (s.isLt.trans (by decide))]
    exact s.isLt

theorem mulBytes_agree (s : PrivateScalar) (p : Represented) :
    mulBytes (le 32 (8*s.val)) (encode p) = some (encode (agree s p)) := by
  apply mulBytes_iff.mpr
  refine ⟨le_size .., p, rfl, ?_⟩
  rw [number_le 32 _ (cofactored_fits s)]
  rfl

theorem mulBytes_derivePublic (s : PrivateScalar) (p : Represented) :
    mulBytes (le 32 s.val) (encode p) = some (encode (derivePublic s p)) := by
  apply mulBytes_iff.mpr
  refine ⟨le_size .., p, rfl, ?_⟩
  rw [number_le 32 _ (s.isLt.trans (by decide))]
  rfl

end Zcash.Pools.Sapling.Recovery
