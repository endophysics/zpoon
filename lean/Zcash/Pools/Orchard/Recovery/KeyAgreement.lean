module

public import Zcash.Pools.Orchard.Recovery.Spec
public import Zcash.Primitives.Pallas.Concrete

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas Zcash.Encoding.Fields Zcash.Types

/-- The selected Ironwood V3 recipient is canonical and nonidentity.
    Raw Pallas decompression, by contrast, also admits the identity. -/
def admit (raw : ByteArray) : Option {p : Point // p ≠ .identity} := do
  let p ← decodeBytes raw
  match p with
  | .identity => none
  | .affine x y h hx hy => some ⟨.affine x y h hx hy, Point.noConfusion⟩

theorem admit_iff {raw : ByteArray} {p : {p : Point // p ≠ .identity}} :
    admit raw = some p ↔ encode p.val = raw := by
  rcases p with ⟨p, hp⟩
  cases p with
  | identity => exact (hp rfl).elim
  | affine x y h hx hy =>
    rw [← decodeBytes_iff]
    unfold admit
    cases hd : decodeBytes raw with
    | none => simp [bind, Option.bind]
    | some q => cases q <;> simp [bind, Option.bind]

/-- The recipient operation's result is affine xLE || yLE, not the input's
    compressed representation and not a provider-selected format. -/
def affineBytes (p : Point) : ByteArray :=
  appendLE (le 32 p.coordinates.1.val) 32 p.coordinates.2.val

def admitBytes (raw : ByteArray) : Option ByteArray := (admit raw).map (fun p => affineBytes p.val)

theorem admitBytes_iff {raw out : ByteArray} : admitBytes raw = some out ↔
    ∃ p : Point, p ≠ .identity ∧ encode p = raw ∧ affineBytes p = out := by
  constructor
  · intro h
    obtain ⟨p, hp, ho⟩ := Option.map_eq_some_iff.mp h
    exact ⟨p.val, p.property, admit_iff.mp hp, ho⟩
  · rintro ⟨p, hp, hb, ho⟩
    exact Option.map_eq_some_iff.mpr ⟨⟨p, hp⟩, admit_iff.mpr hb, ho⟩

@[simp] theorem le_size (width n : Nat) : (le width n).size = width := by
  simpa [le] using appendLE_size ByteArray.empty width n

theorem number_le (width n : Nat) (fits : n < 256^width) : number (le width n) = n := by
  unfold number le
  rw [show (appendLE ByteArray.empty width n).size = width from le_size width n,
    show (0 : Nat) = ByteArray.empty.size from rfl, appendLE_value, Nat.mod_eq_of_lt fits]

theorem affineBytes_coordinates (p : Point) : affineBytes p =
    le 32 p.coordinates.1.val ++ le 32 p.coordinates.2.val := appendLE_prefix ..

@[simp] theorem affineBytes_size (p : Point) : (affineBytes p).size = 64 := by
  simp [affineBytes_coordinates]

theorem affineBytes_readback (p : Point) :
    number (part (affineBytes p) 0 32) = p.coordinates.1.val ∧
    number (part (affineBytes p) 32 32) = p.coordinates.2.val := by
  have hx : p.coordinates.1.val < 256^32 := p.coordinates.1.isLt.trans (by decide)
  have hy : p.coordinates.2.val < 256^32 := p.coordinates.2.isLt.trans (by decide)
  rw [affineBytes_coordinates]
  constructor
  · have eq : part (le 32 p.coordinates.1.val ++ le 32 p.coordinates.2.val) 0 32 =
        le 32 p.coordinates.1.val := by
      simpa only [part, Nat.zero_add] using ByteArray.extract_append_eq_left
        (a := le 32 p.coordinates.1.val) (b := le 32 p.coordinates.2.val) (le_size ..).symm
    rw [eq, number_le _ _ hx]
  · have eq : part (le 32 p.coordinates.1.val ++ le 32 p.coordinates.2.val) 32 32 =
        le 32 p.coordinates.2.val := by
      simpa only [part] using ByteArray.extract_append_eq_right
        (a := le 32 p.coordinates.1.val) (b := le 32 p.coordinates.2.val)
        (le_size ..).symm (by simp)
    rw [eq, number_le _ _ hy]

/-- The V3 adapter admits only canonical nonzero private scalars. Its
    integer parser is distinct from coordinate decoding and generic scaling. -/
abbrev PrivateScalar := {s : Scalar // 0 < s.val}

def privateScalar (raw : ByteArray) : Option PrivateScalar :=
  if h : raw.size = 32 ∧ 0 < number raw ∧ number raw < scalarModulus then
    some ⟨⟨number raw, h.2.2⟩, h.2.1⟩
  else none

theorem privateScalar_iff {raw : ByteArray} {s : PrivateScalar} :
    privateScalar raw = some s ↔ raw = le 32 s.val.val := by
  constructor
  · intro h
    unfold privateScalar at h
    split at h
    · rename_i ok
      cases Option.some.inj h
      have read : (Hash32.ofWireBytes32 raw ok.1).toNat = number raw := by
        unfold Hash32.ofWireBytes32 number
        rw [BitVec.toNat_ofNat, ok.1]
        exact Nat.mod_eq_of_lt (littleEndianValue_in_range raw 0 32)
      have original := Hash32.toWireBytes_ofWireBytes32 raw ok.1
      change le 32 (Hash32.ofWireBytes32 raw ok.1).toNat = raw at original
      rw [read] at original
      exact original.symm
    · contradiction
  · rintro rfl
    simp only [privateScalar, le_size, number_le 32 _ (s.val.isLt.trans (by decide)),
      true_and, s.property, show s.val.val < scalarModulus from s.val.isLt, dite_true]

def derivePublic (s : PrivateScalar) (base : Point) : Point := group.scale s.val base

def agree (s : PrivateScalar) (publicKey : Point) : Point := derivePublic s publicKey

theorem derivePublic_spec (s : PrivateScalar) (p : Point) :
    toSW (derivePublic s p) = s.val.val • toSW p := toSW_scale ..

theorem agree_derivePublic (a b : PrivateScalar) (p : Point) :
    agree a (derivePublic b p) = agree b (derivePublic a p) := by
  apply toSW_injective
  simp only [agree, derivePublic_spec, ← mul_nsmul]
  rw [Nat.mul_comm a.val.val b.val.val]

/-- Strict scalar domain for both reached multiplications, without any
    cofactor. This leaves `Pallas.scaleBytes`' broader integer API unchanged. -/
def mulBytes (scalar point : ByteArray) : Option ByteArray := do
  let s ← privateScalar scalar
  let p ← decodeBytes point
  return encode (derivePublic s p)

theorem mulBytes_iff {scalar point out : ByteArray} : mulBytes scalar point = some out ↔
    ∃ (s : PrivateScalar) (p : Point), scalar = le 32 s.val.val ∧ encode p = point ∧
      encode (derivePublic s p) = out := by
  simp only [mulBytes, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    privateScalar_iff, decodeBytes_iff]
  constructor
  · rintro ⟨s, hs, p, hp, ho⟩
    exact ⟨s, p, hs, hp, ho⟩
  · rintro ⟨s, p, hs, hp, ho⟩
    exact ⟨s, hs, p, hp, ho⟩

theorem mulBytes_derivePublic (s : PrivateScalar) (p : Point) :
    mulBytes (le 32 s.val.val) (encode p) = some (encode (derivePublic s p)) :=
  mulBytes_iff.mpr ⟨s, p, rfl, rfl, rfl⟩

end Zcash.Pools.Orchard.Recovery
