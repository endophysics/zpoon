module

public import Zcash.Primitives.Pallas.GroupHash.XMD
public import Zcash.Primitives.Pallas.GroupHash.Map
public import Zcash.Primitives.Pallas.Decode

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open Zcash.Pools.Orchard.Statement
open CompElliptic.CurveForms.ShortWeierstrass
open CompElliptic.Curves.Pasta.Pallas (iso isoCurve)

/-- `concretegrouphashpallasandvesta`, Pallas only. Independent stage witnesses
    constrain the octets, the two signed affine lifts and the group equation.
    In particular the image of the sum can be the identity. -/
def Derives (d m : List UInt8) (p : Point) : Prop :=
  ∃ (e : Expansion) (q₀ q₁ : SWPoint isoCurve), Expands d m e ∧
    Maps (toField e.u0) q₀ ∧ Maps (toField e.u1) q₁ ∧ toSW p = iso.map (q₀ + q₁)

/-- `none` is a length violation, not the group's identity. No cofactor
    multiplication, retries, string conversions or operational quotas. -/
def hash (d m : List UInt8) : Option Point :=
  if _ : Admitted d m then
    let e := expand d m
    some (fromSW (combine (toField e.u0) (toField e.u1)))
  else none

theorem hash_eq_some_iff {d m : List UInt8} {p : Point} :
    hash d m = some p ↔ Derives d m p := by
  constructor
  · intro h
    unfold hash at h
    split at h
    · rename_i legal
      obtain rfl := Option.some.inj h
      exact ⟨expand d m, _, _, expand_refines legal, (maps_iff _ _).mpr rfl,
        (maps_iff _ _).mpr rfl, toSW_fromSW _⟩
    · contradiction
  · rintro ⟨e, q₀, q₁, hx, h₀, h₁, hp⟩
    obtain ⟨legal, rfl⟩ := expands_iff.mp hx
    obtain rfl := (maps_iff _ _).mp h₀
    obtain rfl := (maps_iff _ _).mp h₁
    rw [hash, dite_eq_left legal]
    exact congrArg some (toSW_injective ((toSW_fromSW _).trans hp.symm))

theorem hash_eq_none_iff {d m : List UInt8} : hash d m = none ↔ ¬ Admitted d m := by
  unfold hash
  split <;> simp_all

theorem exists_unique {d m : List UInt8} (h : Admitted d m) : ∃! p, Derives d m p := by
  simp only [← hash_eq_some_iff, hash, dite_eq_left h, Option.some.injEq]
  exact ⟨_, rfl, fun _ e => e.symm⟩

/-- The selected canonical 32-octet wire form, including the zero sentinel. -/
theorem encoding {d m : List UInt8} {p : Point} (h : Derives d m p) :
    (hash d m).map encode = some ⟨(CompElliptic.toBytes (toSW p)).toArray⟩ ∧
    decodeBytes (encode p) = some p := by
  rw [← hash_eq_some_iff] at h
  rw [h, Option.map_some]
  exact ⟨congrArg some (ByteArray.ext (encode_eq p)), decodeBytes_encode p⟩

/-- Textual sites use the original UTF-8 bytes, with no normalization or NUL
    termination. The chunk message is binary and must use `hash` directly. -/
def text (d m : String) : Option Point := hash d.toUTF8.data.toList m.toUTF8.data.toList

theorem text_bytes (d m : String) : text d m = hash d.toUTF8.data.toList m.toUTF8.data.toList := rfl

/-- Extend the *partial* byte API to the existing total textual interpreter.
    Only out-of-domain strings retain the caller's interpretation. -/
def specialize (other : Primitives) : Primitives :=
  { other with groupHash := fun d m => match text d m with
      | some p => p
      | none => other.groupHash d m }

theorem specialize_eq (other : Primitives) {d m : String} {p : Point}
    (ok : hash d.toUTF8.data.toList m.toUTF8.data.toList = some p) :
    (specialize other).groupHash d m = p := by
  simp only [specialize, text_bytes, ok]

end Zcash.Primitives.Pallas.GroupHash
