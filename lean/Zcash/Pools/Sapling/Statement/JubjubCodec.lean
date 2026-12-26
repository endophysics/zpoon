module

public import Zcash.Pools.Sapling.Statement.JubjubGroup
public import Zcash.Encoding.Words.Proofs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Jubjub

open Zcash.Types
open CompElliptic.Fields

abbrev vWidth : Nat := 2^255

def encodedV (raw : Hash32) : Nat := raw.value % vWidth
def encodedSign (raw : Hash32) : Nat := raw.value / vWidth

def radicand (v : F) : F := (v ^ 2 - 1) / (1 + d * v ^ 2)

theorem square_iff (u v : F) : u^2 = radicand v ↔ v^2 - u^2 = 1 + d*u^2*v^2 := by
  rw [radicand, eq_div_iff (Edwards.decodeDenominator sqrtMinusOne sqrtMinusOne_sq d_nonsquare v)]
  constructor <;> intro h <;> linear_combination -h

theorem negSquare (u v : F) (h : u ^ 2 = radicand v) : (-u)^2 = radicand v := by rw [neg_sq, h]

def encode (p : Represented) : ByteArray := p.val.representation.toWireBytes

private def attach (raw : Hash32) (p : Affine) : Option {p : Represented // p.val.Decodes raw} :=
  if h : (ofAffine p).val.Decodes raw then some ⟨ofAffine p, h⟩ else none

private def solve (v : F) : Option {u : F // u^2 = radicand v} :=
  match hs : sqrtProfile.sqrt? (radicand v) with
  | none => none
  | some u => some ⟨u, (pow_two u).trans (sqrtProfile.sqrt?_mul_self hs)⟩

private def decodeV (raw : Hash32) (v : F) : Option {p : Represented // p.val.Decodes raw} := do
  let u ← solve v
  (attach raw ⟨u.val, v, (square_iff _ _).mp u.property⟩).orElse
    (fun _ => attach raw ⟨-u.val, v, (square_iff _ _).mp (negSquare _ _ u.property)⟩)

/-- ZIP-216 compressed decoder. Try both square roots of the decompression
radicand against the original word. In particular zero is never given sign 1.
No distinct small-order or subgroup rule occurs in this decoder. -/
@[no_expose]
def decodeWord (raw : Hash32) : Option {p : Represented // p.val.Decodes raw} :=
  if h : encodedV raw < jubjubQ then decodeV raw (toField ⟨encodedV raw, h⟩) else none

def decode (raw : ByteArray) : Option Represented :=
  (Hash32.ofWireBytes raw).bind fun word => (decodeWord word).map (·.val)

theorem canonical_read (p : Point) (h : p.Canonical) :
    encodedV p.representation = p.v.val ∧ encodedSign p.representation = p.u.val % 2 := by
  unfold Point.Canonical at h
  have hv : p.v.val < vWidth := lt_trans p.v.isLt (by decide)
  have he : p.v.val + vWidth * (p.u.val % 2) < 2 ^ 256 := by
    rcases Nat.mod_two_eq_zero_or_one p.u.val with hi | hi <;> rw [hi] <;>
      unfold vWidth at * <;> omega
  rw [h]
  change (p.v.val + vWidth * (p.u.val % 2)) % (2^256) % vWidth = _ ∧
    (p.v.val + vWidth * (p.u.val % 2)) % (2^256) / vWidth = _
  rw [Nat.mod_eq_of_lt he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  exact ⟨rfl, by rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, zero_add]⟩

private theorem val_neg (u : F) (h : u ≠ 0) : (-u).val = jubjubQ - u.val := by
  have hp : 0 < u.val := by
    apply Nat.pos_of_ne_zero
    intro hz; apply h; rw [← ZMod.natCast_zmod_val u, hz, Nat.cast_zero]
  have hc : ((jubjubQ - u.val : Nat) : F) = -u := by
    rw [Nat.cast_sub u.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  have hlt : u.val < jubjubQ := u.val_lt
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

private theorem roots {x y : F} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have hf : (x-y)*(x+y) = 0 := by linear_combination h
  exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

/-- Canonical compression is injective on the entire validated domain. -/
theorem unique {p q : Represented} (h : p.val.representation = q.val.representation) : p = q := by
  obtain ⟨hpv, hpu⟩ := canonical_read p.val p.property.2
  obtain ⟨hqv, hqu⟩ := canonical_read q.val q.property.2
  have hv : p.val.v = q.val.v := Fin.ext (hpv.symm.trans ((congrArg encodedV h).trans hqv))
  have hu : p.val.u.val % 2 = q.val.u.val % 2 := hpu.symm.trans ((congrArg encodedSign h).trans hqu)
  have hsq : (toField p.val.u)^2 = (toField q.val.u)^2 := by
    have ep : (toField p.val.u)^2 = radicand (toField p.val.v) := (square_iff _ _).mpr (toAffine p).curve
    have eq : (toField q.val.u)^2 = radicand (toField q.val.v) := (square_iff _ _).mpr (toAffine q).curve
    rw [ep, eq, hv]
  apply Subtype.ext
  apply ext_canonical p.property.2 q.property.2 _ hv
  apply toField_injective
  rcases roots hsq with hxy | hxy
  · exact hxy
  · by_cases hz : toField q.val.u = 0
    · simpa [hz] using hxy
    · have hval := val_neg (toField q.val.u) hz
      rw [← hxy] at hval
      unfold toField at hval
      rw [ZMod.val_natCast_of_lt p.val.u.isLt, ZMod.val_natCast_of_lt q.val.u.isLt] at hval
      have hq := q.val.u.isLt
      have hodd : jubjubQ % 2 = 1 := by decide
      omega

private theorem rootComplete (v u : F) (h : u^2 = radicand v) :
    ∃ r, sqrtProfile.sqrt? (radicand v) = some r := by
  have hs : IsSquare (radicand v) := ⟨u, by simpa [pow_two] using h.symm⟩
  exact sqrtProfile.sqrt?_isSome_of_isSquare hs

/-- All canonical encodings, including the identity and every torsion point,
read back to their unique validated record. -/
theorem decodeWord_complete (p : Represented) :
    (decodeWord p.val.representation).map (·.val) = some p := by
  have hread := (canonical_read p.val p.property.2).1
  have hlt : encodedV p.val.representation < jubjubQ := hread ▸ p.val.v.isLt
  have hv : toField ⟨encodedV p.val.representation, hlt⟩ = toField p.val.v := by
    congr 1; exact Fin.ext hread
  have hc : (toField p.val.u)^2 = radicand (toField p.val.v) :=
    (square_iff _ _).mpr (toAffine p).curve
  obtain ⟨r, hr⟩ := rootComplete _ _ hc
  have hr' : r^2 = radicand (toField p.val.v) := (pow_two r).trans (sqrtProfile.sqrt?_mul_self hr)
  have solved : solve (toField p.val.v) = some ⟨r, hr'⟩ := by
    unfold solve
    split <;> simp_all
  unfold decodeWord
  rw [dite_eq_left hlt, hv, decodeV, solved]
  simp only [bind, Option.bind]
  rcases roots (hc.trans hr'.symm) with h | h
  · let candidate : Affine := ⟨r, toField p.val.v, (square_iff _ _).mp hr'⟩
    have hcand : candidate = toAffine p := Edwards.Affine.ext h.symm rfl
    have eq : ofAffine candidate = p := (congrArg ofAffine hcand).trans (ofAffine_toAffine p)
    dsimp only [candidate] at eq
    simp [attach, eq, Point.Decodes, Option.orElse]
  · let candidate : Affine := ⟨-r, toField p.val.v, (square_iff _ _).mp (negSquare _ _ hr')⟩
    have hcand : candidate = toAffine p := Edwards.Affine.ext h.symm rfl
    have eq : ofAffine candidate = p := (congrArg ofAffine hcand).trans (ofAffine_toAffine p)
    dsimp only [candidate] at eq
    let other := ofAffine (⟨r, toField p.val.v, (square_iff _ _).mp hr'⟩ : Affine)
    by_cases hfirst : other.val.Decodes p.val.representation
    · have hsame : other = p := unique hfirst
      dsimp only [other] at hsame
      simp [attach, hsame, Option.orElse, Point.Decodes]
    · unfold Point.Decodes at hfirst
      dsimp only [other] at hfirst
      simp [attach, hfirst, eq, Option.orElse, Point.Decodes]

theorem decode_encode (p : Represented) : decode (encode p) = some p := by
  simp [encode, decode, decodeWord_complete]

theorem decode_readback {raw : ByteArray} {p : Represented} (h : decode raw = some p) : encode p = raw := by
  unfold decode at h
  cases hw : Hash32.ofWireBytes raw with
  | none => simp [hw] at h
  | some word =>
    cases hd : decodeWord word with
    | none => simp [hw, hd] at h
    | some q =>
      have eq : q.val = p := by simpa [hw, hd] using h
      rw [← eq, encode, q.property]
      exact Hash32.toWireBytes_ofWireBytes hw

theorem decode_exact {raw : ByteArray} {p : Represented} : decode raw = some p ↔ encode p = raw :=
  ⟨decode_readback, fun h => h ▸ decode_encode p⟩

theorem decode_rejects_range (raw : Hash32) (h : jubjubQ ≤ encodedV raw) : decodeWord raw = none := by
  simp [decodeWord, Nat.not_lt_of_ge h]

theorem decode_rejects_nonsquare (raw : Hash32) (h : encodedV raw < jubjubQ)
    (noRoot : ¬ IsSquare (radicand (toField ⟨encodedV raw, h⟩))) : decodeWord raw = none := by
  have solved : solve (toField ⟨encodedV raw, h⟩) = none := by
    unfold solve
    split
    · rfl
    · rename_i opt eq
      exact (noRoot ⟨opt, (sqrtProfile.sqrt?_mul_self eq).symm⟩).elim
  unfold decodeWord
  rw [dite_eq_left h, decodeV, solved]
  rfl

private theorem reject_zero_sign (raw : Hash32) (h : encodedV raw < jubjubQ)
    (hs : encodedSign raw = 1) (hv : (toField ⟨encodedV raw, h⟩)^2 = 1) :
    decodeWord raw = none := by
  cases hd : decodeWord raw with
  | none => rfl
  | some out =>
    have et := canonical_read out.val.val out.val.property.2
    rw [out.property, hs] at et
    have same : out.val.val.v = ⟨encodedV raw, h⟩ := Fin.ext et.1.symm
    have curve : (toField out.val.val.u)^2 = radicand (toField out.val.val.v) :=
      (square_iff _ _).mpr (toAffine out.val).curve
    rw [same, radicand, hv, sub_self, zero_div] at curve
    have z := (pow_eq_zero_iff (by decide : (2 : Nat) ≠ 0)).mp curve
    have zu : out.val.val.u = 0 := toField_injective (z.trans (by decide : toField 0 = 0).symm)
    rw [zu] at et
    simp at et

/-- The two legacy zero-u encodings differ from their canonical words. This
is not an equivalence with the decoder before ZIP 216. -/
theorem rejects_zero_sign_identity : decodeWord (BitVec.ofNat 256 (vWidth+1)) = none :=
  reject_zero_sign _ (by decide) (by decide) (by decide)

theorem rejects_zero_sign_order_two : decodeWord (BitVec.ofNat 256 (vWidth+jubjubQ-1)) = none :=
  reject_zero_sign _ (by decide) (by decide) (by decide)

end Zcash.Pools.Sapling.Statement.Jubjub
