module

public import Zcash.Pools.Sapling.Statement.JubjubCodec
public import Zcash.Primitives.Blake2b512.Proofs

@[expose] public section

namespace Zcash.Primitives.RedJubjub

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (littleEndianValue)

inductive Role where
  | spendAuth | binding
  deriving DecidableEq, Repr

def Role.base : Role → Point
  | .spendAuth => Coordinates.group.spendBase
  | .binding => Coordinates.group.randomnessBase

def personalization : Blake2b512.Personalization := ⟨"Zcash_RedJubjubH".toUTF8, by decide⟩

abbrev Scalar := Fin jubjubR

def challengeInput (r key : Hash32) (message : ByteArray) : ByteArray :=
  r.toWireBytes ++ key.toWireBytes ++ message

private def hStar (digest : Blake2b512.Digest) : Scalar :=
  Fin.ofNat jubjubR (littleEndianValue digest.val 0 64)

private def challengeBytes (r : ByteArray) (key : Hash32) (message : ByteArray) : Scalar :=
  hStar (Blake2b512.hash personalization (r ++ key.toWireBytes ++ message))

@[no_expose]
def challenge (r key : Hash32) (message : ByteArray) : Scalar :=
  challengeBytes r.toWireBytes key message

def challengeSpec (r key : Hash32) (message : ByteArray) : Scalar :=
  Fin.ofNat jubjubR (littleEndianValue (Blake2b512.Model.hash personalization (challengeInput r key message)).val 0 64)

theorem challenge_eq (r key : Hash32) (message : ByteArray) :
    challenge r key message = challengeSpec r key message := by
  rw [challenge, challengeBytes, Blake2b512.hash_eq_model]; rfl

/-- The SDK equation is cofactored; no further small-order rule applies here. -/
def Equation (base key r : Point) (s : Nat) (c : Scalar) : Prop :=
  let g := Coordinates.group
  g.scale 8 (g.add (g.add (g.neg (g.scale (Int.ofNat s) base)) r) (g.scale (Int.ofNat c.val) key)) = g.identity

instance (base key r : Point) (s : Nat) (c : Scalar) : Decidable (Equation base key r s c) := by
  unfold Equation; infer_instance

/-- Independent literal-profile relation over arbitrary public messages. The
first 32 bytes must represent R canonically. The scalar is parsed, not reduced. -/
def Valid (base key : Point) (message signature : ByteArray) : Prop :=
  signature.size = 64 ∧ ∃ (r : Jubjub.Represented),
    Jubjub.encode r = signature.extract 0 32 ∧
    littleEndianValue signature 32 32 < jubjubR ∧
    Equation base key r.val (littleEndianValue signature 32 32)
      (challengeSpec r.val.representation key.representation message)

/-- Verification using already represented points (e.g. a computed binding
key). Public-data arithmetic is not constant time. -/
@[no_expose]
def verifyPoint (base key : Point) (message signature : ByteArray) : Bool :=
  if signature.size = 64 then
    let scalar := littleEndianValue signature 32 32
    if scalar < jubjubR then
      let original := signature.extract 0 32
      match Jubjub.decode original with
      | none => false
      | some p => decide (Equation base key p.val scalar (challengeBytes original key.representation message))
    else false
  else false

theorem verifyPoint_iff (base key : Point) (message signature : ByteArray) :
    verifyPoint base key message signature = true ↔ Valid base key message signature := by
  unfold verifyPoint Valid
  split
  · rename_i hsize
    simp only [hsize, true_and]
    split
    · rename_i hs
      cases hdec : Jubjub.decode (signature.extract 0 32) with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨p, hp, _⟩
        have ok := Jubjub.decode_exact.mpr hp
        exact Option.some_ne_none p (ok.symm.trans hdec)
      | some p =>
        simp only [decide_eq_true_eq]
        have hp : Jubjub.encode p = signature.extract 0 32 := Jubjub.decode_readback hdec
        have hc : challengeBytes (signature.extract 0 32) key.representation message =
            challengeSpec p.val.representation key.representation message := by
          rw [← hp]
          exact challenge_eq _ _ _
        rw [hc]
        constructor
        · intro eq; exact ⟨p, hp, hs, eq⟩
        · rintro ⟨q, hq, _, eq⟩
          have other := Jubjub.decode_exact.mpr hq
          rw [hdec] at other
          exact (Option.some.inj other).symm ▸ eq
    · rename_i hs
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, h, _⟩; exact hs h
  · simp_all

/-- Raw role-specific API; key and signature take their exact byte widths. -/
@[no_expose]
def verify (role : Role) (key message signature : ByteArray) : Bool :=
  match Jubjub.decode key with
  | none => false
  | some p => verifyPoint role.base p.val message signature

theorem verify_iff (role : Role) (key message signature : ByteArray) :
    verify role key message signature = true ↔
    ∃ p : Jubjub.Represented, Jubjub.encode p = key ∧ Valid role.base p.val message signature := by
  cases h : Jubjub.decode key with
  | none =>
    simp only [verify, h, Bool.false_eq_true, false_iff]
    rintro ⟨p, hp, _⟩
    have he := Jubjub.decode_exact.mpr hp
    exact Option.some_ne_none p (he.symm.trans h)
  | some p =>
    simp only [verify, h, verifyPoint_iff]
    constructor
    · intro ok; exact ⟨p, Jubjub.decode_readback h, ok⟩
    · rintro ⟨q, hq, ok⟩
      have he := Jubjub.decode_exact.mpr hq
      rw [h] at he
      exact (Option.some.inj he).symm ▸ ok

/-- Reuse the transaction signature statement at the exact 32-byte digest. -/
def profile : RedJubjubPrimitives where
  decodePoint r := (Jubjub.decodeWord r).map (fun p => p.val.val)
  challenge r vk m := challengeSpec r vk m.val

set_option maxHeartbeats 600000 in
theorem tx_iff (base key : Point) (digest : Blake2b256.Digest) (signature : ByteArray) :
    verifyPoint base key digest.val signature = true ↔
    Zcash.Pools.Sapling.Statement.RedJubjub.Valid Coordinates.group profile base key digest signature := by
  rw [verifyPoint_iff]
  constructor
  · rintro ⟨width, p, bound, hs, eq⟩
    have hp := Hash32.ofWireBytes_toWireBytes p.val.representation
    rw [show p.val.representation.toWireBytes = signature.extract 0 32 from bound] at hp
    exact ⟨width, p.val, p.val.representation, _, hp, by
      simpa [profile, Option.map_map] using congrArg (Option.map Subtype.val) (Jubjub.decodeWord_complete p),
      rfl, p.property, rfl, hs, eq⟩
  · intro validSig
    obtain ⟨width, rest⟩ := validSig
    obtain ⟨r, bytes, s, hread, _, hrepr, valid, hscalar, hs, eq⟩ := rest
    change r.representation = bytes at hrepr
    refine ⟨width, ⟨r, valid⟩, ?_, hscalar ▸ hs, ?_⟩
    · change r.representation.toWireBytes = _
      rw [hrepr]; exact Hash32.toWireBytes_ofWireBytes hread
    · rw [← hrepr, hscalar] at eq
      exact eq

end Zcash.Primitives.RedJubjub
