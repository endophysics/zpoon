module

public import Zcash.Primitives.RedJubjub
public import Zcash.Validation.Historical.SaplingV4Meaning

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Encoding.Fields (littleEndianValue)
open Zcash.Primitives

/-- ZIP 216 leaves exactly two extra nonce encodings in the pre-NU5
language. Interpret those points as their canonical counterparts, but
retain the unmodified word for the RedJubjub challenge. -/
private def nonceEncoding (policy : SignaturePolicy) (raw : Hash32) : Hash32 :=
  match policy with
  | .canonical => raw
  | .legacy =>
    if raw.value = 2^255 + 1 then BitVec.ofNat 256 1
    else if raw.value = 2^255 + jubjubQ - 1 then BitVec.ofNat 256 (jubjubQ - 1)
    else raw

private theorem nonceEncoding_allowed (policy : SignaturePolicy) (raw : Hash32) :
    nonceEncoding policy raw = raw ∨ policy = .legacy ∧
      ((raw.value = 2^255 + 1 ∧ (nonceEncoding policy raw).value = 1) ∨
        (raw.value = 2^255 + jubjubQ - 1 ∧ (nonceEncoding policy raw).value = jubjubQ - 1)) := by
  cases policy with
  | canonical => exact Or.inl rfl
  | legacy =>
    by_cases h₁ : raw.value = 2^255 + 1
    · exact Or.inr ⟨rfl, Or.inl ⟨h₁, by rw [nonceEncoding, ite_eq_left h₁]; rfl⟩⟩
    by_cases h₂ : raw.value = 2^255 + jubjubQ - 1
    · exact Or.inr ⟨rfl, Or.inr ⟨h₂, by rw [nonceEncoding, ite_eq_right h₁, ite_eq_left h₂]; rfl⟩⟩
    exact Or.inl (by rw [nonceEncoding, ite_eq_right h₁, ite_eq_right h₂])

private theorem decoded_nonce {policy raw p} (decoded : Jubjub.decodeWord (nonceEncoding policy raw) = some p) :
    Nonce policy Primitives.RedJubjub.profile raw p.val.val :=
  ⟨nonceEncoding policy raw, by simp [Primitives.RedJubjub.profile, decoded], p.property,
    nonceEncoding_allowed policy raw⟩

private theorem nonce_decoded {policy raw p} (valid : Nonce policy Primitives.RedJubjub.profile raw p) :
    (Jubjub.decodeWord (nonceEncoding policy raw)).map (fun q => q.val.val) = some p := by
  obtain ⟨repr, decoded, _, allowed⟩ := valid
  change (Jubjub.decodeWord repr).map (fun q => q.val.val) = some p at decoded
  have same : nonceEncoding policy raw = repr := by
    rcases allowed with eq | ⟨rfl, one | two⟩
    · rw [eq] at decoded ⊢
      cases policy with
      | canonical => rfl
      | legacy =>
        have h₁ : raw.value ≠ 2^255 + 1 := fun h => by
          have eq : raw = BitVec.ofNat 256 (Jubjub.vWidth + 1) := BitVec.eq_of_toNat_eq h
          have missing : Jubjub.decodeWord raw = none := by rw [eq]; exact Jubjub.rejects_zero_sign_identity
          rw [missing] at decoded
          cases decoded
        have h₂ : raw.value ≠ 2^255 + jubjubQ - 1 := fun h => by
          have eq : raw = BitVec.ofNat 256 (Jubjub.vWidth + jubjubQ - 1) := BitVec.eq_of_toNat_eq h
          have missing : Jubjub.decodeWord raw = none := by rw [eq]; exact Jubjub.rejects_zero_sign_order_two
          rw [missing] at decoded
          cases decoded
        rw [nonceEncoding, ite_eq_right h₁, ite_eq_right h₂]
    · rw [nonceEncoding, ite_eq_left one.1]
      exact BitVec.eq_of_toNat_eq one.2.symm
    · have h₁ : raw.value ≠ 2^255 + 1 := by
        rw [two.1]
        decide
      rw [nonceEncoding, ite_eq_right h₁, ite_eq_left two.1]
      exact BitVec.eq_of_toNat_eq two.2.symm
  rw [same]
  exact decoded

/-- Verify a V4 signature over the original ZIP 243 digest. Point decoding
alone selects the policy; the role, scalar bound and cofactored equation
are identical on either side of NU5. -/
@[no_expose]
def verifyPoint (policy : SignaturePolicy) (base key : Point) (message : Blake2b256.Digest)
    (signature : ByteArray) : Bool :=
  if signature.size = 64 then
    let scalar := littleEndianValue signature 32 32
    if scalar < jubjubR then
      match Hash32.ofWireBytes (signature.extract 0 32) with
      | none => false
      | some raw =>
        match Jubjub.decodeWord (nonceEncoding policy raw) with
        | none => false
        | some r => decide (Primitives.RedJubjub.Equation base key r.val.val scalar
            (Primitives.RedJubjub.challenge raw key.representation message.val))
    else false
  else false

set_option maxHeartbeats 600000 in
/-- The selected policy is an exact decision, including legacy-only
successes and canonical rejection of those same original bytes. -/
theorem verifyPoint_iff (policy : SignaturePolicy) (base key : Point) (message : Blake2b256.Digest)
    (signature : ByteArray) :
    verifyPoint policy base key message signature = true ↔
    SignatureValid policy Coordinates.group Primitives.RedJubjub.profile base key message signature := by
  unfold verifyPoint
  split
  · rename_i width
    dsimp only
    split
    · rename_i bound
      cases read : Hash32.ofWireBytes (signature.extract 0 32) with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨_, _, raw, _, original, _⟩
        rw [read] at original
        cases original
      | some raw =>
        cases decoded : Jubjub.decodeWord (nonceEncoding policy raw) with
        | none =>
          simp only [decoded, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, _, original, valid, _⟩
          cases Option.some.inj (read.symm.trans original)
          have h := nonce_decoded valid
          rw [decoded] at h
          cases h
        | some r =>
          simp only [decoded, decide_eq_true_eq, Primitives.RedJubjub.challenge_eq]
          constructor
          · intro equation
            exact ⟨width, r.val.val, raw, _, read, decoded_nonce decoded, r.val.property, rfl, bound, equation⟩
          · rintro ⟨_, point, rBytes, scalar, original, valid, _, hs, _, equation⟩
            cases Option.some.inj (read.symm.trans original)
            have h := nonce_decoded valid
            rw [decoded] at h
            have same : r.val.val = point := Option.some.inj h
            rw [← same, hs] at equation
            exact equation
    · simp only [Bool.false_eq_true, false_iff]
      rename_i notBound
      rintro ⟨_, _, _, _, _, _, _, eq, bound, _⟩
      exact notBound (eq ▸ bound)
  · simp only [Bool.false_eq_true, false_iff]
    rename_i notWidth
    rintro ⟨width, _⟩
    exact notWidth width

end Zcash.Validation.Historical.SaplingV4
