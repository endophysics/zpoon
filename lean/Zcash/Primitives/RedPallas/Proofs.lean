module

public import Zcash.Primitives.RedPallas.Exec
import Zcash.Primitives.Blake2b512.Proofs

public section

namespace Zcash.Primitives.RedPallas

open Zcash.Encoding.Fields
open Zcash.Pools.Orchard.Statement (Point Primitives pallasR)

/-- Concrete hash at the selected personalization and output width. -/
theorem challengeDigest_eq_model (r key message : ByteArray) :
    challengeDigest r key message =
      Blake2b512.Model.hash ⟨"Zcash_RedPallasH".toUTF8, by decide⟩ (r ++ key ++ message) :=
  Blake2b512.hash_eq_model personalization _

@[simp] theorem challengeDigest_size (r key message : ByteArray) :
    (challengeDigest r key message).val.size = 64 := (challengeDigest r key message).property

theorem challenge_eq_spec (r key message : ByteArray) :
    challenge r key message = challengeSpec r key message := by
  unfold challenge challengeSpec
  rw [challengeDigest_eq_model]
  rfl

theorem challenge_lt_order (r key message : ByteArray) : challenge r key message < pallasR :=
  Nat.mod_lt _ (by decide)

theorem Encoded.key_width {key signature : ByteArray} {vk nonce : Point} {s : Nat}
    (h : Encoded key signature vk nonce s) : key.size = 32 := by
  rw [← h.keyCanonical, Zcash.Types.Hash32.toWireBytes_size]

theorem Encoded.signature_extents {key signature : ByteArray} {vk nonce : Point} {s : Nat}
    (h : Encoded key signature vk nonce s) :
    (signature.extract 0 32).size = 32 ∧ (signature.extract 32 64).size = 32 := by
  simp [h.signatureWidth]

/-- The exact final 32 bytes are recovered by LE encoding the admitted integer. -/
theorem Encoded.scalar_bytes {key signature : ByteArray} {vk nonce : Point} {s : Nat}
    (h : Encoded key signature vk nonce s) :
    appendLE ByteArray.empty 32 s = signature.extract 32 64 := by
  have field : LESpec 32 ⟨signature, 32, signature.size⟩ s ⟨signature, 64, signature.size⟩ :=
    ⟨⟨⟨by simp [h.signatureWidth], Nat.le_refl _⟩, rfl, by simp [h.signatureWidth]⟩, h.scalarValue⟩
  exact (appendLE_extract_of_spec field).symm

/-- The canonical point bytes and the unsigned scalar bytes reconstruct the
original signature without clipping, padding or reducing the input integer. -/
theorem Encoded.signature_bytes {key signature : ByteArray} {vk nonce : Point} {s : Nat}
    (h : Encoded key signature vk nonce s) :
    Pallas.encode nonce ++ appendLE ByteArray.empty 32 s = signature := by
  rw [Pallas.encode, h.nonceCanonical, h.scalar_bytes,
    ← ByteArray.extract_eq_extract_append_extract 32 (by decide : 0 ≤ 32) (by decide : 32 ≤ 64),
    ← h.signatureWidth, ByteArray.extract_zero_size]

theorem decodeInputs_iff (key signature : ByteArray) (d : DecodedInputs) :
    decodeInputs key signature = some d ↔
      Encoded key signature d.key d.nonce d.scalar.val ∧ d.nonceBytes = signature.extract 0 32 := by
  constructor
  · intro decoded
    unfold decodeInputs at decoded
    split at decoded
    · rename_i width
      dsimp only at decoded
      split at decoded
      · rename_i bound
        change ((Pallas.decodeBytes key).bind fun vk =>
          (Pallas.decodeBytes (signature.extract 0 32)).bind fun nonce =>
            some ⟨vk, nonce, ⟨littleEndianValue signature 32 32, bound⟩, signature.extract 0 32⟩) =
          some d at decoded
        obtain ⟨vk, k, rest⟩ := Option.bind_eq_some_iff.mp decoded
        obtain ⟨nonce, n, eq⟩ := Option.bind_eq_some_iff.mp rest
        obtain rfl := Option.some.inj eq
        exact ⟨⟨width, (Pallas.decodeBytes_iff _ _).mp k, (Pallas.decodeBytes_iff _ _).mp n,
          rfl, bound⟩, rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨readback, nonceBytes⟩
    have bound : littleEndianValue signature 32 32 < pallasR :=
      readback.scalarValue ▸ readback.scalarRange
    have k := (Pallas.decodeBytes_iff _ _).mpr readback.keyCanonical
    have n := (Pallas.decodeBytes_iff _ _).mpr readback.nonceCanonical
    have sEq : (⟨littleEndianValue signature 32 32, bound⟩ : Fin pallasR) = d.scalar :=
      Fin.ext readback.scalarValue.symm
    unfold decodeInputs
    rw [ite_eq_left readback.signatureWidth, dite_eq_left bound]
    change ((Pallas.decodeBytes key).bind fun vk =>
      (Pallas.decodeBytes (signature.extract 0 32)).bind fun nonce =>
        some ⟨vk, nonce, ⟨littleEndianValue signature 32 32, bound⟩, signature.extract 0 32⟩) = some d
    rw [k, Option.bind_some, n, Option.bind_some, sEq, ← nonceBytes]

theorem decodeInputs_none_iff (key signature : ByteArray) :
    decodeInputs key signature = none ↔ ¬ ∃ vk nonce s, Encoded key signature vk nonce s := by
  constructor
  · intro h
    rintro ⟨vk, nonce, s, w⟩
    have someD := (decodeInputs_iff key signature ⟨vk, nonce, ⟨s, w.scalarRange⟩,
      signature.extract 0 32⟩).mpr ⟨w, rfl⟩
    rw [h] at someD
    contradiction
  · intro h
    cases eq : decodeInputs key signature with
    | none => rfl
    | some d => exact (h ⟨d.key, d.nonce, d.scalar.val, ((decodeInputs_iff _ _ _).mp eq).1⟩).elim

/-- The verifier hashes the original R extent, the canonical representation
proved equal to the original key, and the entire supplied message. -/
theorem challenge_of_decoded {key signature message : ByteArray} {d : DecodedInputs}
    (decoded : decodeInputs key signature = some d) :
    challenge d.nonceBytes key message =
      challengeSpec (signature.extract 0 32) (Pallas.encode d.key) message := by
  obtain ⟨readback, bytes⟩ := (decodeInputs_iff _ _ _).mp decoded
  rw [bytes, Pallas.encode, readback.keyCanonical, challenge_eq_spec]

private theorem equation_iff {role : Role} {key message signature : ByteArray} {d : DecodedInputs}
    (decoded : decodeInputs key signature = some d) :
    verify role key message signature = true ↔
      -(d.scalar.val • Pallas.toSW role.base) + Pallas.toSW d.nonce +
        challengeSpec (signature.extract 0 32) (Pallas.encode d.key) message • Pallas.toSW d.key = 0 := by
  rw [verify, decoded, decide_eq_true_eq, ← Pallas.toSW_eq_zero,
    Pallas.toSW_add, Pallas.toSW_add, Pallas.toSW_scaleInt, neg_zsmul, natCast_zsmul,
    Pallas.toSW_scale]
  exact Eq.to_iff (congrArg (fun c : Nat =>
    -(d.scalar.val • Pallas.toSW role.base) + Pallas.toSW d.nonce + c • Pallas.toSW d.key = 0)
    (challenge_of_decoded decoded))

/-- Exact yes/no refinement on all byte inputs, including malformed widths and
noncanonical point or scalar encodings. -/
theorem verify_iff (role : Role) (key message signature : ByteArray) :
    verify role key message signature = true ↔ Valid role key message signature := by
  constructor
  · intro accepted
    cases eq : decodeInputs key signature with
    | none => simp [verify, eq] at accepted
    | some d =>
      exact ⟨d.key, d.nonce, d.scalar.val, ((decodeInputs_iff _ _ _).mp eq).1,
        (equation_iff eq).mp accepted⟩
  · rintro ⟨vk, nonce, s, readback, equation⟩
    let d : DecodedInputs := ⟨vk, nonce, ⟨s, readback.scalarRange⟩, signature.extract 0 32⟩
    have eq := (decodeInputs_iff key signature d).mpr ⟨readback, rfl⟩
    exact (equation_iff eq).mpr equation

theorem verify_false_iff (role : Role) (key message signature : ByteArray) :
    verify role key message signature = false ↔ ¬ Valid role key message signature :=
  Bool.eq_false_iff.trans (not_congr (verify_iff role key message signature))

/-- Exact widths are necessary even if particular subranges could decode. -/
theorem verify_widths {role : Role} {key message signature : ByteArray}
    (accepted : verify role key message signature = true) :
    key.size = 32 ∧ signature.size = 64 := by
  obtain ⟨_, _, _, readback, _⟩ := (verify_iff _ _ _ _).mp accepted
  exact ⟨readback.key_width, readback.signatureWidth⟩

theorem verify_scalar_ge_order (role : Role) (key message signature : ByteArray)
    (ge : pallasR ≤ littleEndianValue signature 32 32) :
    verify role key message signature = false := by
  apply (verify_false_iff _ _ _ _).mpr
  rintro ⟨_, _, _, readback, _⟩
  exact (Nat.not_lt_of_ge ge) (readback.scalarValue ▸ readback.scalarRange)

theorem verify_scalar_eq_order (role : Role) (key message signature : ByteArray)
    (eq : littleEndianValue signature 32 32 = pallasR) :
    verify role key message signature = false :=
  verify_scalar_ge_order role key message signature eq.ge

theorem roleBase_ne : Role.spendAuth.base ≠ Role.binding.base := by decide

theorem roleBaseAgreement_iff (p : Primitives) (role : Role) :
    RoleBaseAgreement p role ↔ role.protocolBase p = role.base :=
  Pallas.representation_injective.eq_iff

theorem roleBaseAgreement_of_fixed {p : Primitives} (h : Pallas.FixedBaseAgreement p) (role : Role) :
    RoleBaseAgreement p role := by
  obtain ⟨_, r, g⟩ := (Pallas.protocolBases_iff p).mpr h
  cases role
  · exact (roleBaseAgreement_iff _ _).mpr g.symm
  · exact (roleBaseAgreement_iff _ _).mpr r.symm

theorem valid_iff_protocolValid (p : Primitives) (role : Role) (key message signature : ByteArray)
    (base : RoleBaseAgreement p role) :
    Valid role key message signature ↔ ProtocolValid p role key message signature := by
  rw [Valid, ProtocolValid, (roleBaseAgreement_iff p role).mp base]

/-- Only the selected role's source-base agreement remains conditional. -/
theorem verify_iff_protocolValid (p : Primitives) (role : Role) (key message signature : ByteArray)
    (base : RoleBaseAgreement p role) :
    verify role key message signature = true ↔ ProtocolValid p role key message signature :=
  (verify_iff role key message signature).trans (valid_iff_protocolValid p role key message signature base)

end Zcash.Primitives.RedPallas
