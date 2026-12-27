module

public import Zcash.Primitives.ChaCha20Poly1305
public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Refinement

public section

namespace Zcash.Primitives.ChaCha20Poly1305

open EthLib (poly1305 poly1305Key macData)
open EthLib.Models

abbrev Admissible (aadLength textLength : Nat) : Prop :=
  aadLength < 2 ^ 64 ∧ textLength ≤ (2 ^ 32 - 1) * 64

theorem checkLengths_ok_iff (aadLength textLength : Nat) :
    checkLengths aadLength textLength = .ok () ↔ Admissible aadLength textLength := by
  unfold checkLengths EthLib.checkLengths Admissible
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · split <;> simp only [reduceCtorEq, false_iff, true_iff] <;> omega

theorem counterBound (size : Nat) :
    size ≤ (2 ^ 32 - 1) * 64 ↔ EthLib.Base.ceilDiv size 64 ≤ 2 ^ 32 - 1 := by
  unfold EthLib.Base.ceilDiv
  omega

theorem encrypt_model (key : Key) (nonce : Nonce) (aad plaintext ciphertext : ByteArray)
    (tag : Tag) :
    encrypt key nonce aad plaintext = .ok (ciphertext, tag) ↔
      Admissible aad.size plaintext.size ∧ (ciphertext.data.toList, tag.toList) =
        Rfc8439.aeadEncrypt aad.data.toList key.toList nonce.toList plaintext.data.toList :=
  (EthLib.encrypt_eq_ok_iff_spec key nonce aad plaintext ciphertext tag).trans and_assoc.symm

theorem decrypt_model (key : Key) (nonce : Nonce) (aad ciphertext : ByteArray) (tag : Tag)
    (valid : Admissible aad.size ciphertext.size) :
    decrypt key nonce aad ciphertext tag =
      match Rfc8439.aeadDecrypt aad.data.toList key.toList nonce.toList ciphertext.data.toList
          tag.toList with
      | some plaintext => .ok plaintext.toByteArray
      | none => .error .authenticationFailed := by
  cases h : Rfc8439.aeadDecrypt aad.data.toList key.toList nonce.toList ciphertext.data.toList
      tag.toList with
  | some plaintext =>
    apply (EthLib.decrypt_eq_ok_iff_spec key nonce aad ciphertext tag _).2
    exact ⟨valid.1, valid.2, by simpa using h⟩
  | none =>
    apply EthLib.decrypt_eq_error_of_tag_ne key nonce aad ciphertext tag
      ((checkLengths_ok_iff _ _).2 valid)
    intro same
    simp only [Rfc8439.aeadDecrypt] at h
    rw [← EthLib.macData_eq_spec, ← EthLib.poly1305Key_eq_spec, ← EthLib.poly1305_eq_spec, same,
      ite_eq_left rfl] at h
    contradiction

theorem decrypt_size {key : Key} {nonce : Nonce} {aad ciphertext plaintext : ByteArray} {tag : Tag}
    (ok : decrypt key nonce aad ciphertext tag = .ok plaintext) :
    plaintext.size = ciphertext.size := by
  obtain ⟨_, _, model⟩ := (EthLib.decrypt_eq_ok_iff_spec key nonce aad ciphertext tag plaintext).1 ok
  simp only [Rfc8439.aeadDecrypt] at model
  split at model
  · have lengths := congrArg List.length (Option.some.inj model)
    simpa [Rfc8439.length_encrypt] using lengths.symm
  · contradiction

theorem decrypt_encrypt {key : Key} {nonce : Nonce} {aad plaintext ciphertext : ByteArray} {tag : Tag}
    (ok : encrypt key nonce aad plaintext = .ok (ciphertext, tag)) :
    decrypt key nonce aad ciphertext tag = .ok plaintext :=
  EthLib.decrypt_encrypt key nonce aad plaintext ciphertext tag ok

theorem decrypt_wrongTag {key : Key} {nonce : Nonce} {aad ciphertext : ByteArray} {tag : Tag}
    (valid : Admissible aad.size ciphertext.size)
    (wrong : Rfc8439.poly1305Mac (Rfc8439.macData aad.data.toList ciphertext.data.toList)
      (Rfc8439.poly1305KeyGen key.toList nonce.toList) ≠ tag.toList) :
    decrypt key nonce aad ciphertext tag = .error .authenticationFailed := by
  rw [decrypt_model key nonce aad ciphertext tag valid]
  simp [Rfc8439.aeadDecrypt, wrong]

@[simp] theorem exactBytes_of_size {n : Nat} {b : ByteArray} (h : b.size = n) (bad : Nat → RawError) :
    exactBytes n b bad = .ok ⟨b.data, h⟩ := by
  simp [exactBytes, h]

theorem exactBytes_preserves {n : Nat} {b : ByteArray} {bad : Nat → RawError} {v : Vector UInt8 n}
    (ok : exactBytes n b bad = .ok v) : v.toArray = b.data := by
  unfold exactBytes at ok
  split at ok
  · cases ok; rfl
  · contradiction

@[simp] theorem splitAppended_size (wire : ByteArray) (h : 16 ≤ wire.size) :
    (splitAppended wire h).1.size = wire.size - 16 := by
  simp [splitAppended, Nat.min_eq_left (Nat.sub_le _ _)]

@[simp] theorem appendTag_splitAppended (wire : ByteArray) (h : 16 ≤ wire.size) :
    appendTag (splitAppended wire h).1 (splitAppended wire h).2 = wire := by
  change wire.extract 0 (wire.size - 16) ++ wire.extract (wire.size - 16) wire.size = wire
  simp [Nat.max_eq_right (Nat.sub_le _ _)]

@[simp] theorem splitAppended_appendTag (ciphertext : ByteArray) (tag : Tag) {h :
    16 ≤ (appendTag ciphertext tag).size} : splitAppended (appendTag ciphertext tag) h = (ciphertext, tag) := by
  have atTag : (appendTag ciphertext tag).size - 16 = ciphertext.size := by simp [appendTag]
  apply Prod.ext
  · change (appendTag ciphertext tag).extract 0 ((appendTag ciphertext tag).size - 16) = ciphertext
    exact ByteArray.extract_append_eq_left atTag
  · apply Vector.toArray_inj.mp
    change ((appendTag ciphertext tag).extract ((appendTag ciphertext tag).size - 16)
      (appendTag ciphertext tag).size).data = tag.toArray
    exact congrArg ByteArray.data
      (ByteArray.extract_append_eq_right atTag
        (show (appendTag ciphertext tag).size =
          ciphertext.size + (EthLib.Base.bytesOfVector tag).size from ByteArray.size_append))

theorem decryptBytes_eq_detached {key nonce aad wire : ByteArray}
    (hk : key.size = 32) (hn : nonce.size = 12) (hw : 16 ≤ wire.size) :
    decryptBytes key nonce aad wire =
      (decrypt ⟨key.data, hk⟩ ⟨nonce.data, hn⟩ aad (splitAppended wire hw).1
        (splitAppended wire hw).2).mapError .algorithm := by
  simp [decryptBytes, hk, hn, hw, bind, Except.bind]

theorem decryptBytes_model {key nonce aad wire : ByteArray}
    (hk : key.size = 32) (hn : nonce.size = 12) (hw : 16 ≤ wire.size)
    (valid : Admissible aad.size (wire.size - 16)) :
    decryptBytes key nonce aad wire =
      match Rfc8439.aeadDecrypt aad.data.toList key.data.toList nonce.data.toList
          (wire.data.toList.take (wire.size - 16)) (wire.data.toList.drop (wire.size - 16)) with
      | some plaintext => .ok plaintext.toByteArray
      | none => .error (.algorithm .authenticationFailed) := by
  rw [decryptBytes_eq_detached hk hn hw, decrypt_model _ _ _ _ _ (by simpa using valid)]
  have body : (splitAppended wire hw).1.data.toList = wire.data.toList.take (wire.size - 16) := by
    change (wire.extract 0 (wire.size - 16)).data.toList = _
    rw [EthLib.Base.extract_toList_eq_take_drop]
    simp
  have tag : (splitAppended wire hw).2.toList = wire.data.toList.drop (wire.size - 16) := by
    change (wire.extract (wire.size - 16) wire.size).data.toList = _
    rw [EthLib.Base.extract_toList_eq_take_drop]
    apply List.take_of_length_le
    simp
  simp only [Vector.toList_mk, body, tag]
  split <;> rfl

theorem recoveryDecrypt_model {key nonce aad wire : ByteArray}
    (hk : key.size = 32) (hn : nonce.size = 12) (hw : 16 ≤ wire.size)
    (valid : Admissible aad.size (wire.size - 16)) :
    recoveryDecrypt key nonce aad wire =
      (Rfc8439.aeadDecrypt aad.data.toList key.data.toList nonce.data.toList
        (wire.data.toList.take (wire.size - 16)) (wire.data.toList.drop (wire.size - 16))).map
          List.toByteArray := by
  rw [recoveryDecrypt, decryptBytes_model hk hn hw valid]
  split <;> simp_all [Except.toOption]

theorem recoveryDecrypt_size {key nonce aad wire plaintext : ByteArray}
    (hk : key.size = 32) (hn : nonce.size = 12) (hw : 16 ≤ wire.size)
    (ok : recoveryDecrypt key nonce aad wire = some plaintext) :
    plaintext.size = wire.size - 16 := by
  rw [recoveryDecrypt, decryptBytes_eq_detached hk hn hw] at ok
  generalize hs : decrypt _ _ _ _ _ = outcome at ok
  cases outcome with
  | error => contradiction
  | ok bytes =>
    cases ok
    simpa using decrypt_size hs

end Zcash.Primitives.ChaCha20Poly1305
