module

public import Zcash.Pools.Sapling.Recovery.Aead
public import Zcash.Primitives.ChaCha20Poly1305.Proofs
public import Zcash.Pools.Sapling.Recovery.Proofs

public section

namespace Zcash.Pools.Sapling.Recovery

open Zcash.Primitives.ChaCha20Poly1305 (Admissible recoveryDecrypt_size recoveryDecrypt_model)
open Zcash.Primitives.ChaCha20Poly1305.EthLib.Models

private theorem nonce_width : (zeros 12).size = 12 := by decide +kernel

private theorem selected_bounds {wire : ByteArray} (width : wire.size = 80 ∨ wire.size = 580) :
    16 ≤ wire.size ∧ Admissible ByteArray.empty.size (wire.size - 16) := by
  rcases width with h | h <;> rw [h] <;> decide

/-- The selected requests have exactly the RFC interpretation of the original
key, zero nonce, empty AAD, body and full tag, also on authentication failure. -/
theorem aeadAnswer_model (op : Operation) (valid : op.Valid) :
    aeadAnswer op = match op with
      | .Out key wire | .Note key wire => some <|
        (Rfc8439.aeadDecrypt [] key.data.toList (zeros 12).data.toList
          (wire.data.toList.take (wire.size - 16)) (wire.data.toList.drop (wire.size - 16))).map
          List.toByteArray
      | _ => none := by
  cases op <;> try rfl
  case Out key wire =>
    exact congrArg some (recoveryDecrypt_model valid.1 nonce_width
      (selected_bounds (.inl valid.2)).1 (selected_bounds (.inl valid.2)).2)
  case Note key wire =>
    exact congrArg some (recoveryDecrypt_model valid.1 nonce_width
      (selected_bounds (.inr valid.2)).1 (selected_bounds (.inr valid.2)).2)

theorem aeadAnswer_size (op : Operation) {plaintext : ByteArray} (valid : op.Valid)
    (ok : aeadAnswer op = some (some plaintext)) : plaintext.size = op.width := by
  cases op <;> try contradiction
  case Out key wire =>
    simpa [valid.2, Operation.width] using recoveryDecrypt_size valid.1 nonce_width
      (selected_bounds (.inl valid.2)).1 (Option.some.inj ok)
  case Note key wire =>
    simpa [valid.2, Operation.width] using recoveryDecrypt_size valid.1 nonce_width
      (selected_bounds (.inr valid.2)).1 (Option.some.inj ok)

theorem recoverLocal_sound {input : Input} {note : Note} (ok : recoverLocal input = .ok note) :
    Related localPrimitives input note := run_sound ok

end Zcash.Pools.Sapling.Recovery
