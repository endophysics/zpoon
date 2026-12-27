module

import Zcash.Pools.Sapling.Recovery.AeadProofs
import Zcash.Pools.Sapling.Recovery.KeysProofs
import Zcash.Pools.Orchard.Recovery.AeadProofs
import Zcash.Pools.Orchard.Recovery.KeysProofs

namespace Tests.ChaCha20Poly1305Claims

open Zcash.Pools.Sapling.Recovery in
/-- The selected Sapling transcript is exact under concrete AEAD, without an
    external recovery-operation meaning premise. -/
theorem sapling {input : Input} {calls : List Call} {note : Note} :
    checkKeys input calls aeadAnswer = .ok note ↔
      (plan input).ExactTrace (keyPrimitives (aeadPrimitives localPrimitives)) note calls := by
  apply Plan.replaySelected_iff
  intro c _ op h _ _ _
  cases op <;> simp only [Operation.decryption, Bool.false_eq_true] at h
  case Out => rfl
  case Note => rfl

open Zcash.Pools.Orchard.Recovery in
/-- The independent Ironwood AEAD component retains only `.Gd`/`.Commit`.
    No external interpretation of the two decryption results is used. -/
theorem ironwood {p : Primitives} {input : Input} {calls : List Call} {note : Note}
    (residual : ∀ c ∈ calls, ∀ op : Operation, (match op with | .Gd .. | .Commit .. => True | _ => False) →
      op.Valid → c.role = op.role → c.input = op.input → op.eval (keyPrimitives p) = some c.output) :
    checkKeys input calls aeadAnswer = .ok note ↔
      (plan input).ExactTrace (keyPrimitives (aeadPrimitives p)) note calls := by
  apply Plan.replaySelected_iff
  intro c member op kind valid role args
  cases op <;> simp only [Operation.residual, Bool.false_eq_true] at kind
  case Out => rfl
  case Note => rfl
  case Gd d =>
    rw [← aeadPrimitives_keyPrimitives, eval_of_unownedAEAD _ (.Gd d) rfl]
    exact residual c member (.Gd d) trivial valid role args
  case Commit r g q v p s =>
    rw [← aeadPrimitives_keyPrimitives, eval_of_unownedAEAD _ (.Commit r g q v p s) rfl]
    exact residual c member (.Commit r g q v p s) trivial valid role args

#print axioms sapling
#print axioms ironwood
#check @sapling
#check @ironwood

end Tests.ChaCha20Poly1305Claims

open Zcash.Primitives.ChaCha20Poly1305

example : (Zcash.Pools.Sapling.Recovery.zeros 12).data.toList = List.replicate 12 0 := by decide +kernel
example : (Zcash.Pools.Orchard.Recovery.zeros 12).data.toList = List.replicate 12 0 := by decide +kernel

#print axioms EthLib.block_eq_spec
#print axioms EthLib.poly1305_eq_spec
#print axioms EthLib.macData_eq_spec
#print axioms encrypt_model
#print axioms decrypt_model
#print axioms decrypt_wrongTag
#print axioms decrypt_encrypt
#print axioms decryptBytes_model
#print axioms appendTag_splitAppended
#print axioms splitAppended_appendTag
#print axioms checkLengths_ok_iff
#print axioms counterBound
#print axioms Zcash.Pools.Sapling.Recovery.aeadAnswer_model
#print axioms Zcash.Pools.Sapling.Recovery.aeadAnswer_size
#print axioms Zcash.Pools.Sapling.Recovery.recoverLocal_sound
#print axioms Zcash.Pools.Orchard.Recovery.aeadAnswer_model
#print axioms Zcash.Pools.Orchard.Recovery.aeadAnswer_size
#check @decryptBytes_model
#check @decrypt_model
#check @Zcash.Pools.Sapling.Recovery.recoverLocal_sound
