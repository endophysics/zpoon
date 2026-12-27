module

public import Zcash.Pools.Sapling.Recovery.Keys
public import Zcash.Primitives.ChaCha20Poly1305

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

/-- Only the AEAD interpretation changes. The recovery operation supplies the
original derived key, nonce, associated data and ciphertext. -/
def aeadPrimitives (p : Primitives) : Primitives :=
  { p with aead := Zcash.Primitives.ChaCha20Poly1305.recoveryDecrypt }

/-- An authentication failure is an owned refusal, never an unowned operation. -/
def aeadAnswer : Operation → Option (Option ByteArray)
  | .Out key wire | .Note key wire =>
    some (Zcash.Primitives.ChaCha20Poly1305.recoveryDecrypt key (zeros 12) ByteArray.empty wire)
  | _ => none

@[simp] theorem aeadPrimitives_keyPrimitives (p : Primitives) :
    aeadPrimitives (keyPrimitives p) = keyPrimitives (aeadPrimitives p) := rfl

theorem aeadAnswer_out (key wire : ByteArray) (p : Primitives) :
    aeadAnswer (.Out key wire) = some ((Operation.Out key wire).eval (keyPrimitives (aeadPrimitives p))) := rfl

theorem aeadAnswer_note (key wire : ByteArray) (p : Primitives) :
    aeadAnswer (.Note key wire) = some ((Operation.Note key wire).eval (keyPrimitives (aeadPrimitives p))) := rfl

theorem aeadAnswer_eval (p : Primitives) (op : Operation) {answer : Option ByteArray}
    (owned : aeadAnswer op = some answer) : op.eval (keyPrimitives (aeadPrimitives p)) = answer := by
  cases op <;> first | contradiction | exact Option.some.inj owned

theorem eval_of_unownedAEAD (p : Primitives) (op : Operation) (unowned : aeadAnswer op = none) :
    op.eval (aeadPrimitives p) = op.eval p := by
  cases op <;> first | rfl | contradiction

/-- Complete interpretation of the V2 plan. Its BLAKE2b-512 calls use only
`Zcash_ExpandSeed`; the plan never requests any other personalization. -/
def localPrimitives : Primitives where
  blake512 := fun _ msg => (Zcash.Primitives.Blake2b512.Model.hash
    ⟨"Zcash_ExpandSeed".toUTF8, by decide +kernel⟩ msg).val
  aead := Zcash.Primitives.ChaCha20Poly1305.recoveryDecrypt
  pkd := admitBytes
  mul := mulBytes
  diversify := diversifyLocal
  commit := commitCanonical

/-- Source-bound V2 output recovery without a transcript or native provider. -/
def recoverLocal (input : Input) : Except Error Note := run localPrimitives input

end Zcash.Pools.Sapling.Recovery
