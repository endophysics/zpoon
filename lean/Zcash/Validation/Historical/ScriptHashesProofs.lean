module

public import Zcash.Validation.Historical.ScriptHashes
public import Zcash.Primitives.ScriptHash.Ripemd160Proofs
public import Zcash.Primitives.ScriptHash.Sha1Proofs
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptHashes

open Zcash.Pools.Transparent.Script Zcash.Primitives Zcash.Primitives.ScriptHash

theorem ripemd160_eq_spec (input : ByteArray) :
    (ripemd160 input).val = ⟨(Ripemd160.Spec.hash input).toArray⟩ := by
  change ByteArray.mk (Ripemd160.hash input).toArray = _
  exact congrArg (fun bytes : Vector UInt8 20 => ByteArray.mk bytes.toArray) (Ripemd160.hash_eq_spec input)

/-- SHA-1 runs the specification, then exposes its twenty bytes in order. -/
theorem sha1_eq_spec (input : ByteArray) :
    (sha1 input).val = ⟨(Sha1.hash input).toArray⟩ := rfl

/-- SHA-1 and RIPEMD-160 receive stack elements. The VM bounds all decoded
push payloads at 520; its stack moves preserve element size, numeric producers
write short encodings, and its hash continuations insert 20 or 32 bytes.
This bound is not used as a precondition for the total implementation. -/
theorem stack_operand_domain (input : ByteArray) (bound : input.size ≤ 520) :
    Sha1.StandardLength input.size := by
  rw [Sha1.standardLength_iff]
  omega

/-- Installing hash meanings does not change the supplied verifier. -/
theorem primitives_verify (verify : ByteArray → ByteArray → ByteArray → Bool) :
    (primitives verify).verify = verify := rfl

/-- Hash meanings are independent of signature specialization. -/
theorem primitives_hash (verify : ByteArray → ByteArray → ByteArray → Bool)
    (a : VM.Algorithm) (input : ByteArray) : (primitives verify).hash a input = hash a input := by
  cases a <;> rfl

/-- Changing the verifier and installing the hashes commute in the resulting table. -/
theorem primitives_with_verify (old new : ByteArray → ByteArray → ByteArray → Bool) :
    { primitives old with verify := new } = primitives new := rfl

theorem hash160_eq_spec (input : ByteArray) : (hash .hash160 input).val =
    ⟨(Ripemd160.Spec.hash (Sha256.Model.hash input).val).toArray⟩ := by
  change (ripemd160 (Sha256.hash input).val).val = _
  rw [Sha256.hash_eq_model, ripemd160_eq_spec]

/-- The hash part of the proof model, including the raw SHA-256 intermediate. -/
def model : VM.Algorithm → ByteArray → ByteArray
  | .ripemd160, input => ⟨(Ripemd160.Spec.hash input).toArray⟩
  | .sha1, input => ⟨(Sha1.hash input).toArray⟩
  | .sha256, input => (Sha256.Model.hash input).val
  | .hash160, input => ⟨(Ripemd160.Spec.hash (Sha256.Model.hash input).val).toArray⟩
  | .hash256, input => (Sha256.Model.hash (Sha256.Model.hash input).val).val

/-- Whole-message refinement for every algorithm in the existing operation table. -/
theorem hash_eq_model (a : VM.Algorithm) (input : ByteArray) :
    (hash a input).val = model a input := by
  cases a with
  | ripemd160 => exact ripemd160_eq_spec input
  | sha1 => exact sha1_eq_spec input
  | sha256 => exact congrArg Subtype.val (Sha256.hash_eq_model input)
  | hash160 => exact hash160_eq_spec input
  | hash256 => exact congrArg Subtype.val (Sha256.double_eq_model input)

/-- A retained hash answer's check recomputes its meaning with any verifier. -/
theorem hash_event_meaning_iff (verify : ByteArray → ByteArray → ByteArray → Bool)
    (site : VM.Site) (a : VM.Algorithm) (input output : ByteArray) :
    VM.Meaning (primitives verify) (.hash site a input output) ↔ output == (hash a input).val := by
  simp [VM.Meaning, primitives_hash, beq_iff_eq]

/-- An answer computed before continuation supplies the corresponding `VM.Meaning`.
No external truth premise remains for this event. -/
theorem hash_meaning (verify : ByteArray → ByteArray → ByteArray → Bool)
    (site : VM.Site) (a : VM.Algorithm) (input : ByteArray) :
    VM.Meaning (primitives verify) (.hash site a input (hash a input).val) := by
  simp [VM.Meaning, primitives_hash]

end Zcash.Validation.Historical.ScriptHashes
