module

public import Zcash.Validation.Historical.ScriptLocal
public import Zcash.Validation.Historical.ScriptHashesProofs
public import Zcash.Validation.Historical.ScriptEcdsaProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.ScriptLocal

open Zcash.Pools.Transparent.Script
open Zcash.Validation.Historical

/-- The nonempty production selections. Native/default does not imply any
local primitive meaning. For NU8, the ECDSA-only choice leaves all VM hash
opcodes to the existing backend, including the two standalone SHA opcodes. -/
inductive Mode where
  | hashes | ecdsa | combined
  deriving DecidableEq

abbrev Profile := Zcash.Validation.Historical.ScriptLocal.Profile

def Mode.profile : Mode → Profile
  | .hashes => Zcash.Validation.Historical.ScriptLocal.hashes
  | .ecdsa => Zcash.Validation.Historical.ScriptLocal.ecdsa
  | .combined => Zcash.Validation.Historical.ScriptLocal.combined

@[simp] theorem Mode.enabled (mode : Mode) : mode.profile.enabled = true := by
  cases mode <;> rfl

/-- Only the functions actually installed by the selection are replaced. -/
def Mode.primitives : Mode → VM.Primitives → VM.Primitives
  | .hashes, other => ScriptHashes.primitives other.verify
  | .ecdsa, other => {other with verify := ScriptEcdsa.verify}
  | .combined, _ => Zcash.Validation.Historical.ScriptLocal.primitives

/-- A premise about just the reached and non-owned operations. Neither
variant assumes anything about external answers for operations it owns. -/
def Mode.residual (mode : Mode) (other : VM.Primitives) : VM.Event → Prop
  | .attempt _ => True
  | .hash site a input output =>
    if mode = .ecdsa then VM.Meaning other (.hash site a input output) else True
  | .verify trial digest answer =>
    if mode = .hashes then VM.Meaning other (.verify trial digest answer) else True

@[simp] theorem combined_residual (other : VM.Primitives) (event : VM.Event) :
    Mode.combined.residual other event := by cases event <;> simp [Mode.residual]

@[simp] theorem Mode.hash_realization {mode : Mode} (owned : mode ≠ .ecdsa)
    (other : VM.Primitives) (a : VM.Algorithm) (input : ByteArray) :
    ((mode.primitives other).hash a input).val = ScriptHashes.model a input := by
  cases mode with
  | hashes =>
    exact (congrArg Subtype.val (ScriptHashes.primitives_hash other.verify a input)).trans
      (ScriptHashes.hash_eq_model a input)
  | ecdsa => exact (owned rfl).elim
  | combined =>
    exact (congrArg Subtype.val (ScriptHashes.primitives_hash ScriptEcdsa.verify a input)).trans
      (ScriptHashes.hash_eq_model a input)

theorem Mode.verify_eq {mode : Mode} (owned : mode ≠ .hashes) (other : VM.Primitives) :
    (mode.primitives other).verify = ScriptEcdsa.verify := by
  cases mode with
  | hashes => exact (owned rfl).elim
  | ecdsa => rfl
  | combined => rfl

/-- Mathematical readback, not native comparison. Both values are admissible
VM answers: the negative value need not itself reject the input. -/
theorem Mode.verification {mode : Mode} (owned : mode ≠ .hashes) {other : VM.Primitives}
    {trial : VM.Trial} {digest : ByteArray} {b : Bool}
    (event : VM.Meaning (mode.primitives other) (.verify trial digest b)) :
    (b = true ↔ ScriptEcdsa.Valid trial.candidate.key trial.der digest) ∧
    (b = false ↔ ¬ ScriptEcdsa.Valid trial.candidate.key trial.der digest) := by
  change b = (mode.primitives other).verify trial.candidate.key trial.der digest at event
  rw [mode.verify_eq owned other] at event
  rw [event]
  exact ⟨ScriptEcdsa.verify_iff, ScriptEcdsa.verify_false_iff⟩

/-- Hash realization states raw digest bytes (in particular, the raw SHA leg
of HASH160 and the two SHA applications in HASH256). -/
theorem Mode.hash_bytes {mode : Mode} (owned : mode ≠ .ecdsa) {other : VM.Primitives}
    {site : VM.Site} {a : VM.Algorithm} {input output : ByteArray}
    (event : VM.Meaning (mode.primitives other) (.hash site a input output)) :
    output = ScriptHashes.model a input :=
  event.trans (mode.hash_realization owned other a input)

end Zcash.Experimental.NU8.Authorization.ScriptLocal
