module

public import Zcash.Validation.Historical.ScriptShaExec
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptSha

open Zcash.Pools.Transparent.Script Zcash.Primitives.Historical

/-- The locally answered SHA operations use the proved model. -/
theorem local_sha256 (site : VM.Site) (input : ByteArray) :
    localAnswer (.hash site .sha256 input .empty) =
      some (.hash site .sha256 input (Zcash.Primitives.Sha256.Model.hash input).val) := by
  simp [localAnswer, Zcash.Primitives.Sha256.hash_eq_model]

theorem local_hash256 (site : VM.Site) (input : ByteArray) :
    localAnswer (.hash site .hash256 input .empty) =
      some (.hash site .hash256 input
        (Zcash.Primitives.Sha256.Model.hash (Zcash.Primitives.Sha256.Model.hash input).val).val) := by
  simp [localAnswer, Zcash.Primitives.Sha256.double_eq_model]

/-- The transformed request and its retained reply are exactly associated. -/
theorem hash160_dispatch (site : VM.Site) (input output : ByteArray) :
    providerRequest (.hash site .hash160 input .empty) =
      some (.hash site .ripemd160 (Zcash.Primitives.Sha256.hash input).val .empty) ∧
    associate (.hash site .hash160 input .empty)
      (.hash site .ripemd160 (Zcash.Primitives.Sha256.hash input).val output) =
      .hash site .hash160 input output := by
  exact ⟨rfl, rfl⟩

/-- A truthful reply to the transformed request supplies precisely the
residual premise for the retained HASH160 event. -/
theorem hash160_binding (p : Residual) (site : VM.Site) (input output : ByteArray)
    (truth : VM.Meaning (primitives p)
      (.hash site .ripemd160 (Zcash.Primitives.Sha256.hash input).val output)) :
    VM.Meaning (primitives p)
      (associate (.hash site .hash160 input .empty)
        (.hash site .ripemd160 (Zcash.Primitives.Sha256.hash input).val output)) := by
  exact truth

/-- A reached pre-Overwinter signing request uses this same dispatch before
its returned bytes are passed to verification. -/
theorem signing_dispatch (trial : VM.Trial) (preimage : ByteArray) :
    localAnswer (.hash trial.candidate.site .hash256 preimage .empty) =
      some (.hash trial.candidate.site .hash256 preimage
        (Zcash.Primitives.Sha256.Model.hash (Zcash.Primitives.Sha256.Model.hash preimage).val).val) :=
  local_hash256 trial.candidate.site preimage

private theorem event_meaning (p : Residual) (event : VM.Event)
    (checked : eventCheck event = true) (truth : residualMeaning p event) :
    VM.Meaning (primitives p) event := by
  cases event with
  | attempt candidate => trivial
  | verify trial digest result => exact truth
  | hash site algorithm input output =>
    cases algorithm <;> simp_all [eventCheck, residualMeaning, VM.Meaning, primitives]

theorem truthful {p : Residual} {receipts : List Receipt}
    (checked : check receipts = true) (truth : Truthful p receipts) :
    ScriptExecution.Truthful (primitives p) receipts := by
  intro r hr transcript ht row hrow
  have rc : (match r.scriptExecution with
      | none => true
      | some t => t.inputs.all fun row => row.events.all eventCheck && row.signing.all eventCheck) = true :=
    (List.all_eq_true.mp checked) r hr
  rw [ht] at rc
  have rowc := (List.all_eq_true.mp rc) row hrow
  have conditions : row.events.all eventCheck = true ∧ row.signing.all eventCheck = true := by
    simpa using rowc
  have rt := truth r hr transcript ht row hrow
  exact ⟨fun event member => event_meaning p event ((List.all_eq_true.mp conditions.1) event member) (rt.1 event member),
    fun event member => event_meaning p event ((List.all_eq_true.mp conditions.2) event member) (rt.2 event member)⟩

end Zcash.Validation.Historical.ScriptSha
